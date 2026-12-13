# Run in PowerShell 7. Uses the local checked toolchain, or an initialized Lake project.
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
$oldPath = $env:LEAN_PATH
try {
    $lean = Join-Path $PSScriptRoot '.tools/minimal/lean-4.19.0-windows/bin/lean.exe'
    $lib = Join-Path $PSScriptRoot '.tools/mathlib'
    if ((Test-Path -LiteralPath $lean) -and (Test-Path "$lib/.lake/build/lib/lean")) {
        $deps = (Get-ChildItem -LiteralPath "$lib/.lake/packages" -Directory) |
          ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}
        $env:LEAN_PATH = (@("$lib/.lake/build/lib/lean") + $deps) -join [IO.Path]::PathSeparator
        $version = & $lean --version
        $revision = git -C $lib rev-parse HEAD
        if ($revision -ne 'c44e0c8ee63ca166450922a373c7409c5d26b00b') { throw 'Wrong mathlib commit' }
        $results = & $lean GeoMI.lean 2>&1
    } else {
        $version = lake env lean --version
        $revision = git -C .lake/packages/mathlib rev-parse HEAD
        if ($revision -ne 'c44e0c8ee63ca166450922a373c7409c5d26b00b') { throw 'Initialize mathlib v4.19.0 as described in README.md' }
        $results = lake env lean GeoMI.lean 2>&1
    }
    $status = $LASTEXITCODE
    $results | Write-Output
    if ($status -ne 0 -or "$version" -notmatch 'version 4\.19\.0,') { throw "Lean check failed or incorrect version ($status)" }
    $reports = @($results | Where-Object {$_ -match 'depends on axioms:'})
    if ($reports.Count -ne 19) { throw 'Incomplete audit output' }
    foreach ($report in $reports) {
        if ($report -notmatch 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$') { throw "Unexpected dependency in $report" }
    }
    if (Select-String -Path GeoMI.lean -Pattern '\b(sorry|admit|axiom|native_decide|unsafe)\b') {throw 'Review proof source'}
    $digest = (Get-FileHash -Algorithm SHA256 -LiteralPath GeoMI.lean).Hash
    @("GeoMI.lean", "$version", "mathlib $revision", "SHA256 $digest", "Exit code $status", "Audited $($reports.Count) declarations", "", $results) |
        Set-Content -LiteralPath verification.txt -Encoding utf8
    Write-Output "PASS  $digest"
} finally {
    $env:LEAN_PATH = $oldPath
    Pop-Location
}

