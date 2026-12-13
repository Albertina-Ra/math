"""One-command proof, certificate, reference and manuscript check (Python 3.10+)."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from verify_entropy import ALLOWED, REV, ROOT, run

PAPER = "GeometricEntropy"
SCRIPTS = ("check_scalene.py", "check_tree.py", "check_ising.py", "fixed_demo.py")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sources():
    files = {x.stem: x for x in sorted(ROOT.glob("*.lean"))}
    libs = set(re.findall(r'\[\[lean_lib\]\]\s+name = "(\w+)"',
                          (ROOT/"lakefile.toml").read_text(encoding="utf8")))
    if not files or libs != set(files):
        raise SystemExit(f"Lean files and lake targets differ: {libs ^ set(files)}")
    graph = {}
    for name, src in files.items():
        imports = re.findall(r"^import\s+([\w.]+)", src.read_text(encoding="utf-8-sig"), re.M)
        graph[name] = [i for i in imports if i in files]
    return [files[n] for n in TopologicalSorter(graph).static_order()]


def verify_proofs():
    files = sources()
    tools = ROOT / ".tools"
    local_lean = tools / "minimal/lean-4.19.0-windows/bin/lean.exe"
    local = local_lean.is_file() and (tools/"mathlib/.lake/build/lib/lean").is_dir()
    mathlib = tools/"mathlib" if local else ROOT/".lake/packages/mathlib"
    if not mathlib.is_dir() or run("git", "-C", mathlib, "rev-parse", "HEAD") != REV:
        raise SystemExit(f"Initialize the pinned mathlib ({REV}) as in README.md")
    env = os.environ.copy()
    if local:
        lean = [local_lean]
        packages = [mathlib, *(mathlib/".lake/packages").iterdir()]
        path = [str(x/".lake/build/lib/lean") for x in packages if x.is_dir()]
    else:
        # Keep only dependencies on the search path. Never import a previous project build.
        lean = [run("lake", "env", "lean", "--print-prefix") + "/bin/lean" +
                (".exe" if os.name == "nt" else "")]
        lake_path = run("lake", "env", sys.executable, "-c",
                        "import os; print(os.environ['LEAN_PATH'])")
        path = [s for s in lake_path.split(os.pathsep) if s and
                (ROOT/s).resolve() != (ROOT/".lake/build/lib/lean").resolve()]
    version = run(*lean, "--version")
    if "version 4.19.0," not in version:
        raise SystemExit(f"Incorrect version {version}")
    report = [version, f"mathlib {REV}", "Clean temporary build, all project modules"]
    audits = []
    total = 0
    with TemporaryDirectory() as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp, *path])
        for i, src in enumerate(files, 1):
            data = src.read_text(encoding="utf-8-sig")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", data):
                raise SystemExit(f"Review proof source {src.name}")
            print(f"[{i}/{len(files)}] {src.name}", flush=True)
            lines = run(*lean, "-o", Path(tmp)/f"{src.stem}.olean", src.name, env=env).splitlines()
            expected = re.findall(r"^#print axioms (\S+)", data, re.M)
            if len(lines) != len(expected) or any(
                    not line.endswith(ALLOWED) or not line.split("'")[1].endswith(name)
                    for line, name in zip(lines, expected)):
                raise SystemExit(f"Unexpected Lean output for {src.name}\n" + "\n".join(lines))
            count = len(re.findall(r"^theorem ", data, re.M))
            total += count
            audits.extend(lines)
            report.append(f"{src.name}  exit 0  {count} theorems  {len(lines)} audits  SHA256 {digest(src)}")
    for script in SCRIPTS:
        print(script, flush=True)
        output = run(sys.executable, "-I", "-X", "utf8", script)
        print(output, flush=True)
        report.extend(["", f"{script}  exit 0  SHA256 {digest(ROOT/script)}", output])
    summary = (f"PASS  {len(files)} Lean modules, {total} theorem declarations, "
               f"{len(audits)} axiom reports, {len(SCRIPTS)} Python checks")
    report.extend(["", summary, "", *audits])
    (ROOT/"full-verification.txt").write_bytes(("\n".join(report)+"\n").encode())
    print(summary, flush=True)


def verify_paper():
    tex = (ROOT/f"{PAPER}.tex").read_text(encoding="utf8")
    for key, ref in (("bibitem", "cite"), ("label", "(?:ref|eqref|pageref)")):
        names = re.findall(r"\\" + key + r"\{([^}]+)\}", tex)
        refs = {k.strip() for g in re.findall(r"\\" + ref + r"(?:\[[^]]*\])?\{([^}]+)\}", tex)
                for k in g.split(",")}
        if len(names) != len(set(names)) or not refs.issubset(names):
            raise SystemExit(f"Duplicate or unresolved {key}: {refs-set(names)}")
        if key == "bibitem" and set(names) != refs:
            raise SystemExit(f"Uncited references: {set(names)-refs}")
    for doc in ROOT.glob("*.md"):
        for link in re.findall(r"\]\(([^)]+)\)", doc.read_text(encoding="utf-8-sig")):
            if not link.startswith(("#", "https://", "http://")) and not (ROOT/link.split("#")[0]).exists():
                raise SystemExit(f"Broken local link in {doc.name}: {link}")
    with TemporaryDirectory() as temp:
        out = Path(temp)
        if shutil.which("tectonic"):
            run("tectonic", "--keep-logs", "--outdir", temp, f"{PAPER}.tex")
        elif shutil.which("xelatex"):
            for _ in range(3):
                run("xelatex", "-halt-on-error", "-interaction=nonstopmode",
                    f"-output-directory={temp}", f"{PAPER}.tex")
        else:
            raise SystemExit("Install Tectonic or XeLaTeX, or use --proofs-only")
        log = (out/f"{PAPER}.log").read_text(encoding="utf8", errors="replace")
        bad = [l for l in log.splitlines() if re.search(
            r"Overfull \\[hv]box|Missing character|undefined (references|citations)|"
            r"multiply defined|Citation .*undefined|Reference .*undefined|Rerun to get|^!", l, re.I)]
        if bad:
            raise SystemExit("\n".join(bad))
        pdf = out/f"{PAPER}.pdf"
        if not pdf.read_bytes().startswith(b"%PDF-"):
            raise SystemExit("Invalid PDF")
        if shutil.which("pdfinfo"):
            print(next(l for l in run("pdfinfo", pdf).splitlines() if l.startswith("Pages:")))
        print("PASS  manuscript compilation, citations, internal references, local links and box checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--proofs-only", action="store_true")
    mode.add_argument("--paper-only", action="store_true")
    opts = parser.parse_args()
    if not opts.paper_only:
        verify_proofs()
    if not opts.proofs_only:
        verify_paper()
