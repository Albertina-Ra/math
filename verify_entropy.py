"""Rebuild and audit the geometric entropy development. Python 3.10+, stdlib only."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = ("GeoMI", "Entropy", "EntropyLaws", "LinearCost", "Roof",
           "Bridge", "Triangle", "GeneralizedEntropy")
REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = "depends on axioms: [propext, Classical.choice, Quot.sound]"


def run(*args, env=None):
    result = subprocess.run(args, cwd=ROOT, env=env, encoding="utf-8",
                            errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout or f"Failed with exit code {result.returncode}")
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--gap", action="store_true", help="Check the two-scale counterexample")
    group.add_argument("--nested", action="store_true", help="Check nested prices and both block converses")
    group.add_argument("--tree", action="store_true", help="Check the ultrametric criterion and AND test")
    args = parser.parse_args()
    gap = args.gap
    modules = (("GeoMI", "Entropy", "Roof", "Bridge", "Gap", "GapStability", "GapBlocks", "GapTV")
               if gap else MODULES)
    entry = "GapTV" if gap else "GeneralizedEntropy"
    check = "TwoScale.tv_gap" if gap else "Triangle.separation"
    record = "gap-verification.txt" if gap else "entropy-verification.txt"
    new = ("FreeClosure", "Nested", "Repair", "Visibility", "CutBound", "Scalene")
    if args.nested:
        modules = ("GeoMI", "Entropy", "EntropyLaws", "Roof", "Bridge", "Gap",
                   "GapStability", "GapBlocks", "GapTV", *new)
        entry, check, record = "Scalene", "Visibility.separation", "nested-verification.txt"
    if args.tree:
        new = ("TreeGeometry", "TreeSplit", "TreeGate", "TreeWitness", "TreeRouting")
        modules = ("GeoMI", "Entropy", "EntropyLaws", "Roof", "Bridge", "FreeClosure", "Nested", *new)
        entry, check, record = "TreeRouting", "Gate.raw_gap", "tree-verification.txt"
    counted = set(new) if args.nested or args.tree else {
        name for name in modules if (name.startswith("Gap") if gap else name != "GeoMI")
    }
    tools = ROOT / ".tools"
    cached = tools / "minimal/lean-4.19.0-windows/bin/lean.exe"
    local = cached.is_file() and (tools / "mathlib/.lake/build/lib/lean").is_dir()
    mathlib = tools / "mathlib" if local else ROOT / ".lake/packages/mathlib"
    if not mathlib.is_dir():
        raise SystemExit("Initialize the dependencies with lake update and lake exe cache get.")
    revision = run("git", "-C", mathlib, "rev-parse", "HEAD")
    if revision != REV:
        raise SystemExit(f"Wrong mathlib revision {revision}")
    cmd = [cached] if local else ["lake", "env", "lean"]
    version = run(*cmd, "--version")
    if "version 4.19.0," not in version:
        raise SystemExit(version)
    if not local:
        run("lake", "build", entry)
    report = [version, f"mathlib {revision}", "Mode " +
              ("isolated local build" if local else "Lake build and individual checks")]
    checks = []
    total = 0
    with TemporaryDirectory() as tmp:
        env = os.environ.copy()
        if local:
            packages = [mathlib, *(mathlib / ".lake/packages").iterdir()]
            env["LEAN_PATH"] = os.pathsep.join([tmp, *(str(p / ".lake/build/lib/lean")
                                                      for p in packages if p.is_dir())])
        for name in modules:
            source = ROOT / f"{name}.lean"
            text = source.read_text(encoding="utf-8-sig")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text):
                raise SystemExit(f"Review proof source {name}")
            print(f"Checking {source.name}", flush=True)
            output = run(*cmd, "-o", Path(tmp) / f"{name}.olean", source.name, env=env)
            lines = output.splitlines()
            expected = len(re.findall(r"^#print axioms ", text, re.MULTILINE))
            if len(lines) != expected or any(not line.endswith(ALLOWED) for line in lines):
                raise SystemExit(f"Unexpected Lean output for {name}\n{output}")
            count = len(re.findall(r"^theorem ", text, re.MULTILINE))
            if name in counted:
                total += count
                checks.extend(lines)
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            report.append(f"{source.name}  exit 0  {count} theorems  {expected} audits  SHA256 {digest}")
    summary = f"PASS  {total} new theorem declarations, {len(checks)} audits excluding GeoMI"
    if gap:
        summary = f"PASS  {total} theorem declarations, {len(checks)} audits in Gap modules"
    if args.nested:
        summary = f"PASS  {total} theorem declarations, {len(checks)} audits in six new modules"
        required = ("GeoEntropy.Roof.W_tensor", "GeoEntropy.Nested.additive",
                    "TwoScale.Repair.Network.full_gap", "Visibility.converse")
        if not all(any(name + "'" in line for line in checks) for name in required):
            raise SystemExit("Missing nested-price audit")
    if args.tree:
        summary = f"PASS  {total} theorem declarations, {len(checks)} audits in five tree modules"
        required = ("Tree.geometry", "Tree.obstruction", "Tree.factors", "Tree.bellman",
                    "Gate.Branch.rigid", "Gate.envelope", "Gate.lower", "Gate.gap", "Gate.detector",
                    "Gate.classification", "Gate.common", "Gate.joint")
        if not all(any(name + "'" in line for line in checks) for name in required):
            raise SystemExit("Missing tree audit")
    if not any(check + "'" in line for line in checks):
        raise SystemExit("Missing final audit")
    (ROOT / record).write_bytes(
        ("\n".join(report + [summary, ""] + checks) + "\n").encode("utf-8"))
    print(summary)


if __name__ == "__main__":
    main()
