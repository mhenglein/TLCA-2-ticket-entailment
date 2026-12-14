#!/usr/bin/env python3
"""Clean build, public signature checks, exact axioms, program and kernel replay."""
import difflib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
MODULES = ("Core Basic Merge Sound Normalize Forest Fit Parts AF Minimal Tree "
           "Read Short DecideForest Transfer Sharp Rules Termination Search Examples "
           "Steps Best Minimum Machine Transitions Constrained Constraints Family "
           "Shapes Small Regular Intersection Height Finiteness Window Table Cost "
           "Nonregular Boundary Generated Replay TypedSharp TypedWitness "
           "Inhabitants Outer Positions "
           "Use UseBridge Claims Pack Compile Compress Slots Algebra Combinators "
           "Weights Time Logic Clauses Circuit Satisfiability Names Verifier "
           "SatDefs Sat Realize Assignment Interpret Incidence Generator Formula "
           "Loop Membership Tableau Clocked Reductions Classification Blocks "
           "Ascend BinderTest ChainBound Largest Slice SingleInner Alternating "
           "Limit Beyond Layers Expose Cover Dickson Edges Heavy Pumping "
           "Vectors Decode Stock Encode EncodingSize").split()
SOURCES = [Path("Ticket", m + ".lean") for m in MODULES] + [Path("Ticket.lean")]
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
VERSION = "4.33.1"

def require(ok, reason):
    if not ok:
        raise SystemExit(reason)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

require(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected toolchain pin")
require(set(Path("Ticket").rglob("*.lean")) == set(SOURCES[:-1]), "Module list changed")
paths = SOURCES + [Path(p) for p in ("Audit.lean", "Smoke.lean", "Bench.lean", "lean-toolchain",
                                     "scripts/axioms.expected", "scripts/smoke.expected",
                                     "scripts/verify.py")]
hashes = {p: sha(p) for p in paths}
Path("build").mkdir(exist_ok=True)
out = Path(tempfile.mkdtemp(prefix="verify-", dir=ROOT / "build"))
print("Output", out, flush=True)
(out / "Ticket").mkdir()
(out / "tmp").mkdir()
env = os.environ.copy()
env.update(LEAN_PATH=str(out), TMPDIR=str(out / "tmp"), LEAN_NUM_THREADS="1")
for k in ("LEAN_SRC_PATH", "LEAN_SYSROOT"):
    env.pop(k, None)
lean = shutil.which("lean")
require(lean, "Put the pinned Lean installation on PATH")

def run(args, cwd=ROOT, log=None):
    print("+", *args, flush=True)
    p = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if log:
        (out / log).write_text(p.stdout)
    if p.stdout:
        print(p.stdout, end="", flush=True)
    require(p.returncode == 0, f"Exit {p.returncode} for {args[0]}")
    return p.stdout

def compare(name, actual):
    expected = Path("scripts", name + ".expected").read_text()
    if actual != expected:
        print("".join(difflib.unified_diff(expected.splitlines(True), actual.splitlines(True))))
        raise SystemExit(f"{name} differs from the reviewed contract")

version = run([lean, "--version"], log="version.txt")
require("version " + VERSION + "," in version and PIN in version, "Wrong Lean version or commit")
checker = Path(run([lean, "--print-prefix"]).strip()) / "bin" / "leanchecker"
require(checker.is_file(), "Missing bundled leanchecker")
flags = [lean, "-DwarningAsError=true"]
imports = {"Std"}
merged = ["import Std\n"]
for p in SOURCES:
    text = p.read_text()
    require(not re.search(r"\b(?:sorry|admit|unsafe|partial|implemented_by|native_decide|"
                          r"sorryAx|ofReduceBool|run_tac|extern|opaque)\b|^\s*axiom\s", text, re.M),
            f"Review unexpected escape or assumption in {p}")
    merged.append(f"\n/- {p} -/\n")
    for line in text.splitlines(keepends=True):
        if line.startswith("import "):
            require(line[7:].strip() in imports, f"Unexpected import in {p}")
        else:
            merged.append(line)
    name = ".".join(p.with_suffix("").parts)
    imports.add(name)
    run([*flags, "-o", str(out / p.with_suffix(".olean")), str(p)])

actual = run([*flags, "Audit.lean"], log="axioms.txt")
compare("axioms", actual)
require(actual.count("'Ticket.") == 188, "Incomplete axiom inventory")
for line in actual.splitlines():
    if "[" in line:
        require(set(line.split("[")[1].rstrip("]").split(", ")) <=
                {"propext", "Classical.choice", "Quot.sound"}, "Unexpected trusted axiom")
replay = run([str(checker), "-v", "Ticket"], log="modules.log")
require(set(re.findall(r"^replaying (\S+)", replay, re.M)) == imports - {"Std"},
        "Module replay coverage differs from build manifest")

# Check the same statements in a single file with no project imports.
stand = out / "Standalone.lean"
stand.write_text("".join(merged) + "\n" + Path("Audit.lean").read_text().removeprefix("import Ticket\n"))
single = run([*flags, "-o", "Standalone.olean", "Standalone.lean"], cwd=out,
             log="standalone-axioms.txt")
compare("axioms", single)
fresh = run([str(checker), "--fresh", "-v", "Standalone"], cwd=out, log="fresh.log")
require("replaying Standalone with --fresh" in fresh, "Fresh replay was not confirmed")
compare("smoke", run([*flags, "--run", "Smoke.lean"], log="smoke.txt"))
timed = run([*flags, "--run", "Bench.lean"], log="bench.txt")
require(re.fullmatch(r"PASS reversed application = false in [0-9]+ ms\n"
                     r"PASS Z = true in [0-9]+ ms\n", timed) is not None,
        "Unexpected benchmark results")
require(all(sha(p) == s for p, s in hashes.items()), "Inputs changed during verification")
(out / "sha256.txt").write_text("".join(f"{s}  {p}\n" for p, s in hashes.items()))
(out / "PASS").write_text("Clean build, axioms, module and fresh replay, smoke checks and benchmarks passed.\n")
print("PASS", out, flush=True)
