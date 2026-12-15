#!/usr/bin/env python3
"""Rebuild the unchanged project, then check the isolated order-three lemmas."""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = HERE / "Inner.lean"
EXPECTED = """'Ticket.Inner.atomic' depends on axioms: [propext, Quot.sound]
'Ticket.Inner.argument' depends on axioms: [propext, Quot.sound]
'Ticket.Inner.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ticket.Inner.bound' depends on axioms: [propext, Quot.sound]
'Ticket.Inner.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ticket.Inner.edge' depends on axioms: [propext, Quot.sound]
'Ticket.Inner.path' depends on axioms: [propext, Quot.sound]
'Ticket.Inner.cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
"""


def require(test, why):
    if not test:
        raise SystemExit(why)


def main():
    raw = SOURCE.read_bytes()
    src = raw.decode()
    require(src.startswith("import Ticket\n"), "Missing project import")
    rest = src.removeprefix("import Ticket\n")
    require(not re.search(
        r"\b(?:sorry|admit|unsafe|partial|implemented_by|native_decide|sorryAx|"
        r"ofReduceBool|run_tac|extern|opaque|axiom|import)\b", rest), "Review Lean source")
    (ROOT / "build").mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="inner-", dir=ROOT / "build"))
    (out / "tmp").mkdir()
    print("Output", out, flush=True)
    env = dict(os.environ)
    env.update(LEAN_NUM_THREADS="1", TMPDIR=str(out / "tmp"))
    for k in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PATH"):
        env.pop(k, None)

    def run(args, log, cwd=out):
        print("+", *args, flush=True)
        proc = subprocess.run(args, cwd=cwd, text=True, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / log).write_text(proc.stdout)
        if proc.returncode:
            print(proc.stdout[-3000:])
            raise SystemExit(f"Failed, see {out / log}")
        return proc.stdout

    base_log = run([sys.executable, "scripts/verify.py"], "base.log", ROOT)
    last = base_log.splitlines()[-1]
    require(last.startswith("PASS "), "Missing base verification")
    base = Path(last.removeprefix("PASS "))
    require(base.parent == ROOT / "build" and (base / "PASS").is_file(), "Wrong base")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, base]))
    lean = shutil.which("lean")
    require(lean, "Use the pinned toolchain on PATH")
    checker = Path(run([lean, "--print-prefix"], "prefix.txt").strip()) / "bin/leanchecker"
    flags = [lean, "-DwarningAsError=true", "-o"]
    (out / "Inner.lean").write_bytes(raw)
    require(run([*flags, "Inner.olean", "Inner.lean"], "axioms.txt") == EXPECTED,
            "Unexpected axiom list for the new module")
    require("replaying Inner" in run([str(checker), "-v", "Inner"], "module.log"),
            "Module replay missing")
    (out / "InnerStandalone.lean").write_text((base / "Standalone.lean").read_text()
                                              + "\n" + rest)
    env["LEAN_PATH"] = str(out)
    actual = run([*flags, "InnerStandalone.olean", "InnerStandalone.lean"], "combined.txt")
    require(actual == (ROOT / "scripts/axioms.expected").read_text() + EXPECTED,
            "Unexpected standalone axioms")
    fresh = run([str(checker), "--fresh", "-v", "InnerStandalone"], "fresh.log")
    require("replaying InnerStandalone with --fresh" in fresh, "Missing fresh replay")
    require(SOURCE.read_bytes() == raw, "Lean input changed during verification")
    digest = hashlib.sha256(raw).hexdigest()
    (out / "PASS").write_text("Inner.lean " + digest + "\n")
    print("PASS project build, 8 additional axiom queries, module and fresh standalone replay")
    print(digest, " Inner.lean")


if __name__ == "__main__":
    main()
