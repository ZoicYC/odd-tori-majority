#!/usr/bin/env python3
"""Reproduce the mathematical checks in an isolated build directory.

Usage:
    python verify.py                 # Lean + Python checks
    python verify.py --release       # also kernel replays and the JS catalogue

Requires Python >= 3.10 and the pinned Lean release. The second invocation
also requires leanchecker from that distribution, and Node.js >= 18.
No packages, repository-specific Lean caches, or network I/O are used by
this script. Install the toolchain before starting.
"""
import argparse
import csv
import hashlib
from itertools import product
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
TOOLS = ("OddTori.lean", "Specification.lean", "lean-toolchain",
         "torus.py", "audit.py", "checks/packing.py", "torus27.csv",
         "torus.html", "webcheck.cjs")


def need(test, why):
    if not test:
        raise RuntimeError(why)


def sha(source):
    return hashlib.sha256(source.read_bytes()).hexdigest()


def certificate(path):
    """Check the CSV without importing the colouring generator.

    At each site, try all bit assignments on just the labels that influence
    the update. Every local assignment extends to a global message, and
    every global message has one of these local restrictions.
    """
    with path.open(encoding="utf-8", newline="") as f:
        board = [list(map(int, line)) for line in csv.reader(f)]
    need(len(board) == 27 and all(len(r) == 27 for r in board), "CSV shape")
    need({c for r in board for c in r} == set(range(171)), "CSV labels")
    tested = 0
    for i, j in product(range(27), repeat=2):
        c = board[i][j]
        around = [board[(i + di) % 27][(j + dj) % 27]
                  for di, dj in ((0, -1), (1, 0), (0, 1), (-1, 0))]
        need(around.count(c) >= 2, ("degree", i, j))
        labels = sorted({c, *around})
        for word in product((0, 1), repeat=len(labels)):
            val = dict(zip(labels, word))
            ones = sum(val[a] for a in around)
            updated = val[c] if ones == 2 else int(ones > 2)
            need(updated == val[c], ("unstable", i, j, word))
            tested += 1
    print(f"CSV: 171 labels, 729 cells, {tested} local bit assignments; all stable.")


def run(tmp, release):
    for name in TOOLS:
        dest = tmp / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, dest)
        print("SHA256", name, sha(dest))

    env = os.environ.copy()
    env["LEAN_PATH"] = str(tmp)
    env.pop("LEAN_SRC_PATH", None)
    env.pop("PYTHONPATH", None)
    env["PYTHONUTF8"] = "1"

    def execute(*argv):
        command = [str(a) for a in argv]
        label = "python" if command[0] == sys.executable else Path(command[0]).stem
        print("\n$", " ".join([label, *command[1:]]), flush=True)
        result = subprocess.run(command, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=1800)
        output = result.stdout.decode("utf-8", "replace").replace("\r\n", "\n").strip()
        print(output)
        print("[exit", str(result.returncode) + "]", flush=True)
        need(result.returncode == 0, f"command failed: {label}")
        return output

    execute(sys.executable, "-B", "--version")
    version = execute("lean", "--version")
    pinned = (tmp / "lean-toolchain").read_text(encoding="utf-8").strip()
    need(pinned == "leanprover/lean4:v4.36.0" and "version 4.36.0," in version,
         "use Lean 4.36.0")
    expected = {
        "OddTori": ("GridMax.exact_odd_tori", "GridMax.exact_local",
                    "GridMax.exact_bit_capacity", "GridMax.improvement",
                    "Torus27.exact_171"),
        "Specification": ("TorusSpec.exact",)
    }
    standard = {"propext", "Classical.choice", "Quot.sound"}
    for mod, theorems in expected.items():
        source = (tmp / (mod + ".lean")).read_text(encoding="utf-8")
        forbidden = r"\b(sorry|admit|axiom|sorryAx|unsafe|native_decide|run_tac|extern|implemented_by)\b"
        need(not re.search(forbidden, source), f"unexpected proof shortcut in {mod}")
        imports = re.findall(r"^import\s+(.+)$", source, re.MULTILINE)
        need(imports == (["Std"] if mod == "OddTori" else ["OddTori"]), "unexpected imports")
        report = execute("lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean")
        need(not any(s in report for s in ("sorryAx", "warning:", "error:")), "compiler diagnostics")
        for thm in theorems:
            pattern = re.escape("'" + thm + "' depends on axioms: ") + r"\[([^\]]*)\]"
            found = re.search(pattern, report)
            need(found is not None, "missing axiom report for " + thm)
            names = {item.strip() for item in found.group(1).split(",")}
            need(names <= standard, ("unexpected dependency", thm, names))
        if mod == "OddTori":
            need("'Torus27.counterexample' does not depend on any axioms" in report,
                 "unexpected dependency for the finite counterexample")
    if release:
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=tmp,
                                              env=env).decode().strip())
        checker = prefix / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
        need(checker.is_file(), "leanchecker not found in the active toolchain")
        for mod in expected:
            need("replaying " + mod in execute(checker, "-v", mod), "missing replay")
        # Specification imports OddTori; replay their transitive closure from scratch.
        fresh = execute(checker, "-v", "--fresh", "Specification")
        need("replaying Specification with --fresh" in fresh, "missing fresh replay")
    certificate(tmp / "torus27.csv")
    for args in (("--check", "torus27.csv"), ("5", "5", "--local"),
                 ("13", "15"), ("15", "15", "--local"), ("25", "25"),
                 ("27", "35"), ("39", "39"), ("99", "99"), ("1001", "27")):
        execute(sys.executable, "-B", "torus.py", *args)
    execute(sys.executable, "-B", "audit.py")
    results = execute(sys.executable, "-B", "checks/packing.py")
    if release:
        execute("node", "--version")
        catalogue = execute("node", "webcheck.cjs")
        def fingerprint(s):
            match = re.search(r"27x27 catalogue SHA-256: ([0-9a-f]{64})", s)
            need(match, "catalogue fingerprint missing")
            return match.group(1)
        need(fingerprint(results) == fingerprint(catalogue), "catalogues disagree")
    print("\nPASS:", "release checks" if release else "core checks",
          "completed. The counting theorem is not a Lean theorem.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true",
                        help="also run leanchecker and the Node.js checks")
    args = parser.parse_args()
    need(sys.version_info >= (3, 10), "Python >= 3.10 required")
    with TemporaryDirectory(prefix="odd-tori-") as directory:
        run(Path(directory), args.release)
