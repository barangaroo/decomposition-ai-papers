#!/usr/bin/env python3
"""Mutation test for the verifiers in this package (standard library only).

Copies the package to a temporary directory, changes one witness value in one
file, runs the affected program, and asserts that it exits with a nonzero
code. Each mutation is applied to a fresh copy. The unmutated programs are run
first and must exit 0. Refuses to run under `python -O`.
"""
import os
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    sys.exit("refusing to run under python -O: the checks are assert statements")

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (description, file, old text, new text, program to run)
MUTATIONS = [
    ("Q* element 30 -> 31 in verify_all.py (Theorem 2)",
     "verify/verify_all.py", "0, 6, 7, 19, 22, 23, 29, 30,", "0, 6, 7, 19, 22, 23, 29, 31,",
     "verify/verify_all.py"),
    ("coset-bound basis vector 144 -> 128 in verify_all.py (Theorem 2, maximum family)",
     "verify/verify_all.py", "h_basis = [1, 2, 36, 104, 144]", "h_basis = [1, 2, 36, 104, 128]",
     "verify/verify_all.py"),
    ("fiber A_3 element 63 -> 62 of Lambda** in independent_check.py (Theorem 1)",
     "verify/independent_check.py", "[0, 6, 8, 14, 17, 23, 25, 31, 32, 35, 36, 39, 56, 59, 60, 63]",
     "[0, 6, 8, 14, 17, 23, 25, 31, 32, 35, 36, 39, 56, 59, 60, 62]",
     "verify/independent_check.py"),
    ("h_min plane element 217 -> 216 in independent_check.py (Theorem 2, dual function)",
     "verify/independent_check.py", "P = [0, 100, 189, 217]", "P = [0, 100, 189, 216]",
     "verify/independent_check.py"),
    ("f_7 sequence last entry 15 -> 3 in independent_check.py (Theorem 3(a))",
     "verify/independent_check.py", "a = [1, 1, 1, 2, 2, 4, 8, 15]", "a = [1, 1, 1, 2, 2, 4, 8, 3]",
     "verify/independent_check.py"),
    ("Q* element 23 -> 24 in data/witnesses.json",
     "data/witnesses.json", "[0, 6, 7, 19, 22, 23, 29,", "[0, 6, 7, 19, 22, 24, 29,",
     "verify/witnesses_consistency.py"),
]


def run(pkg, prog):
    r = subprocess.run([sys.executable, prog], cwd=pkg, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, universal_newlines=True)
    return r.returncode, r.stdout.strip().splitlines()[-1:] or [""]


def main():
    progs = sorted({m[4] for m in MUTATIONS})
    with tempfile.TemporaryDirectory() as tmp:
        base = os.path.join(tmp, "base")
        shutil.copytree(ROOT, base, ignore=shutil.ignore_patterns("logs", "__pycache__"))
        for prog in progs:
            code, last = run(base, prog)
            assert code == 0, "unmutated %s exited %d: %s" % (prog, code, last[0])
            print("unmutated %s: exit 0" % prog)
        for k, (desc, path, old, new, prog) in enumerate(MUTATIONS, 1):
            pkg = os.path.join(tmp, "m%d" % k)
            shutil.copytree(base, pkg)
            fp = os.path.join(pkg, path)
            text = open(fp, encoding="utf-8").read()
            assert text.count(old) >= 1, "mutation %d: target text not found" % k
            open(fp, "w", encoding="utf-8").write(text.replace(old, new, 1))
            code, last = run(pkg, prog)
            assert code != 0, "mutation %d (%s) was NOT caught" % (k, desc)
            print("mutation %d: %s -> %s exit %d (caught): %s" % (k, desc, prog, code, last[0][:120]))
    print("[OK] all %d mutations made the affected program exit nonzero." % len(MUTATIONS))


if __name__ == "__main__":
    main()
