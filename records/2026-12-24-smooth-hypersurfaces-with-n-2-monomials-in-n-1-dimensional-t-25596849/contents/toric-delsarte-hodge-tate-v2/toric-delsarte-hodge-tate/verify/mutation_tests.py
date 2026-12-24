#!/usr/bin/env python3
"""
Mutation tests for verify_toric_delsarte.py.

Each mutant is a copy of the verifier source with ONE textual change that should make some assertion fail
(a singular matrix, a non-unimodular subdivision, a prime dividing m, a weakened Jacobian test, a stubbed
detector).  The test passes only if (i) the unmutated verifier exits 0, (ii) every substitution is applied
exactly once, and (iii) every mutant exits nonzero with an AssertionError.

Usage: python3 mutation_tests.py      (about 1 to 2 minutes; run from this directory)
"""
import os
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, "verify_toric_delsarte.py"), encoding="utf-8").read()

MUTANTS = [
    ("non-unimodular subdivision (v1 + 2 v2 instead of v1 + v2)",
     "v_sum = tuple(v1[k] + v2[k] for k in range(N))",
     "v_sum = tuple(v1[k] + 2 * v2[k] for k in range(N))"),
    ("column shift applied to the wrong column (breaks equal row sums)",
     "B = [[B0[j][k] + mu[k] for k in range(N)] for j in range(N)]",
     "B = [[B0[j][k] + mu[(k + 1) % N] for k in range(N)] for j in range(N)]"),
    ("singular Delsarte matrix (last row of chain-Fermat case zeroed)",
     "          [0, 0, 0, 3]], True),",
     "          [0, 0, 0, 0]], True),"),
    ("primes dividing m allowed in the Jacobian test",
     "if m % p != 0][:3]",
     "if True][:3]"),
    ("Jacobian test weakened to G = 0 only (derivative equations dropped)",
     "eqs = [G] + [sp.expand(t[l] * sp.diff(G, t[l])) for l in free]",
     "eqs = [G]"),
    ("singularity detector stubbed to always answer 'smooth'",
     "    gb = sp.groebner(eqs, *[t[l] for l in free], u, order=\"grevlex\", modulus=p)\n    return list(gb.exprs) != [1]",
     "    return False"),
    ("Fermat exponent in the Jacobian test multiplied by p (p now divides the exponent)",
     "G = sum(sp.Mul(*[t[l] ** (m * c[i][l]) for l in free]) for i in S)",
     "G = sum(sp.Mul(*[t[l] ** ((m * p) * c[i][l]) for l in free]) for i in S)"),
]


def run(source):
    with tempfile.TemporaryDirectory() as td:
        path = os.path.join(td, "v.py")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(source)
        return subprocess.run([sys.executable, path], capture_output=True, text=True, timeout=600)


def main():
    base = run(SRC)
    assert base.returncode == 0, "unmutated verifier must exit 0:\n" + base.stderr[-2000:]
    print("[PASS] unmutated verifier exits 0")
    for desc, old, new in MUTANTS:
        assert SRC.count(old) == 1, f"mutation text not found exactly once: {desc}"
        r = run(SRC.replace(old, new))
        assert r.returncode != 0 and "AssertionError" in r.stderr, \
            f"mutant NOT caught: {desc}\n{r.stdout[-500:]}\n{r.stderr[-500:]}"
        last = [ln for ln in r.stderr.strip().splitlines() if ln.strip()][-1][:120]
        print(f"[PASS] mutant caught: {desc}  ->  {last}")
    print(f"\nALL {len(MUTANTS)} MUTANTS CAUGHT, baseline passes.")


if __name__ == "__main__":
    main()
