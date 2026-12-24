#!/usr/bin/env python3
"""Stress file: tries to break check_data.py and recomputes its numbers another way.

1. Independent recomputation: |det S| by exact Fraction Gaussian elimination (not Bareiss), the
   maximum of 4|w|^2 over the listed vertices with integer common denominators, and the colouring
   modulus list read from the Lean data file lean/ChiLean/Kernel7Data.lean (header line) compared
   with the certificate.
2. Mutations: each must make check_data.check fail (AssertionError). Applied to in-memory or
   temporary copies only; data/ is never modified.
     a. one byte of the r7 certificate changed (published checksum)
     b. one entry of S changed (index no longer 832, or column outside ker phi)
     c. one colouring modulus changed (product no longer 832)
     d. the largest vertex of r7 scaled by 101/100 (4|w|^2 >= 1)
     e. one vertex deleted (vertex count)
3. Boundary: the largest vertex of each certificate is within 1 percent of the bound 4|w|^2 < 1,
   so the bound is not loose; reported, not asserted beyond < 1.
Refuses to run under python -O.
"""
import copy
import json
import shutil
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    sys.exit("Verification requires assertions (do not run with python -O)")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_data as C  # noqa: E402

ROOT = C.ROOT


def det_frac(M):
    A = [[F(x) for x in r] for r in M]
    n, d = len(A), F(1)
    for k in range(n):
        p = next((i for i in range(k, n) if A[i][k] != 0), None)
        if p is None:
            return F(0)
        if p != k:
            A[k], A[p] = A[p], A[k]
            d = -d
        d *= A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n):
                A[i][j] -= f * A[k][j]
    return d


def max4w2_int(V):
    best = None
    for w in V:
        fr = [F(x) for x in w]
        den = 1
        for x in fr:
            den = den * x.denominator // __import__("math").gcd(den, x.denominator)
        num = sum((x.numerator * (den // x.denominator)) ** 2 for x in fr)
        val = F(4 * num, den * den)
        best = val if best is None or val > best else best
    return best


def must_fail(label, name, mutate_raw=None, mutate_json=None):
    td = Path(tempfile.mkdtemp())
    try:
        (td / "data" / name).mkdir(parents=True)
        src = ROOT / "data" / name / "certificate.json"
        if mutate_raw is not None:
            raw = mutate_raw(src.read_bytes())
            e = C.EXPECTED[name]
        else:
            c = json.loads(src.read_bytes())
            mutate_json(c)
            raw = json.dumps(c).encode()
            e = dict(C.EXPECTED[name])
            import hashlib
            e["sha"] = hashlib.sha256(raw).hexdigest()   # isolate the mutated property from the checksum
        (td / "data" / name / "certificate.json").write_bytes(raw)
        old = C.ROOT
        C.ROOT = td
        try:
            C.check(name, e)
        except AssertionError as ex:
            print(f"mutation {label}: rejected ({str(ex)[:70]})")
            return True
        finally:
            C.ROOT = old
        raise AssertionError(f"mutation {label} was NOT rejected")
    finally:
        shutil.rmtree(td)


def main():
    certs = {n: json.loads((ROOT / "data" / n / "certificate.json").read_bytes()) for n in C.EXPECTED}
    for n, c in certs.items():
        k = C.EXPECTED[n]["k"]
        d1, d2 = abs(det_frac(c["S"])), abs(C.det_int(c["S"]))
        assert d1 == d2 == k, (n, d1, d2)
        m = max4w2_int(c["vertices"])
        assert m < 1
        print(f"{n}: |det S| = {d1} (two methods agree); max 4|w|^2 = {m.numerator}/{m.denominator} "
              f"= {float(m):.6f} (< 1, slack {float(1 - m):.4f})")
    hdr = (ROOT / "lean" / "ChiLean" / "Kernel7Data.lean")
    if hdr.exists():
        t = hdr.read_text()
        mods = certs["r7-832"]["coloring_map"]["moduli"]
        assert "[" + ", ".join(map(str, mods)) + "]" in t, "moduli not found in Kernel7Data.lean"
        print("Kernel7Data.lean contains the colouring moduli", mods)
    n7 = "r7-832"
    must_fail("a (byte flip)", n7, mutate_raw=lambda b: b[:200] + bytes([b[200] ^ 1]) + b[201:])

    def mb(c):
        c["S"][6][6] += 2
    must_fail("b (S entry)", n7, mutate_json=mb)

    def mc(c):
        c["coloring_map"]["moduli"][5] = 24
    must_fail("c (modulus)", n7, mutate_json=mc)

    def md(c):
        V = c["vertices"]
        i = max(range(len(V)), key=lambda j: sum(F(x) ** 2 for x in V[j]))
        V[i] = [str(F(x) * F(101, 100)) for x in V[i]]
    must_fail("d (vertex scaled 1.01)", n7, mutate_json=md)

    def me(c):
        c["vertices"].pop()
    must_fail("e (vertex deleted)", n7, mutate_json=me)
    print("STRESS OK: recomputation agrees, 5 of 5 mutations rejected")


if __name__ == "__main__":
    main()
