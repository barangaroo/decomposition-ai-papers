#!/usr/bin/env python3
"""Verifier A (Python 3 standard library). For each certificate, rebuild the multiplication
tensor of F_3[x]/(f) and check  sum_r a_r[i] b_r[j] c_r[k] = [x^k](x^i x^j mod f)  (mod 3)
for all i, j, k. Also runs two negative controls that must FAIL."""
import json, os, sys
P = 3
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")

def polymod(v, f):
    n = len(f) - 1; c = list(v)
    for d in range(len(c) - 1, n - 1, -1):
        t = c[d] % P
        if t:
            for s in range(n + 1):
                c[d - n + s] = (c[d - n + s] - t * f[s]) % P
    return (c + [0] * n)[:n]

def tensor(f):
    n = len(f) - 1
    M = [[[0] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            v = [0] * (i + j + 1); v[i + j] = 1
            M[i][j] = polymod(v, f)
    return M

def check(name, f, rank):
    d = json.load(open(os.path.join(D, name))); n = len(f) - 1; terms = d["terms"]
    assert d["dims"] == [n, n, n] and len(terms) == rank == d["rank"], (name, len(terms))
    M = tensor(f); S = [[[0] * n for _ in range(n)] for _ in range(n)]
    for t in terms:
        a, b, c = t["a"], t["b"], t["c"]
        assert len(a) == len(b) == len(c) == n
        assert any(x % P for x in a) and any(x % P for x in b) and any(x % P for x in c)
        for i in range(n):
            for j in range(n):
                ab = a[i] * b[j]
                if ab % P:
                    for k in range(n):
                        S[i][j][k] += ab * c[k]
    return all(S[i][j][k] % P == M[i][j][k] for i in range(n) for j in range(n) for k in range(n))

xn = lambda n: [0] * n + [1]
CERTS = [("T6_F3_rank13.json", xn(6), 13), ("T7_F3_rank16.json", xn(7), 16), ("T8_F3_rank19.json", xn(8), 19),
         ("T9_F3_rank23.json", xn(9), 23), ("T10_F3_rank28.json", xn(10), 28), ("T11_F3_rank31.json", xn(11), 31),
         ("C9_x9minus1_F3_rank23.json", [2] + [0] * 8 + [1], 23), ("C9_x9plus1_F3_rank23.json", [1] + [0] * 8 + [1], 23)]
ok = True
for name, f, r in CERTS:
    res = check(name, f, r); ok &= res
    print(f"[{'PASS' if res else 'FAIL'}] {name}: {r} terms, all {(len(f)-1)**3} tensor entries match mod 3" if res else f"[FAIL] {name}")
ctrl1 = check("T8_F3_rank19.json", [2] + [0] * 7 + [1], 19)      # T8 scheme against x^8 - 1: must fail
ctrl2 = check("T9_F3_rank23.json", [1] + [0] * 8 + [1], 23)      # T9 scheme against x^9 + 1: must fail
print(f"[{'PASS' if not ctrl1 else 'FAIL'}] negative control: T8 scheme does not compute x^8-1")
print(f"[{'PASS' if not ctrl2 else 'FAIL'}] negative control: T9 scheme does not compute x^9+1")
ok &= (not ctrl1) and (not ctrl2)
print("VERIFIER A: ALL CHECKS PASSED" if ok else "VERIFIER A: FAILURE"); sys.exit(0 if ok else 1)
