#!/usr/bin/env python3
"""Verifier B (Python 3 standard library), written separately from verifier A and using a
different method: it runs each bilinear algorithm as a program. For every pair of inputs
(p, q) in a spanning set of F_3[x]/(f) x F_3[x]/(f) (all pairs of monomials, plus 200 random
pairs), compute  sum_r <a_r,p> <b_r,q> c_r  and compare with the product p*q reduced mod f by
schoolbook multiplication and repeated substitution of x^n."""
import json, os, random, sys
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")

def reduce_mod(prod, n, low):          # x^n = sum_k low[k] x^k in the quotient ring
    prod = [v % 3 for v in prod]
    while len(prod) > n:
        top = prod.pop()
        if top:
            base = len(prod) - n
            for k in range(n):
                prod[base + k] = (prod[base + k] + top * low[k]) % 3
    return prod + [0] * (n - len(prod))

def ring_mul(p, q, n, low):
    prod = [0] * (2 * n - 1)
    for i, pi in enumerate(p):
        if pi:
            for j, qj in enumerate(q):
                prod[i + j] += pi * qj
    return reduce_mod(prod, n, low)

def run_scheme(terms, p, q, n):
    out = [0] * n
    for t in terms:
        u = sum(x * y for x, y in zip(t["a"], p)) % 3
        if not u: continue
        v = sum(x * y for x, y in zip(t["b"], q)) % 3
        if not v: continue
        for k in range(n):
            out[k] = (out[k] + u * v * t["c"][k]) % 3
    return out

# name, n, coefficients of x^n in terms of 1..x^(n-1), expected number of products
JOBS = [("T6_F3_rank13.json", 6, [0]*6, 13), ("T7_F3_rank16.json", 7, [0]*7, 16), ("T8_F3_rank19.json", 8, [0]*8, 19),
        ("T9_F3_rank23.json", 9, [0]*9, 23), ("T10_F3_rank28.json", 10, [0]*10, 28), ("T11_F3_rank31.json", 11, [0]*11, 31),
        ("C9_x9minus1_F3_rank23.json", 9, [1] + [0]*8, 23),      # x^9 = 1
        ("C9_x9plus1_F3_rank23.json", 9, [2] + [0]*8, 23)]       # x^9 = -1 = 2
rng = random.Random(20261126); ok = True
for name, n, low, r in JOBS:
    terms = json.load(open(os.path.join(D, name)))["terms"]
    good = len(terms) == r
    for i in range(n):
        for j in range(n):
            p = [0]*n; q = [0]*n; p[i] = 1; q[j] = 1
            good &= run_scheme(terms, p, q, n) == ring_mul(p, q, n, low)
    for _ in range(200):
        p = [rng.randrange(3) for _ in range(n)]; q = [rng.randrange(3) for _ in range(n)]
        good &= run_scheme(terms, p, q, n) == ring_mul(p, q, n, low)
    print(f"[{'PASS' if good else 'FAIL'}] {name}: {r} products, {n*n} monomial pairs + 200 random pairs")
    ok &= good
# tamper test: change one coefficient of the T6 scheme
terms = json.loads(json.dumps(json.load(open(os.path.join(D, "T6_F3_rank13.json")))["terms"]))
terms[0]["c"][0] = (terms[0]["c"][0] + 1) % 3
bad = any(run_scheme(terms, [1 if k == i else 0 for k in range(6)], [1 if k == j else 0 for k in range(6)], 6)
          != ring_mul([1 if k == i else 0 for k in range(6)], [1 if k == j else 0 for k in range(6)], 6, [0]*6)
          for i in range(6) for j in range(6))
print(f"[{'PASS' if bad else 'FAIL'}] tamper test: a changed coefficient is detected"); ok &= bad
print("VERIFIER B: ALL CHECKS PASSED" if ok else "VERIFIER B: FAILURE"); sys.exit(0 if ok else 1)
