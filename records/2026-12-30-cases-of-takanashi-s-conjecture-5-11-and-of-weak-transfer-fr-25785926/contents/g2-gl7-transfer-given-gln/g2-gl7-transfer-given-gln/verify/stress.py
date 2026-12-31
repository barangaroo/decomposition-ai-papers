#!/usr/bin/env python3
"""Stress file for the archive (run from verify/):  python3 -B stress.py [--no-gap]

1. Runs the four verification programs; each must exit 0.
2. Runs each program under `python -O`; each must refuse (non-zero exit).
3. Runs the three `--mutate` controls; each must be rejected (non-zero exit).
4. Recomputes the defining equations of Theorem 1(1) by an independent exact expansion
   (Laurent polynomials with integer coefficients, standard library only) and checks that
   four altered versions are rejected.
5. Runs the GAP programs `census.g` and `xad.g` (GAP 4 with ctbllib), unless --no-gap is given.
Needs Python 3.10+ with sympy (used by audit_checks.py).
"""
import itertools, re, shutil, subprocess, sys
from collections import defaultdict

if not __debug__:
    raise RuntimeError("stress.py requires assertions (refusing to run under python -O).")

PROGRAMS = ["micro_test.py", "verifier_a.py", "verifier_b.py", "audit_checks.py"]
MUTATE = ["micro_test.py", "verifier_b.py", "audit_checks.py"]

def run(args, timeout=600):
    p = subprocess.run([sys.executable, "-B"] + args, capture_output=True, text=True, timeout=timeout)
    return p.returncode, (p.stdout + p.stderr).strip().splitlines()[-1:] or [""], None

for prog in PROGRAMS:
    rc, last, dt = run([prog])
    assert rc == 0, (prog, rc, last)
    print(f"run      {prog:24s} exit 0   {re.sub(r' in [0-9.]+s\.', '.', last[0])[:90]}")
for prog in PROGRAMS:
    p = subprocess.run([sys.executable, "-B", "-O", prog], capture_output=True, text=True, timeout=600)
    assert p.returncode != 0, (prog, "ran under -O")
    print(f"-O       {prog:24s} refused (exit {p.returncode})")
for prog in MUTATE:
    rc, last, dt = run([prog, "--mutate"])
    assert rc != 0, (prog, "mutant accepted")
    print(f"--mutate {prog:24s} rejected (exit {rc})")

# 4. Independent expansion for Theorem 1(1). Laurent polynomials in u, v, w as dicts {(i,j,k): coeff}.
def mul(a, b):
    r = defaultdict(int)
    for (e1, c1), (e2, c2) in itertools.product(a.items(), b.items()):
        r[tuple(x + y for x, y in zip(e1, e2))] += c1 * c2
    return {e: c for e, c in r.items() if c}
def add(*ps):
    r = defaultdict(int)
    for p in ps:
        for e, c in p.items():
            r[e] += c
    return {e: c for e, c in r.items() if c}
def sc(k, p):
    return {e: k * c for e, c in p.items() if k * c}
ONE = {(0, 0, 0): 1}
def mono(i, j, k):
    return {(i, j, k): 1}

def elementary(eigs):
    """e_0..e_8 of a list of Laurent monomials, via prod (1 + x T)."""
    e = [ONE] + [{} for _ in eigs]
    for x in eigs:
        for j in range(len(eigs), 0, -1):
            e[j] = add(e[j], mul(e[j - 1], x))
    return e

# Generic element of X_Ad: eigenvalues {1, 1, u^{+-1}, v^{+-1}, (uv)^{+-1}}; here w is unused (exponent 0).
gen = [ONE, ONE, mono(1, 0, 0), mono(-1, 0, 0), mono(0, 1, 0), mono(0, -1, 0), mono(1, 1, 0), mono(-1, -1, 0)]
e = elementary(gen)
eqs = {
    "e8 = 1": add(e[8], sc(-1, ONE)),
    "e7 = e1": add(e[7], sc(-1, e[1])),
    "e6 = e2": add(e[6], sc(-1, e[2])),
    "e5 = e3": add(e[5], sc(-1, e[3])),
    "e3 = e1^2 - e1": add(e[3], sc(-1, mul(e[1], e[1])), e[1]),
    "e4 = 2e3 - 2e2 + 2e1 - 2": add(e[4], sc(-2, e[3]), sc(2, e[2]), sc(-2, e[1]), sc(2, ONE)),
}
for name, p in eqs.items():
    assert p == {}, (name, p)
print("Theorem 1(1): the six equations hold identically on {1,1,u^{+-1},v^{+-1},(uv)^{+-1}} (independent expansion)")

# Converse identity: for eigenvalues {1,1,u^{+-1},v^{+-1},w^{+-1}},
#   u^2 v^2 w^2 (e3 - e1^2 + e1) = -(u - vw)(uv - w)(uw - v)(uvw - 1).
gen3 = [ONE, ONE, mono(1, 0, 0), mono(-1, 0, 0), mono(0, 1, 0), mono(0, -1, 0), mono(0, 0, 1), mono(0, 0, -1)]
e3 = elementary(gen3)
lhs = mul(mono(2, 2, 2), add(e3[3], sc(-1, mul(e3[1], e3[1])), e3[1]))
rhs = sc(-1, mul(mul(add(mono(1, 0, 0), sc(-1, mono(0, 1, 1))), add(mono(1, 1, 0), sc(-1, mono(0, 0, 1)))),
                 mul(add(mono(1, 0, 1), sc(-1, mono(0, 1, 0))), add(mono(1, 1, 1), sc(-1, ONE)))))
assert add(lhs, sc(-1, rhs)) == {}
print("Theorem 1(1): factorisation u^2v^2w^2(e3 - e1^2 + e1) = -(u-vw)(uv-w)(uw-v)(uvw-1) holds")
# The fourth equation is equivalent to det(1 - g) = 0 for palindromic char polys: 2 - 2e1 + 2e2 - 2e3 + e4.
assert add(sc(2, ONE), sc(-2, e3[1]), sc(2, e3[2]), sc(-2, e3[3]), e3[4]) == {}  # 1 is an eigenvalue

# Mutations: altered equations must fail on the generic element.
mutants = {
    "e3 = e1^2 + e1": add(e[3], sc(-1, mul(e[1], e[1])), sc(-1, e[1])),
    "e4 = 2e3 - 2e2 + 2e1 - 1": add(e[4], sc(-2, e[3]), sc(2, e[2]), sc(-2, e[1]), ONE),
    "e6 = e2 + 1": add(e[6], sc(-1, e[2]), sc(-1, ONE)),
}
for name, p in mutants.items():
    assert p != {}, name
    print(f"mutation rejected: {name}")
# A torus element outside X_Ad (eigenvalues 1,1,u,1/u,v,1/v,w,1/w with w = u v^2) must violate e3 = e1^2 - e1.
bad = [ONE, ONE, mono(1, 0, 0), mono(-1, 0, 0), mono(0, 1, 0), mono(0, -1, 0), mono(1, 2, 0), mono(-1, -2, 0)]
eb = elementary(bad)
assert add(eb[3], sc(-1, mul(eb[1], eb[1])), eb[1]) != {}
print("mutation rejected: torus element with w = u v^2 is outside X_Ad")

# 5. GAP census.
if "--no-gap" in sys.argv:
    print("GAP census skipped (--no-gap)")
else:
    gap = shutil.which("gap")
    assert gap, "GAP not found (install GAP 4 with ctbllib, or pass --no-gap)"
    for g, ok in (("census.g", "census OK"), ("xad.g", "xad OK")):
        p = subprocess.run([gap, "-q", "-b", g], capture_output=True, text=True, timeout=600)
        assert p.returncode == 0 and ok in p.stdout, p.stdout + p.stderr
        print(f"{g}: " + " | ".join(p.stdout.strip().splitlines()[-3:]))
print("stress.py: all checks passed")
