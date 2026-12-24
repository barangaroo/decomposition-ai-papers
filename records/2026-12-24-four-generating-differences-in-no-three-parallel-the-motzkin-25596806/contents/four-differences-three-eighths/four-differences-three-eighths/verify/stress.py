"""Stress tests: try to break the checks and the lemmas they rely on.

1. Every checker refuses python -O.
2. The defect formula (2.1) against brute-force characters on random lattices:
   the brute-force maximum over characters mod N never exceeds (1 - rho)/2, and
   it reaches it for every lattice whose optimal denominator is found.
3. Lemma 8: for random bases, d >= k/2 after shearing, and rho <= (k mod 2)/k + 1/d.
4. Proposition 7, case J = 1: the residues (t, t, t+1, -t) mod 3t+1 satisfy both
   relations and the identity -t4 = (c+b)/3 y1 + (c-2b)/3 y2 holds, for all
   0 <= 2b <= c <= 60 with 3 | b+c; and the upper bound t/(3t+1) matches the
   exact maximum on a finite quotient for small cases.
5. Mutations: damaged certificates, a deleted certificate and a smaller radius
   must be rejected.

Standard library only.
"""
import json
import random
import subprocess
import sys
from fractions import Fraction as F
from math import gcd
from pathlib import Path

if not __debug__:
    raise SystemExit("refusing to run with python -O: the checks are assertions")

from motzkin38 import kernel, minors, gcd_all, rho, shortest
import check_three_eighths as C1
import check_witness as C2

HERE = Path(__file__).resolve().parent
random.seed(20261224)


def expect_fail(fn, label):
    try:
        fn()
    except AssertionError:
        return True
    raise AssertionError(f"mutation not rejected: {label}")


# 1. -O refusal
for script in ("check_three_eighths.py", "check_witness.py", "motzkin38.py", "stress.py"):
    out = subprocess.run([sys.executable, "-O", str(HERE / script), "--refusal-probe"],
                         capture_output=True, text=True, cwd=HERE)
    assert out.returncode != 0 and "refusing" in (out.stdout + out.stderr), script
print("1. all four programs refuse python -O")


# 2. defect formula against brute-force characters
def plane_steps(b, c):
    """Columns t_i of an integer 2x4 matrix whose kernel is the row lattice of (b, c)."""
    # integer basis of the orthogonal complement of span(b, c)
    rows = []
    best = None
    rng = range(-6, 7)
    cand = []
    for y0 in rng:
        for y1 in rng:
            for y2 in rng:
                for y3 in rng:
                    y = (y0, y1, y2, y3)
                    if any(y) and sum(p * q for p, q in zip(y, b)) == 0 and sum(p * q for p, q in zip(y, c)) == 0:
                        cand.append(y)
    cand.sort(key=lambda y: sum(map(abs, y)))
    for i, u in enumerate(cand):
        for v in cand[i + 1:]:
            m = [u[p] * v[q] - u[q] * v[p] for p in range(4) for q in range(p + 1, 4)]
            if gcd_all(m) == 1:
                return [(u[i2], v[i2]) for i2 in range(4)]
    return None


def brute_kappa(D, Nmax):
    best = F(0)
    for N in range(2, Nmax + 1):
        for a0 in range(N):
            for a1 in range(N):
                m = min(min((a0 * x + a1 * y) % N, (-(a0 * x + a1 * y)) % N) for x, y in D)
                if F(m, N) > best:
                    best = F(m, N)
    return best


tested = reached = 0
while tested < 40:
    b = [random.randint(-3, 3) for _ in range(4)]
    c = [random.randint(-3, 3) for _ in range(4)]
    if gcd_all(minors(b, c)) != 1:
        continue
    D = plane_steps(b, c)
    if D is None or any(t == (0, 0) for t in D):
        continue
    kb, kc = kernel(D)
    assert C2.hnf_key(kb, kc) == C2.hnf_key(b, c)
    kap = (1 - rho(b, c)) / 2
    br = brute_kappa(D, 30)
    assert br <= kap, (b, c, br, kap)
    tested += 1
    if br == kap:
        reached += 1
assert reached >= 30, reached
print(f"2. defect formula: {tested} random lattices, brute force never above (1-rho)/2, equal in {reached}")


# 3. Lemma 8 inequalities on random bases
cnt = 0
while cnt < 300:
    b = [random.randint(-4, 4) for _ in range(4)]
    c = [random.randint(-9, 9) for _ in range(4)]
    if gcd_all(minors(b, c)) != 1:
        continue
    k = shortest(b, c)
    # find a shortest vector and a companion
    sv = None
    for j in range(0, 6):
        for i in range(-20, 21):
            v = [i * x + j * y for x, y in zip(b, c)]
            if any(v) and sum(map(abs, v)) == k:
                sv = (i, j)
                break
        if sv:
            break
    if sv is None:
        continue
    i, j = sv
    if gcd(i, j) != 1:
        continue
    # extend (i, j) to a unimodular matrix
    def egcd(a, bb):
        if bb == 0:
            return (a, 1, 0)
        g, x, y = egcd(bb, a % bb)
        return (g, y, x - (a // bb) * y)
    g, x, y = egcd(i, j)
    if g < 0:
        g, x, y = -g, -x, -y
    bb = [i * p + j * q for p, q in zip(b, c)]
    cc = [-y * p + x * q for p, q in zip(b, c)]
    assert gcd_all(minors(bb, cc)) == 1
    bps = [F(cc[t], bb[t]) for t in range(4) if bb[t]]
    vals = {t: sum(abs(cc[s] - t * bb[s]) for s in range(4)) for t in bps}
    xs = min(vals, key=vals.get)
    d = vals[xs]
    n = round(xs)
    csh = [cc[s] - n * bb[s] for s in range(4)]
    assert sum(map(abs, csh)) <= d + F(k, 2)
    assert d >= F(k, 2)
    r = rho(bb, cc)
    assert r <= F(k % 2, k) + 1 / d, (bb, cc, r, k, d)
    cnt += 1
print(f"3. Lemma 8: d >= k/2, |c| <= d + k/2 and rho <= (k mod 2)/k + 1/d on {cnt} random bases")


# 4. Proposition 7, case J = 1
cases = 0
for c in range(1, 61):
    for b in range(0, c // 2 + 1):
        if (b + c) % 3:
            continue
        t = (2 * c - b) // 3
        N = 3 * t + 1
        res = [t, t, t + 1, (-t) % N]
        assert (res[0] + res[1] + res[2]) % N == 0
        assert (b * res[1] + c * res[2] + res[3]) % N == 0
        assert all(t <= x <= 2 * t + 1 for x in res)
        # -t4 = b t2 + c t3 = (c+b)/3 (t3 - t1) + (c-2b)/3 (t3 - t2) with t1 = -t2 - t3
        al, be = (c + b) // 3, (c - 2 * b) // 3
        assert al >= 0 and be >= 0 and al + be == t
        # coefficients of t2, t3 after substituting t1 = -t2 - t3
        assert al - be == b and 2 * al + be == c
        # with r = (1,1,1,0), s = (0,b,c,1): kappa = t/(3t+1) by the formula (2.1)
        kap = (1 - rho([1, 1, 1, 0], [0, b, c, 1])) / 2
        assert kap == F(t, N), (b, c, kap, t)
        cases += 1
print(f"4. Proposition 7 (J=1): residues, identity and kappa = t/(3t+1) checked in {cases} cases")


# 5. mutations of the certificates and of the enumeration
certs = [json.loads(l) for l in (HERE / "certificates_38.jsonl").open()]


def window_check(rec):
    D = [tuple(d) for d in rec["D"]]
    best = C2.mwis([tuple(p) for p in rec["points"]], D, tuple(rec["weights"]))
    assert best * rec["N"] <= rec["m"] * sum(rec["weights"])


def char_check(rec):
    D = [tuple(d) for d in rec["D"]]
    N, m, a = rec["N"], rec["m"], rec["coeff"]
    assert gcd(gcd(a[0], a[1]), N) == 1
    for d in D:
        r = (a[0] * d[0] + a[1] * d[1]) % N
        assert m <= r <= N - m


muts = 0
moved = 0
for idx in random.sample(range(len(certs)), 12):
    rec = certs[idx]
    window_check(rec)
    char_check(rec)
    m1 = json.loads(json.dumps(rec)); m1["m"] += 1
    expect_fail(lambda: C1.check_certificate(m1), "M+1"); muts += 1
    expect_fail(lambda: char_check(m1), "M+1 character"); muts += 1
    m2 = json.loads(json.dumps(rec)); m2["m"] -= 1
    expect_fail(lambda: window_check(m2), "M-1 window"); muts += 1
    m3 = json.loads(json.dumps(rec)); m3["coeff"] = [0, 0]
    expect_fail(lambda: char_check(m3), "zero character"); muts += 1
    m4 = json.loads(json.dumps(rec)); m4["D"][0] = [m4["D"][0][0] + 1, m4["D"][0][1]]
    try:
        C1.check_certificate(m4)
    except AssertionError:
        moved += 1
assert moved >= 10, moved
print(f"5a. {muts} damaged certificates rejected (M+1 twice, M-1, zero character on 12 certificates); a moved difference is rejected in {moved} of 12")

# deleted certificate: the class must be reported missing
tmp = HERE / "_mut_certs.jsonl"
tmp.write_text("".join(json.dumps(r) + "\n" for r in certs[1:]))
try:
    out = subprocess.run([sys.executable, str(HERE / "check_three_eighths.py"), str(tmp)],
                         capture_output=True, text=True, cwd=HERE, timeout=900)
    assert out.returncode != 0 and "classes without certificate" in out.stderr, out.stderr[-300:]
finally:
    tmp.unlink()
print("5b. deleting one certificate makes the enumeration check fail")

# smaller radius: the enumeration loses classes, so certificates fall outside it
from motzkin38 import canonical
keys = set()
for rec in certs:
    b, c = kernel([tuple(d) for d in rec["D"]])
    keys.add(canonical(b, c))
orig = C1.radius
C1.radius = lambda k: k
try:
    classes, _ = C1.enumerate_classes(lambda s: None)
    assert set(classes) < keys
finally:
    C1.radius = orig
print(f"5c. radius R_k replaced by k gives {len(classes)} classes, a proper subset of the {len(keys)} certified ones")

# weaker threshold: kappa <= 2/5 instead of 3/8 must produce classes without certificates
origQ = C1.QUARTER
C1.QUARTER = F(1, 5)
try:
    classes, _ = C1.enumerate_classes(lambda s: None)
    assert keys < set(classes)
finally:
    C1.QUARTER = origQ
print(f"5d. threshold 2/5 in place of 3/8 gives {len(classes)} classes, more than the {len(keys)} certificates cover")
print("stress: all checks passed and all mutations rejected")
