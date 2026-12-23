"""Main verifier for the X-ray bounds X(W) <= 45 in R^7 and X(W) <= 106 in R^8.

Run from verify/:  python3 check.py      (needs a C99 compiler `cc` with pthreads)

It checks, with every conclusion an assertion:
 1. the two line sets in ../data are the sets defined in Section 2 of the paper
    (rebuilt here from the definition, compared exactly) and have the published SHA-256;
 2. the 106-line set in R^8 is invariant under W(B5) x W(B3) (exact integers);
 3. exact rational facts used by the reduction: s* = (d-2)/(2(d-1)), s_max = (d-1)/(2d),
    and the derivative of log((1-s)(1-2s)^(d-2)(2(d-1)s-(d-2))) at s_max is 2d^2/(d+1) > 0;
 4. certifier A (cw_haar_verify.c, 64/128/256-bit integer arithmetic with outward rounding):
    STATUS: CERTIFIED for both sets, i.e. s_0 > s* and P(s_U) < 2V(s_L) on every band;
 5. certifier B (refbb.c, separate code; every pruning comparison an exact __int128 inequality;
    only the final sum of charged measures is in double with a relative inflation):
    the extra pruning vectors are checked here to lie in conv(+-n_l) (exact integers);
    P(s_a) = 0 for one s_a > s*, and an upper bound for P(s_max) at s_max exactly;
    then the exact comparison  P_upper < 2V^{(d)}(s_a)  in rational arithmetic
    (pi < 355/113), which with Lemma 3 of the paper covers every s in [s_a, s_max].

What it does not check: the paper proofs (Theorem 2 is cited from the earlier record;
Proposition 4 and Lemma 3 are proved on paper).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import hashlib
import os
import re
import subprocess
import sys
from fractions import Fraction as Fr
from math import isqrt
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
THREADS = str(min(8, os.cpu_count() or 1))

SHA256 = {
    "d7_k45.txt": "c5465767f5986814fa2babd011fe20d60ccfd54d0c44c99000bc28ca946ae003",
    "d8_k106.txt": "b0d39e1847dc1c3eb1d9c2c106ddca3aeb09a40388510ab9adf0c6edca326bb6",
}
PI_HI = Fr(355, 113)  # > pi
assert PI_HI > Fr(314159265358979, 10 ** 14)


# ---------- line sets ----------
def canon(v):
    v = tuple(int(x) for x in v)
    for x in v:
        if x:
            return v if x > 0 else tuple(-y for y in v)
    raise ValueError("zero vector")


def read_lines(path):
    t = Path(path).read_text().split()
    d, k = int(t[0]), int(t[1])
    assert len(t) == 2 + d * k, "line file has the wrong number of entries"
    Z = [tuple(int(x) for x in t[2 + d * i: 2 + d * (i + 1)]) for i in range(k)]
    return d, Z


def define_d7():
    """Section 2: the pole e7; (5h, +-3) for h in {+-1}^6 with an even number of -1;
    (10 e_i, +-3) for i = 1..6."""
    S = {canon((0,) * 6 + (1,))}
    for h in product((1, -1), repeat=6):
        if h.count(-1) % 2 == 0:
            for t in (3, -3):
                S.add(canon(tuple(5 * x for x in h) + (t,)))
    for i in range(6):
        for t in (3, -3):
            v = [0] * 7; v[i] = 10; v[6] = t
            S.add(canon(v))
    return S


def define_d8():
    """Section 2: e_i +- e_j (1 <= i < j <= 5); (+-1,...,+-1, 0,0,0);
    4 e_i +- 5 f_j; 6 e_i + 5 (+-1, +-1, +-1)   (e_i in the first 5 coordinates, f_j in the last 3)."""
    S = set()
    for i in range(5):
        for j in range(i + 1, 5):
            for sg in (1, -1):
                v = [0] * 8; v[i] = 1; v[j] = sg; S.add(canon(v))
    for h in product((1, -1), repeat=5):
        S.add(canon(h + (0, 0, 0)))
    for i in range(5):
        for j in range(3):
            for sg in (1, -1):
                v = [0] * 8; v[i] = 4; v[5 + j] = 5 * sg; S.add(canon(v))
        for h in product((1, -1), repeat=3):
            v = [0] * 8; v[i] = 6
            for j in range(3):
                v[5 + j] = 5 * h[j]
            S.add(canon(v))
    return S


def check_lines():
    out = {}
    for name, d, k, S in (("d7_k45.txt", 7, 45, define_d7()), ("d8_k106.txt", 8, 106, define_d8())):
        p = DATA / name
        assert hashlib.sha256(p.read_bytes()).hexdigest() == SHA256[name], f"{name}: SHA-256 differs"
        dd, Z = read_lines(p)
        C = [canon(z) for z in Z]
        assert dd == d and len(Z) == k, f"{name}: wrong d or k"
        assert len(set(C)) == k, f"{name}: repeated line"
        assert set(C) == S and len(S) == k, f"{name}: not the set defined in the paper"
        out[d] = Z
    print(f"1. line sets: d=7 k={len(out[7])}, d=8 k={len(out[8])}, equal to the definitions, SHA-256 as published")
    return out


def bc_generators(a, b):
    """Adjacent transpositions and one sign change in each block: they generate W(B_a) x W(B_b)."""
    gens = []
    for lo, hi in ((0, a), (a, a + b)):
        for i in range(lo, hi - 1):
            gens.append(lambda v, i=i: v[:i] + (v[i + 1], v[i]) + v[i + 2:])
        gens.append(lambda v, lo=lo: v[:lo] + (-v[lo],) + v[lo + 1:])
    return gens


def check_invariance(Z, a, b):
    S = {canon(z) for z in Z}
    G = bc_generators(a, b)
    for g in G:
        assert {canon(g(z)) for z in Z} == S, "line set is not invariant"
    print(f"2. d=8 line set invariant under the {len(G)} generators of W(B{a}) x W(B{b}), "
          f"group order {group_order(a, b)}")


def group_order(a, b):
    o = 1
    for i in range(1, a + 1):
        o *= 2 * i
    for i in range(1, b + 1):
        o *= 2 * i
    return o


# ---------- exact constants ----------
def s_star(d):
    return Fr(d - 2, 2 * (d - 1))


def s_max(d):
    return Fr(d - 1, 2 * d)


def sphere_area_coeff(d):
    """|S^{d-1}| = c * pi^m with c rational, via |S^0| = 2, |S^1| = 2 pi, |S^n| = 2 pi |S^{n-2}| / (n-1)."""
    c, m = (Fr(2), 0) if (d - 1) % 2 == 0 else (Fr(2), 1)
    n = 0 if (d - 1) % 2 == 0 else 1
    while n < d - 1:
        n += 2
        c, m = c * 2 / (n - 1), m + 1
    return c, m


def twoV_sq_lower(d, s):
    """Rational lower bound for (2V^{(d)}(s))^2, with
    2V^{(d)}(s) = 2 d^{d/2} / ((d-1)! 2^{(d-1)/2} |S^{d-1}|) * sqrt((1-s)(1-2s)^{d-2}(2(d-1)s-(d-2)))."""
    s = Fr(s)
    assert s_star(d) < s <= s_max(d), "s outside the window of Theorem 2"
    fact = 1
    for i in range(2, d):
        fact *= i
    c, m = sphere_area_coeff(d)
    K = Fr(4 * d ** d) / (fact ** 2 * 2 ** (d - 1) * c ** 2 * PI_HI ** (2 * m))
    return K * (1 - s) * (1 - 2 * s) ** (d - 2) * (2 * (d - 1) * s - (d - 2))


def check_exact_facts():
    for d in (7, 8):
        sm = s_max(d)
        der = -1 / (1 - sm) - Fr(2 * (d - 2)) / (1 - 2 * sm) + Fr(2 * (d - 1)) / (2 * (d - 1) * sm - (d - 2))
        assert der == Fr(2 * d * d, d + 1) and der > 0
        assert 1 - 2 * sm > 0 and 2 * (d - 1) * sm - (d - 2) > 0
    print("3. exact: s*=5/12, s_max=3/7 (d=7); s*=3/7, s_max=7/16 (d=8); "
          "d/ds log(...) at s_max = 49/4 (d=7), 128/9 (d=8)")
    assert (s_star(7), s_max(7), s_star(8), s_max(8)) == (Fr(5, 12), Fr(3, 7), Fr(3, 7), Fr(7, 16))


# ---------- certifier A: cw_haar_verify.c ----------
def build(src, exe, extra=(), std="c99"):
    r = subprocess.run(["cc", f"-std={std}", "-O3", "-pthread", "-Wall", "-Wextra", *extra, "-I.", src, "-o", exe, "-lm"],
                       cwd=HERE, capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    return str(HERE / exe)


def run_A(exe, name, sym, split):
    cmd = [exe, "--mode", "arbitrary", "--file", str(DATA / name), "--nbands", "16", "--max-depth", "60",
           "--max-nodes", "150000", "--v-div", "1", "--symmetry", sym, "--threads", THREADS,
           "--band-mode", "uniform"]
    if split:
        cmd += ["--sym-split", str(split)]
    cmd.append("--require-certify")
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=3600)
    return r


def check_A():
    exe = build("cw_haar_verify.c", "cw_haar_verify", ("-Werror",))
    res = {}
    for d, name, sym, split in ((7, "d7_k45.txt", "prod_d1", 0), (8, "d8_k106.txt", "prod_bc", 5)):
        r = run_A(exe, name, sym, split)
        out = r.stdout
        assert r.returncode == 0 and "STATUS: CERTIFIED" in out, f"certifier A failed on {name}:\n{out[-3000:]}\n{r.stderr}"
        m = re.search(r"Certified s_0 in \[([0-9.]+), ([0-9.]+)\]", out)
        w = re.search(r"Worst (\d+)-band ratio <= ([0-9.]+)", out)
        assert m and w
        s0lo, s0hi = Fr(m.group(1)), Fr(m.group(2))
        assert s0lo > s_star(d), "certified s_0 lower bound is not above s*"
        assert Fr(w.group(2)) < 1
        for line in out.splitlines():
            if line.startswith(("Dim:", "Symmetry:", "Thresholds:", "Certified s_0", "  Band", "Worst")):
                print("   A", f"d={d}", line.strip())
        res[d] = (s0lo, s0hi, Fr(w.group(2)))
        print(f"4. certifier A, d={d}: STATUS: CERTIFIED, s_0 in [{m.group(1)}, {m.group(2)}], "
              f"worst band ratio <= {w.group(2)}")
    return res


# ---------- certifier B: refbb.c ----------
def check_weights(Z, name):
    """data/<name>: rows 'W | i:sg:c ...' with W = sum c * sg * z_i (exact integers), c >= 0 and
    sum c * ub|z_i| <= D, where ub|z| = (isqrt(|z|^2 S^2) + 1)/S >= |z|.  Then W/D lies in
    conv(+-z/|z|), so |<u, W/D>| <= max_l |<u, n_l>| for every u: a valid extra pruning vector.
    Writes the plain vector file read by refbb and returns its path."""
    lines = (DATA / name).read_text().splitlines()
    nw, D = map(int, lines[0].split())
    assert len(lines) == 1 + nw and D > 0
    d = len(Z[0])
    S = 10 ** 12
    out = [f"{nw} {D}"]
    for row in lines[1:]:
        left, right = row.split("|")
        W = [int(x) for x in left.split()]
        assert len(W) == d
        acc = [0] * d
        tot = Fr(0)
        for item in right.split():
            i, sg, c = (int(x) for x in item.split(":"))
            assert 0 <= i < len(Z) and sg in (1, -1) and c >= 0
            for j in range(d):
                acc[j] += c * sg * Z[i][j]
            n2 = sum(x * x for x in Z[i])
            tot += c * Fr(isqrt(n2 * S * S) + 1, S)
        assert acc == W, "pruning vector is not the stated combination"
        assert tot <= D, "pruning vector is not in conv(+-n_l)"
        out.append(" ".join(map(str, W)))
    path = HERE / ("_" + name.replace("_cert", ""))
    path.write_text("\n".join(out) + "\n")
    return path, nw


def run_B(exe, linefile, p, q, hb, wfile=None, chamber=None, sc=20):
    cmd = [exe, str(linefile), str(p), str(q), str(hb), str(sc), str(wfile) if wfile else "-"]
    if chamber:
        cmd += [str(c) for c in chamber]
    env = dict(os.environ, NTH=THREADS)
    r = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=7200)
    assert r.returncode == 0, r.stderr
    m = re.search(r"leaves=(\d+) nodes=(\d+) P_upper=([0-9.e+-]+)", r.stdout)
    assert m, r.stdout
    return int(m.group(1)), int(m.group(2)), m.group(3), r.stdout.strip()


def p_upper_rational(txt):
    """refbb prints P_upper with 7 significant digits (round to nearest); add one unit of the
    last printed digit so that the rational value is an upper bound for the computed one."""
    mant, exp = txt.lower().split("e")
    return (Fr(mant) + Fr(1, 10 ** 6)) * Fr(10) ** int(exp)


RUNS_B = {
    7: dict(name="d7_k45.txt", w="w7_cert.txt", s_a=Fr(4167, 10000), hb=7, ch=None),
    8: dict(name="d8_k106.txt", w="w8_cert.txt", s_a=Fr(4288, 10000), hb=8, ch=(5, 3)),
}


def check_B(Z):
    exe = build("refbb.c", "refbb", ("-Wno-unused-function",), std="gnu11")
    res = {}
    for d, R in RUNS_B.items():
        s_a, sm = R["s_a"], s_max(d)
        assert s_star(d) < s_a < sm
        wpath, nw = check_weights(Z[d], R["w"])
        print(f"   B d={d}: {nw} extra pruning vectors checked exactly to lie in conv(+-n_l)")
        lv, nd, P, line = run_B(exe, DATA / R["name"], s_a.numerator, s_a.denominator, R["hb"], wpath, R["ch"])
        print("   B", line)
        assert lv == 0 and Fr(P) == 0, f"d={d}: boxes survive at s_a"
        lv, nd, P, line = run_B(exe, DATA / R["name"], sm.numerator, sm.denominator, R["hb"], wpath, R["ch"])
        print("   B", line)
        Pu = p_upper_rational(P)
        V2 = twoV_sq_lower(d, s_a)
        assert Pu > 0 and Pu * Pu < V2, f"d={d}: P upper bound is not below 2V(s_a)"
        ratio = float(Pu * Pu / V2) ** 0.5  # display only
        res[d] = (Pu, ratio)
        print(f"5. certifier B, d={d}: P({float(s_a)}) = 0 (s_0 > {float(s_a)} > s* = {s_star(d)}); "
              f"P({sm}) <= {float(Pu):.7e} < 2V({float(s_a)}) (exact, ratio about {ratio:.4f})")
    return res


if __name__ == "__main__":
    Z = check_lines()
    check_invariance(Z[8], 5, 3)
    check_exact_facts()
    check_A()
    check_B(Z)
    print("all assertions held: X(W) <= 45 and I(W) <= 90 in R^7; X(W) <= 106 and I(W) <= 212 in R^8 "
          "(given Theorem 2, Lemma 3 and Proposition 4 of the paper)")
