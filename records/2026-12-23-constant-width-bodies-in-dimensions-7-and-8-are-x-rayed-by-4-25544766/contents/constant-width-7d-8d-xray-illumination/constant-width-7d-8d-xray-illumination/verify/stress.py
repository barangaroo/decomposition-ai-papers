"""Stress tests (tries to break the result; every check asserts).  Run from verify/ after check.py
has built the two programs, or alone (it builds them):  python3 stress.py

1. Independent recomputation
   a. exact rational points u with max_l <u,l>^2/(|u|^2|l|^2) just above the certified s_a:
      upper bounds for s_0, consistent with both certifiers and below s_max;
   b. Monte Carlo (seeded, floating point, a sanity check and not part of the proof): no random
      point has max_l <u,l>^2 below s_a; and on the four axes of R^4 certifier B's Weyl-chamber
      mode (used for d = 8 with |G| = 184320) agrees with its full-sphere mode and with sampling;
   c. 2V^{(d)}(s) recomputed with math.gamma, compared with the exact rational lower bound.
2. Boundary cases: certifier B must find uncovered boxes just above the witnesses of 1a
   (so it does not report P = 0 where P > 0); the reduction refuses s outside (s*, s_max];
   s_0 < s_max, so the covering threshold of the earlier method is not met by these sets.
3. Mutations, each of which must be rejected.
4. python -O must be refused.
5. (added after a review of an earlier version) 1d: an independent facet-cap Monte Carlo estimate of P_L(s_max) for L_7
   and L_8, compared with program B's bound; 2b: an exact audit of program B's pruning rule on random
   boxes, which the shipped refbb.c passes and two code mutants of it fail.
"""
import os
import random
import subprocess
import sys
from fractions import Fraction as Fr
from math import gamma, isqrt, pi, sqrt
from pathlib import Path

import check  # carries the __debug__ guard

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
MUTATIONS = 0

# exact witnesses (integer coordinates; rounded normals of the facets of conv(+-n_l) nearest the origin,
# as found by a separately written program; the values are checked exactly here)
WITNESS = {
    7: (-311110366, -311110366, 311110366, -311110366, 311110366, 311110366, 647504472),
    8: (0, 0, 0, 0, 0, 840208071, 0, 542264139),
}


def dec_up(x, digits=9):
    """Decimal string of the exact rational x rounded UP to `digits` places (safe for upper bounds)."""
    x = Fr(x)
    n = -((-x.numerator * 10 ** digits) // x.denominator)
    s = str(n).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


def sqrt_sci_down(x2, sig=7):
    """Scientific string of sqrt(x2) (x2 an exact positive rational) rounded DOWN to `sig` significant
    digits (safe for lower bounds); exact integer arithmetic."""
    x2 = Fr(x2)
    e = 0
    while Fr(10) ** (2 * e) > x2:
        e -= 1
    while Fr(10) ** (2 * (e + 1)) <= x2:
        e += 1
    k = sig - 1 - e
    m = isqrt((x2 * Fr(10) ** (2 * k)).numerator // (x2 * Fr(10) ** (2 * k)).denominator)
    assert Fr(m, 1) ** 2 <= x2 * Fr(10) ** (2 * k)
    ms = str(m)
    return ms[0] + "." + ms[1:] + f"e{e:+03d}"


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        print(f"   mutation rejected: {label}")
        return
    raise AssertionError(f"mutation accepted: {label}")


def hole_value(Z, u):
    nu = sum(Fr(x) ** 2 for x in u)
    return max(Fr(sum(a * b for a, b in zip(z, u))) ** 2 / (nu * sum(a * a for a in z)) for z in Z)


def exes():
    return (check.build("refbb.c", "refbb", ("-Wno-unused-function",), std="gnu11"),
            check.build("cw_haar_verify.c", "cw_haar_verify", ("-Werror",)))


def independent_recomputation(Z, B):
    print("1a. exact upper bounds for s_0 from rational points")
    for d in (7, 8):
        v = hole_value(Z[d], WITNESS[d])
        s_a = Fr(check.RUNS_B[d]["s_a"])
        assert check.s_star(d) < s_a < v < check.s_max(d)
        print(f"    d={d}: s_0 <= {dec_up(v)}  (exact value {v.numerator}/{v.denominator} rounded up; certified s_0 > {float(s_a)}; s_max = {check.s_max(d)})")
    # certifier A reported s_0 <= 0.419269401 for d = 7 (its own best hole); the witness must not beat a
    # certified lower bound of either program
    assert hole_value(Z[7], WITNESS[7]) > Fr("0.417089147")

    print("1b. Monte Carlo on the sphere (floating point, sanity check only)")
    rnd = random.Random(20261220)
    for d in (7, 8):
        N = [[x / sqrt(sum(y * y for y in z)) for x in z] for z in Z[d]]
        best = 1.0
        for _ in range(100000):
            u = [rnd.gauss(0, 1) for _ in range(d)]
            r2 = sum(x * x for x in u)
            best = min(best, max(sum(a * b for a, b in zip(u, l)) ** 2 for l in N) / r2)
        assert best > float(check.RUNS_B[d]["s_a"])
        print(f"    d={d}: smallest max_l <u,l>^2 over 100000 random u is {best:.5f} > s_a = {check.RUNS_B[d]['s_a']}")
    # The chamber restriction of certifier B (used for d = 8 with |G| = 184320): on the four coordinate
    # axes of R^4 (invariant under W(B_a) x W(B_b) for every split) the full-sphere run and the chamber
    # runs must agree with each other and with a direct Monte Carlo estimate.
    tmp = HERE / "_axes4.txt"
    try:
        tmp.write_text("4 4\n1 0 0 0\n0 1 0 0\n0 0 1 0\n0 0 0 1\n")
        vals = {}
        for ch in (None, (2, 2), (3, 1)):
            lv, nd, P, line = check.run_B(B, tmp, 3, 10, 8, None, ch)
            vals[ch] = float(P)
        n, hits = 400000, 0
        for _ in range(n):
            u = [rnd.gauss(0, 1) for _ in range(4)]
            if max(x * x for x in u) <= 0.3 * sum(x * x for x in u):
                hits += 1
        p = hits / n
        se = sqrt(p * (1 - p) / n)
        print(f"    four axes in R^4, s = 0.3: full sphere {vals[None]:.6f}, chamber W(B2)xW(B2) {vals[(2, 2)]:.6f}, "
              f"chamber W(B3)xW(B1) {vals[(3, 1)]:.6f}, Monte Carlo {p:.6f} +- {se:.6f}")
        for v in vals.values():
            assert p - 4 * se <= v <= 1.5 * p, "chamber multiplier or measure bound inconsistent"
    finally:
        tmp.unlink(missing_ok=True)

    print("1c. 2V^(d) by the Gamma function (floating point) against the exact rational lower bound")
    for d in (7, 8):
        for s in (Fr(check.RUNS_B[d]["s_a"]), check.s_max(d)):
            area = 2 * pi ** (d / 2) / gamma(d / 2)
            c = 2 * d ** (d / 2) / (gamma(d) * 2 ** ((d - 1) / 2) * area)
            sf = float(s)
            v = c * sqrt((1 - sf) * (1 - 2 * sf) ** (d - 2) * (2 * (d - 1) * sf - (d - 2)))
            lo = sqrt(float(check.twoV_sq_lower(d, s)))
            assert lo <= v <= lo * (1 + 1e-5), (d, s, v, lo)
            print(f"    d={d}, s={s}: 2V = {v:.6e} (floating point), exact lower bound {sqrt_sci_down(check.twoV_sq_lower(d, s))} (rounded down)")


def facet_normals(Z, certname, split=None):
    """Unit normals of the facets of Z = conv(+-n_l) listed in a certificate file (floating point).
    Each certificate row names the vertices of one facet; the normal a solves <a, v> = 1 on d independent
    vertices.  For d = 8 the file holds one facet per orbit of G; the orbit is expanded here."""
    import itertools
    d = len(Z[0])
    out = []
    for row in (DATA / certname).read_text().splitlines()[1:]:
        verts = []
        for item in row.split("|")[1].split():
            i, sg, c = (int(x) for x in item.split(":"))
            nz = sqrt(sum(x * x for x in Z[i]))
            verts.append([sg * x / nz for x in Z[i]])
        rows, basis = [], []
        for v in verts:
            r = list(v)
            for b, piv in basis:
                r = [x - r[piv] * y for x, y in zip(r, b)]
            piv = max(range(d), key=lambda j: abs(r[j]))
            if abs(r[piv]) > 1e-9:
                basis.append(([x / r[piv] for x in r], piv))
                rows.append(v)
            if len(rows) == d:
                break
        assert len(rows) == d, "facet without d independent vertices"
        M = [list(r) + [1.0] for r in rows]
        for c in range(d):
            p = max(range(c, d), key=lambda i: abs(M[i][c]))
            M[c], M[p] = M[p], M[c]
            for i in range(d):
                if i != c:
                    f = M[i][c] / M[c][c]
                    M[i] = [x - f * y for x, y in zip(M[i], M[c])]
        out.append([M[i][d] / M[i][i] for i in range(d)])
    if split:
        orb = set()
        for v in out:
            for pa in itertools.permutations(range(split)):
                for pb in itertools.permutations(range(d - split)):
                    base = [v[i] for i in pa] + [v[split + i] for i in pb]
                    for sg in itertools.product((1, -1), repeat=d):
                        orb.add(tuple(round(x * y, 12) for x, y in zip(base, sg)))
        out = [list(v) for v in orb]
    return out


def facet_cap_monte_carlo(Z):
    """1d. Independent estimate of P_L(s_max) for L_7 and L_8 themselves (capmc.c, floating point, a sanity
    check, not part of the proof): sample the caps around facet normals of conv(+-n_l) that must contain
    every hole point, and compare with program B's bound."""
    print("1d. facet-cap Monte Carlo estimate of P_L(s_max) (floating point, sanity check only)")
    exe = check.build("capmc.c", "capmc", (), std="gnu11")
    for d, cert, split, per, bound in ((7, "w7_cert.txt", None, 50000, "2.780124e-07"),
                                       (8, "w8_cert.txt", 5, 5000, "3.105568e-08")):
        F = facet_normals(Z[d], cert, split)
        tmp = HERE / f"_facets{d}.txt"
        try:
            tmp.write_text("\n".join(" ".join(f"{x:.15g}" for x in v) for v in F) + "\n")
            sm = check.s_max(d)
            r = subprocess.run([exe, str(DATA / check.RUNS_B[d]["name"]), str(tmp), str(sm.numerator),
                                str(sm.denominator), str(per), "1"], capture_output=True, text=True, timeout=3600)
        finally:
            tmp.unlink(missing_ok=True)
        assert r.returncode == 0, r.stderr
        est = float(r.stdout.split("estimate=")[1].split()[0])
        hits = int(r.stdout.split("hits=")[1].split()[0])
        assert hits >= 20, "too few hole samples for a meaningful comparison"
        assert 0 < est <= float(bound), "program B's bound is below the Monte Carlo estimate"
        print(f"    d={d}: {len(F)} facets, {r.stdout.strip()}; program B: P(s_max) <= {bound}")


PRUNE_MUTANTS = [
    ("linear test without the box radius (lo = am - r -> lo = am)", "i128 lo=am-r;", "i128 lo=am;"),
    ("vertex test checking only one vertex of the box",
     "for(long msk=0;msk<(1L<<(d-1)) && ok;msk++)", "for(long msk=0;msk<1 && ok;msk++)"),
]


def prune_audit(src_dir, d_name, p, q, nboxes=200000):
    import shutil, tempfile
    with tempfile.TemporaryDirectory() as td:
        for f in ("refbb.c", "prunecheck.c"):
            shutil.copy(src_dir / f, Path(td) / f)
        r = subprocess.run(["cc", "-std=gnu11", "-O2", "-Wno-unused-function", "-o", "pc", "prunecheck.c", "-lm", "-lpthread"],
                           cwd=td, capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        r = subprocess.run([str(Path(td) / "pc"), str(DATA / d_name), str(p), str(q), "20", str(nboxes), "1"],
                           capture_output=True, text=True, timeout=3600)
        assert r.returncode == 0, r.stderr
        return r.stdout.strip()


def pruning_soundness():
    """2b. Exact audit of program B's pruning rule: boxes it discards must contain no hole point
    (vertices and random interior points checked in __int128).  The shipped refbb.c must pass; code
    mutants that weaken the rule must be caught."""
    import shutil, tempfile
    print("2b. exact audit of program B's pruning rule (prunecheck.c)")
    for d_name in ("d7_k45.txt", "d8_k106.txt"):
        for p, q in ((3, 7), (7, 16), (45, 100), (55, 100)):
            out = prune_audit(HERE, d_name, p, q)
            assert out.endswith("unsound=0") and " pruned=0 " not in out, out
            print(f"    {d_name} s={p}/{q}: {out}")
    for label, a, b in PRUNE_MUTANTS:
        src = (HERE / "refbb.c").read_text()
        assert a in src, f"mutation site not found: {a}"
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "refbb.c").write_text(src.replace(a, b, 1))
            shutil.copy(HERE / "prunecheck.c", Path(td) / "prunecheck.c")

            def audit(td=td):
                outs = [prune_audit(Path(td), "d7_k45.txt", p, q) for p, q in ((45, 100), (55, 100))]
                assert all(o.endswith("unsound=0") for o in outs), outs
            must_fail(f"program B with {label}", audit)


def boundary_cases(Z, B):
    print("2. boundary cases")
    for d in (7, 8):
        v = hole_value(Z[d], WITNESS[d])
        s = Fr(round((float(v) + 0.0005) * 10000), 10000)
        R = check.RUNS_B[d]
        wpath, nw = check.check_weights(Z[d], R["w"])
        lv, nd, P, line = check.run_B(B, DATA / R["name"], s.numerator, s.denominator, R["hb"], wpath, R["ch"])
        assert lv > 0 and float(P) > 0, f"certifier B claims P({s}) = 0 above an exact hole"
        print(f"    d={d}: at s = {float(s)} (above the exact hole value <= {dec_up(v, 6)}) certifier B keeps {lv} boxes, P <= {P}")
    for d in (7, 8):
        for bad in (check.s_star(d), check.s_max(d) + Fr(1, 10 ** 6)):
            must_fail(f"2V lower bound requested at s = {bad} outside (s*, s_max], d={d}",
                      lambda d=d, bad=bad: check.twoV_sq_lower(d, bad))
        assert hole_value(Z[d], WITNESS[d]) < check.s_max(d)
    print("    s_0 < s_max for both sets: the fixed-covering threshold (d-1)/(2d) is not met; the averaging step is needed")


def mutations(Z, A):
    print("3. mutations")
    # (a) one byte of a line file
    p = DATA / "d7_k45.txt"
    orig = p.read_bytes()
    try:
        p.write_bytes(orig.replace(b"10 0 0 0 0 0 3", b"10 0 0 0 0 0 4", 1))
        must_fail("d7 line file with one entry changed", check.check_lines)
    finally:
        p.write_bytes(orig)
    # (a2) a pruning-vector certificate with one coefficient enlarged (vector no longer proved in the hull)
    p = DATA / "w8_cert.txt"
    orig = p.read_text()
    try:
        rows = orig.splitlines()
        left, right = rows[1].split("|")
        items = right.split()
        i, sg, c = items[0].split(":")
        items[0] = f"{i}:{sg}:{int(c) * 3}"
        W = [int(x) for x in left.split()]
        z = Z[8][int(i)]
        W = [W[j] + 2 * int(c) * int(sg) * z[j] for j in range(8)]
        rows[1] = " ".join(map(str, W)) + " | " + " ".join(items)
        p.write_text("\n".join(rows) + "\n")
        must_fail("pruning vector pushed outside conv(+-n_l)", lambda: check.check_weights(Z[8], "w8_cert.txt"))
    finally:
        p.write_text(orig)
    # (b) d=8 set with one line moved breaks the symmetry used by certifier B
    Z8 = list(Z[8])
    Z8[-1] = tuple(Z8[-1][:7]) + (Z8[-1][7] + 1,)
    must_fail("d8 set with one line perturbed: invariance", lambda: check.check_invariance(Z8, 5, 3))
    # (c) the P bound printed by certifier B, enlarged past the ratio slack (x10 for d=7, x20 for d=8);
    #     the unenlarged bound must pass the same comparison
    for d, f in ((7, 10), (8, 20)):
        Pu = check.p_upper_rational("2.780124e-07" if d == 7 else "3.105568e-08")
        s_a = Fr(check.RUNS_B[d]["s_a"])
        assert Pu ** 2 < check.twoV_sq_lower(d, s_a)

        def cmp(Pu=Pu, d=d, s_a=s_a, f=f):
            assert (f * Pu) ** 2 < check.twoV_sq_lower(d, s_a)
        must_fail(f"d={d}: P upper bound multiplied by {f}", cmp)
    # (d) s_a below s*
    must_fail("d=7: s_a = 0.41 < s* = 5/12", lambda: check.twoV_sq_lower(7, Fr("0.41")))
    # (e) certifier A on the 44 lines left after removing the pole e7 from the 45-line set
    tmp = HERE / "_mut_d7_k44.txt"
    try:
        rows = [z for z in Z[7] if z != (0, 0, 0, 0, 0, 0, 1)]
        tmp.write_text("7 44\n" + "\n".join(" ".join(map(str, z)) for z in rows) + "\n")
        cmd = [A, "--mode", "arbitrary", "--file", str(tmp), "--nbands", "16", "--max-depth", "60",
               "--max-nodes", "150000", "--v-div", "1", "--symmetry", "prod_d1", "--threads", check.THREADS,
               "--band-mode", "uniform", "--require-certify"]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=3600)

        def certified():
            assert r.returncode == 0 and "STATUS: CERTIFIED" in r.stdout
        must_fail("certifier A on the 45-line set without its pole e7", certified)
        st = [l for l in r.stdout.splitlines() if l.startswith(("Certified s_0", "STATUS"))]
        print("    " + " | ".join(st))
    finally:
        tmp.unlink(missing_ok=True)
    # (f) certifier A refuses a set that is not invariant under the declared symmetry
    tmp = HERE / "_mut_d8.txt"
    try:
        tmp.write_text("8 106\n" + "\n".join(" ".join(map(str, z)) for z in Z8) + "\n")
        cmd = [A, "--mode", "arbitrary", "--file", str(tmp), "--nbands", "16", "--max-depth", "60",
               "--max-nodes", "2000", "--v-div", "1", "--symmetry", "prod_bc", "--sym-split", "5",
               "--threads", check.THREADS, "--band-mode", "uniform", "--require-certify"]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)

        def accepted():
            assert r.returncode == 0
        must_fail("certifier A with a declared symmetry the set does not have", accepted)
    finally:
        tmp.unlink(missing_ok=True)


def optimized_python_refused():
    r = subprocess.run([sys.executable, "-O", str(HERE / "check.py")], capture_output=True, text=True)
    assert r.returncode != 0 and "Verification requires assertions" in r.stderr
    print("4. python -O check.py refused")


if __name__ == "__main__":
    Z = check.check_lines()
    B, A = exes()
    independent_recomputation(Z, B)
    facet_cap_monte_carlo(Z)
    boundary_cases(Z, B)
    pruning_soundness()
    mutations(Z, A)
    optimized_python_refused()
    assert MUTATIONS >= 14, MUTATIONS
    print(f"stress checks done: {MUTATIONS} mutations rejected")
