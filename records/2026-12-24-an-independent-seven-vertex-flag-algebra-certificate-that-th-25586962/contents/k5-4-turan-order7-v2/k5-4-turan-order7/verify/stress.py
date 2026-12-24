#!/usr/bin/env python3
"""Stress tests for the order-7 certificate of pi(K_5^(4)) <= 880588589950229/1260000000000000.

This file tries to break the result by routes that differ from the two C++ verifiers. Python 3
standard library only, exact integer and Fraction arithmetic, every check asserts.

  A. Block structure recomputed from the definitions by brute force: the five isomorphism classes of
     K_5^(4)-free 4-graphs on 5 vertices and their automorphism orders, and the flag counts
     2, 23, 1024, 960, 904, 854, 809 of the seven blocks. Compared with the certificate's vector lengths.
  B. Six vertices by Burnside's lemma over S_6 (the C++ programs use canonical forms instead):
     27,449 labelled K_5^(4)-free 4-graphs on [6] and 122 isomorphism classes.
  C. The certificate file: integers only, header, 162 vectors; an a-priori bound on |Phi^Z| from the vectors,
     and from it a bound on both sides of the comparison bound_den * Phi^Z <= 2520 S^2 bound_num that the
     verifiers test (the C++ programs also guard their own intermediate values; that is not rechecked here).
  D. Exact arithmetic of the stated values (maximum, bound 2184/3125, t(5,4) >= 941/3125).
  E. Position among other bounds (Table 1 and Table 2 of the paper), with exact fractions: the value is
     above the limits of plain seven-vertex certificates stated by Merola Correa (Theorem 1.5(b)) and by
     Correia (Theorem 2), above Merola Correa's certified bound, and below the other upper bounds.
     The decimals printed in the paper are recomputed from the fractions.
  F. The averaging step of Section 3 on small host graphs (n = 8, 9): the double-counting identity for
     the edge density, and, for one block of each kind with a random positive semidefinite Q, the
     identity behind Lemma 1 (ordering average = average over disjoint flag pairs), nonnegativity of the
     independent-pair average, and the overlap bound 2 p max|Q|.
  G. Mutations: each corrupts one input of a check above, and the check must fail.
  H. Both C++ programs, compiled again here and run with the brute-force count skipped: each must report
     max_phi_int = 1761177179900458 on the certificate, and the two values must agree; with the bound set to
     the exact maximum both must pass, and with the bound (max_phi_int - 1)/(2520 * 10^12) both must fail,
     which pins each program's maximum to exactly 1761177179900458. Needs clang++ (or $CXX).

It does not re-run the exhaustive scan of the 3,908,438 classes; the two C++ programs do that.
"""
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import comb, factorial, gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
CERT = HERE.parent / "data" / "K54_turan_order7_certificate.json"

# Values printed by both C++ verifiers (logs/author_verifier.log, logs/cleanroom_verifier.log).
MAX_PHI_INT = 1761177179900458
SCALE = 2520 * 10**12


# ---------------------------------------------------------------- A. block structure
def subsets_mask(n, k):
    return [sum(1 << v for v in c) for c in itertools.combinations(range(n), k)]


def permute_mask(vm, p):
    r = 0
    for v in range(len(p)):
        if (vm >> v) & 1:
            r |= 1 << p[v]
    return r


def five_vertex_classes():
    """Isomorphism classes of K_5^(4)-free 4-graphs on 5 vertices and their automorphism orders."""
    E5 = subsets_mask(5, 4)
    pos = {e: i for i, e in enumerate(E5)}
    perms = list(itertools.permutations(range(5)))
    act = [[pos[permute_mask(e, p)] for e in E5] for p in perms]
    def img(m, a):
        return sum(1 << a[i] for i in range(5) if (m >> i) & 1)
    seen, classes = set(), []
    for m in range(31):  # 31 = all five 4-sets, which is K_5^(4) itself
        if m in seen:
            continue
        orbit = {img(m, a) for a in act}
        seen |= orbit
        aut = sum(1 for a in act if img(m, a) == m)
        classes.append((bin(m).count("1"), len(orbit), aut))
    return sorted(classes)


def flag_dims():
    """Flag counts of the blocks (1,4), (3,5), (5,6)_t, t = 0..4, from the definitions."""
    # (1,4): one root, three more vertices; the 4-set is an edge or not.
    d14 = 2
    # (3,5): roots 0,1,2 (no 4-set inside), free vertices 3,4. Every 4-subset of the 5 vertices meets {3,4};
    # K_5^(4)-free means not all five 4-sets; flags are taken up to swapping the two free vertices.
    E5 = subsets_mask(5, 4)
    pos = {e: i for i, e in enumerate(E5)}
    sw = [pos[permute_mask(e, (0, 1, 2, 4, 3))] for e in E5]
    assert all(e & 0b11000 for e in E5)
    reps = {min(m, sum(1 << sw[i] for i in range(5) if (m >> i) & 1)) for m in range(31)}
    d35 = len(reps)
    # (5,6)_t: type = a labelled 5-vertex 4-graph with t edges; flag = link L of the sixth vertex, a set of
    # 3-subsets of [5]. The 6-vertex graph contains K_5^(4) iff some edge S of the type has all four
    # 3-subsets of S in L (the 5-set S + new vertex); the 5-set [5] itself spans t <= 4 edges.
    T5 = subsets_mask(5, 3)
    d56 = []
    for t in range(5):
        sigma = E5[:t]  # any labelled type with t edges gives the same count
        bad = [sum(1 << j for j, tr in enumerate(T5) if tr & S == tr) for S in sigma]
        d56.append(sum(1 for L in range(1 << 10) if all(L & b != b for b in bad)))
    return [d14, d35] + d56


def check_block_structure(expected_dims=(2, 23, 1024, 960, 904, 854, 809),
                          expected_aut=(1, 6, 120, 24, 12, 12, 24)):
    cls = five_vertex_classes()
    assert [c[0] for c in cls] == [0, 1, 2, 3, 4], cls
    aut5 = [c[2] for c in cls]
    assert aut5 == [factorial(t) * factorial(5 - t) for t in range(5)], aut5
    assert sum(c[1] for c in cls) == 31
    dims = flag_dims()
    assert dims == list(expected_dims), dims
    assert [1, factorial(3)] + aut5 == list(expected_aut), aut5
    return dims, aut5


# ---------------------------------------------------------------- B. six vertices by Burnside
def k5free(mask, k5s):
    return all(mask & q != q for q in k5s)


def check_six_vertices(expected_labelled=27449, expected_classes=122):
    E6 = subsets_mask(6, 4)
    pos = {e: i for i, e in enumerate(E6)}
    k5s = [sum(1 << pos[e] for e in E6 if e & f == e) for f in subsets_mask(6, 5)]
    labelled = sum(1 for m in range(1 << 15) if k5free(m, k5s))
    total = 0
    for p in itertools.permutations(range(6)):
        a = [pos[permute_mask(e, p)] for e in E6]
        cycles, seen = [], set()
        for i in range(15):
            if i in seen:
                continue
            c, j = 0, i
            while j not in seen:
                seen.add(j)
                c |= 1 << j
                j = a[j]
            cycles.append(c)
        for bits in range(1 << len(cycles)):  # graphs fixed by p = unions of edge cycles
            m = 0
            for k, c in enumerate(cycles):
                if (bits >> k) & 1:
                    m |= c
            total += k5free(m, k5s)
    assert total % 720 == 0
    classes = total // 720
    assert labelled == expected_labelled, labelled
    assert classes == expected_classes, classes
    return labelled, classes


# ---------------------------------------------------------------- C. certificate file
def reject_float(x):
    raise AssertionError("non-integer number in certificate: " + x)


def load_cert(text):
    return json.loads(text, parse_float=reject_float, parse_constant=reject_float)


def check_certificate(text, dims):
    c = load_cert(text)
    assert c["order"] == 7 and c["comb_denom"] == 2520 and c["factor_scale"] == 10**6
    assert (c["bound_num"], c["bound_den"]) == (698880, 10**6), (c["bound_num"], c["bound_den"])
    assert [b["weight"] for b in c["block_specs"]] == [36, 4, 1, 1, 1, 1, 1]
    facs = c["psd_factors"]
    assert len(facs) == 162
    per_block = [0] * 7
    for f in facs:
        b, u = f["block"], f["vec"]
        assert isinstance(b, int) and 0 <= b < 7 and len(u) == dims[b]
        assert all(isinstance(x, int) and not isinstance(x, bool) for x in u)
        per_block[b] += max(abs(x) for x in u) ** 2
    # |entry of the symmetrised integer matrix of block b| <= |Aut| * sum_r max_i |u_{r,i}|^2.
    aut = [1, 6, 120, 24, 12, 12, 24]
    qmax = [aut[b] * per_block[b] for b in range(7)]
    # Phi^Z = 72 S^2 |E| + 36 * (70 splits x 7 roots) + 4 * (105 splits x 3 pairings) + (21 splits) terms.
    bound = 72 * 10**12 * 35 + 36 * 7 * 35 * qmax[0] + 4 * 35 * 3 * qmax[1] + 21 * max(qmax[2:])
    lhs = c["bound_den"] * bound                       # |bound_den * Phi^Z| for every graph, a priori
    rhs = 2520 * c["factor_scale"] ** 2 * c["bound_num"]
    assert max(lhs, rhs) < 2**100, (lhs, rhs)
    maxu = max(max(abs(x) for x in f["vec"]) for f in facs)
    return c, maxu, bound, lhs, rhs


# ---------------------------------------------------------------- D. stated values
def check_values(c, max_phi_int=MAX_PHI_INT):
    v = Fraction(max_phi_int, SCALE)
    assert v == Fraction(880588589950229, 1260000000000000)
    assert gcd(880588589950229, 1260000000000000) == 1
    assert v <= Fraction(c["bound_num"], c["bound_den"]) == Fraction(2184, 3125)
    assert 1 - Fraction(2184, 3125) == Fraction(941, 3125)
    assert Fraction(2184, 3125) - Fraction(11, 16) == Fraction(569, 50000)
    return v


# ---------------------------------------------------------------- E. position among other bounds
def dec(x, places, up):
    """x rounded to `places` decimals, up (for upper bounds) or down, as a string."""
    s = 10**places
    q = -((-x.numerator * s) // x.denominator) if up else (x.numerator * s) // x.denominator
    return f"{q // s}.{q % s:0{places}d}"


def check_position(ours, merola_t=Fraction(35604499940047, 115448720916480),
                   printed_merola="0.691600"):
    merola = 1 - merola_t                                   # Merola Correa, v1.1.0 Thm 3.5(a), v1.0.1 Thm 2(a)
    assert merola == Fraction(79844220976433, 115448720916480)
    limit_plain = 1 - Fraction(1336237682928914994292138923, 7 * 2**89)  # Merola Correa, v1.1.0 Thm 1.5(b)
    limit_stat = Fraction(69159, 100000)                    # Correia, Theorem 2 (Table 2, last row)
    limit_no56 = Fraction(7183554, 10**7)                   # Merola Correa, v1.1.0 Sec. 5.2: no plain 7-vertex
    eriksson = Fraction(8837831, 12500000)                  # Eriksson, Theorem 1.1
    sidorenko = 1 - Fraction(807, comb(18, 4))              # Sidorenko 2021, Section 2
    markstrom = 1 - Fraction(627, comb(17, 4))              # from T(17,5,4) >= 627
    giraud = Fraction(11, 16)
    assert sidorenko == Fraction(751, 1020) and markstrom == Fraction(1753, 2380)
    chain = [giraud, limit_stat, limit_plain, merola, ours, eriksson, limit_no56, sidorenko, markstrom]
    assert all(a < b for a, b in zip(chain, chain[1:])), [float(x) for x in chain]
    # ours is a plain seven-vertex certificate, so it cannot lie below either limit: a consistency check.
    assert ours >= limit_plain and ours >= limit_stat
    printed = {
        "merola": (merola, 6, True, printed_merola),
        "limit_plain": (limit_plain, 7, False, "0.6915987"),
        "ours": (ours, 5, True, "0.69888"),
        "ours10": (ours, 10, True, "0.6988798333"),
        "eriksson": (eriksson, 8, True, "0.70702648"),
        "sidorenko": (sidorenko, 6, True, "0.736275"),
        "markstrom": (markstrom, 6, True, "0.736555"),
        "gap_ours_merola": (ours - merola, 6, False, "0.007280"),
    }
    for k, (x, places, up, s) in printed.items():
        assert dec(x, places, up) == s, (k, dec(x, places, up), s)
    return merola, limit_plain, ours - merola


# ---------------------------------------------------------------- F. averaging step on small hosts
def random_graph(n, rng, density=Fraction(1, 2)):
    return {e for e in subsets_mask(n, 4) if rng.random() < density}


def check_density_identity(n, rng, k=35):
    H = random_graph(n, rng)
    avg = Fraction(0)
    subs = list(itertools.combinations(range(n), 7))
    for S in subs:
        vm = sum(1 << v for v in S)
        avg += Fraction(sum(1 for e in H if e & vm == e), k)
    avg /= len(subs)
    assert avg == Fraction(len(H), comb(n, 4)), (avg, len(H))


def flag_key(H, kind, theta, U):
    """Flag of (theta, U) in the 4-graph H (set of vertex bitmasks); None if theta does not induce the type."""
    if kind == "14":
        return int((1 << theta[0]) | sum(1 << u for u in U) in H)
    if kind == "35":
        x, y = U
        vs = list(theta) + [x, y]
        def mask(order):
            return sum(1 << i for i, c in enumerate(itertools.combinations(order, 4))
                       if sum(1 << v for v in c) in H)
        return min(mask(vs), mask(list(theta) + [y, x]))
    t, (z,) = int(kind[3]), U   # "56_t": labelled type with edges = first t 4-subsets of theta
    ty = [sum(1 << v for v in c) for c in itertools.combinations(theta, 4)]
    if [e in H for e in ty] != [i < t for i in range(5)]:
        return None
    return sum(1 << j for j, c in enumerate(itertools.combinations(theta, 3))
               if (1 << z) | sum(1 << v for v in c) in H)


def check_lemma1(n, kind, rng, p_override=None, allow_overlap=False):
    k, m = {"14": (1, 4), "35": (3, 5)}.get(kind, (5, 6))
    H = random_graph(n, rng)
    nkeys = {"14": 2, "35": 32}.get(kind, 1024)
    rows = [[rng.randint(-3, 3) for _ in range(nkeys)] for _ in range(3)]
    Q = [[sum(r[i] * r[j] for r in rows) for j in range(nkeys)] for i in range(nkeys)]  # PSD by construction
    qmax = max(abs(x) for row in Q for x in row)
    # (1) Ordering definition of M_b: average over injective 7-sequences of [type] Q(F_A, F_B).
    num, cnt = 0, 0
    for seq in itertools.permutations(range(n), 7):
        cnt += 1
        th, A, B = seq[:k], seq[k:m], seq[m:]
        fa = flag_key(H, kind, th, A)
        if fa is not None:
            num += Q[fa][flag_key(H, kind, th, B)]
    lhs = Fraction(num, cnt)
    # (2) The same over injective theta and ordered pairs of disjoint (m-k)-sets; (3) independent pairs.
    dis_num = dis_cnt = ind_num = ind_cnt = 0
    for th in itertools.permutations(range(n), k):
        rest = [v for v in range(n) if v not in th]
        sets = list(itertools.combinations(rest, m - k))
        keys = [flag_key(H, kind, th, A) for A in sets]
        for i, A in enumerate(sets):
            for j, B in enumerate(sets):
                overlap = bool(set(A) & set(B))
                val = 0 if keys[i] is None else Q[keys[i]][keys[j]]
                ind_num += val
                ind_cnt += 1
                if overlap and not allow_overlap:
                    continue
                dis_num += val
                dis_cnt += 1
    disjoint, indep = Fraction(dis_num, dis_cnt), Fraction(ind_num, ind_cnt)
    assert lhs == disjoint, (kind, lhs, disjoint)
    assert indep >= 0, (kind, indep)
    r = n - k
    p = 1 - Fraction(comb(r - (m - k), m - k), comb(r, m - k)) if p_override is None else p_override
    assert abs(lhs - indep) <= 2 * p * qmax, (kind, lhs - indep, 2 * p * qmax)
    return lhs, indep, p


# ---------------------------------------------------------------- H. the two C++ programs agree
def run_programs(threads):
    cxx = os.environ.get("CXX", "clang++")
    cert = json.loads(CERT.read_text())
    variants = {"certificate": (cert["bound_num"], cert["bound_den"]),
                "exact": (880588589950229, 1260000000000000),
                "exact_minus_1": (MAX_PHI_INT - 1, SCALE)}
    res = {}
    with tempfile.TemporaryDirectory(prefix="k54_stress_") as td:
        td = Path(td)
        bins = {}
        for name, src in (("author", "verify_k54_exact.cpp"), ("cleanroom", "cleanroom_verify_k54.cpp")):
            b = td / name
            r = subprocess.run([cxx, "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread",
                                str(HERE / src), "-o", str(b)], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            bins[name] = b
        for v, (p, q) in variants.items():
            c = dict(cert)
            c["bound_num"], c["bound_den"] = p, q
            path = td / f"{v}.json"
            path.write_text(json.dumps(c, separators=(",", ":")))
            for name, b in bins.items():
                args = [str(b), str(path), "--threads", str(threads)]
                if name == "cleanroom":
                    args.append("--skip-bruteforce")
                r = subprocess.run(args, capture_output=True, text=True)
                kv = dict(l.split("=", 1) for l in r.stdout.splitlines() if "=" in l and " " not in l)
                res[(name, v)] = (r.returncode, kv.get("max_phi_int"), kv.get("n_violators"))
    return res


def check_programs(res, expected=MAX_PHI_INT):
    for name in ("author", "cleanroom"):
        rc, mx, nv = res[(name, "certificate")]
        assert rc == 0 and nv == "0" and mx == str(expected), (name, rc, mx, nv)
        rc, mx, nv = res[(name, "exact")]
        assert rc == 0 and nv == "0" and mx == str(expected), (name, "exact", rc, mx, nv)
        rc, mx, nv = res[(name, "exact_minus_1")]
        assert rc != 0 and nv is not None and int(nv) >= 1 and mx == str(expected), (name, "minus 1", rc, mx, nv)
    assert res[("author", "certificate")][1] == res[("cleanroom", "certificate")][1]
    return int(res[("author", "certificate")][1])


# ---------------------------------------------------------------- main
def main():
    out = []
    dims, aut5 = check_block_structure()
    out.append(f"A. five-vertex classes by edge count 0..4 with |Aut| = {aut5}; flag counts {dims}")
    labelled6, classes6 = check_six_vertices()
    out.append(f"B. six vertices (Burnside over S_6): {labelled6} labelled K_5^(4)-free 4-graphs, {classes6} classes")
    text = CERT.read_text()
    c, maxu, ibound, lhs, rhs = check_certificate(text, dims)
    out.append(f"C. certificate: 162 integer vectors, block lengths match A, max |u| = {maxu}; a priori every "
               f"|Phi^Z| < 2^{ibound.bit_length()}; comparison bound_den*Phi^Z <= 2520 S^2 bound_num: left side "
               f"< 2^{lhs.bit_length()}, right side = {rhs} < 2^{rhs.bit_length()} (2^127 is the __int128 limit)")
    ours = check_values(c)
    out.append(f"D. maximum = {ours} (about 0.6988798333) <= 2184/3125; t(5,4) >= 941/3125")
    merola, limit_plain, gap = check_position(ours)
    out.append(f"E. 11/16 < 69159/100000 < 1 - b* (0.6915987...) < {merola} (0.691600) < this bound "
               f"< 0.70702648 < 0.7183554 < 751/1020 < 1753/2380; gap to the certified 0.691600: {dec(gap, 6, False)}")
    rng = random.Random(20261224)
    for n in (8, 9):
        check_density_identity(n, rng)
    out.append("F. edge-density averaging identity exact on random 4-graphs with n = 8, 9")
    for kind in ("14", "35", "56_2"):
        lhs, indep, p = check_lemma1(8, kind, rng)
        out.append(f"F. Lemma 1, block ({kind[0]},{kind[1]}){'' if kind[:2] != '56' else ' t=' + kind[3]}, n = 8: "
                   f"ordering average = disjoint-pair average = {float(lhs):.6g}; independent pairs {float(indep):.6g} >= 0; "
                   f"|difference| <= 2 p max|Q| with p = {p}")
    threads = int(os.environ.get("THREADS", "12"))
    prog = run_programs(threads)
    mx = check_programs(prog)
    h_line = (f"H. both C++ programs (rebuilt here, brute-force count skipped, {threads} threads): max_phi_int = {mx} "
              f"in both; bound = exact maximum passes in both; bound = ({mx} - 1)/(2520*10^12) fails in both "
              f"(n_violators = {prog[('author', 'exact_minus_1')][2]} and {prog[('cleanroom', 'exact_minus_1')][2]})")
    # G. mutations
    bad_cert = text.replace('"bound_num":698880', '"bound_num":698879', 1)
    assert bad_cert != text
    float_cert = text.replace('"factor_scale":1000000', '"factor_scale":1000000.0', 1)
    assert float_cert != text
    mutations = [
        ("flag count of (5,6)_2 changed to 905", lambda: check_block_structure((2, 23, 1024, 960, 905, 854, 809))),
        ("automorphism order of the (3,5) type changed to 3", lambda: check_block_structure(expected_aut=(1, 3, 120, 24, 12, 12, 24))),
        ("six-vertex class count changed to 121", lambda: check_six_vertices(expected_classes=121)),
        ("certificate bound lowered to 698879/10^6", lambda: check_values(load_cert(bad_cert))),
        ("float literal in the certificate", lambda: check_certificate(float_cert, dims)),
        ("verifier maximum changed by 2,000,000", lambda: check_values(c, MAX_PHI_INT + 2 * 10**6)),
        ("Merola Correa's bound printed rounded down", lambda: check_position(ours, printed_merola="0.691599")),
        ("this bound placed below Merola Correa's", lambda: check_position(Fraction(6915, 10000))),
        ("edge density divided by 34 instead of 35", lambda: check_density_identity(8, random.Random(1), k=34)),
        ("overlap probability p set to 0", lambda: check_lemma1(8, "14", random.Random(7), p_override=Fraction(0))),
        ("overlapping flag pairs kept in the disjoint average", lambda: check_lemma1(8, "14", random.Random(7), allow_overlap=True)),
        ("expected maximum of the two programs changed by 1", lambda: check_programs(prog, MAX_PHI_INT + 1)),
    ]
    rejected = 0
    for name, f in mutations:
        try:
            f()
        except AssertionError:
            rejected += 1
            out.append(f"G. mutation rejected: {name}")
            continue
        raise AssertionError(f"mutation not rejected: {name}")
    assert rejected == len(mutations)
    out.append(h_line)
    print("\n".join(out))
    print(f"stress checks done: {rejected} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
