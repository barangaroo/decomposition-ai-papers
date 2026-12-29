"""Stress tests for the paper: try to break the results by independent recomputation, boundary
cases and mutations (every check is an assertion; a failure stops the script).

1. Independent recomputation of the slice identities (Lemma 2) and of the dual inequality
   (Proposition 2) on concrete independent sets of C_9^4 and C_9^5.  The averaged
   autocorrelation f is computed literally as an average over all signed coordinate
   permutations, and the line and planar slices are read off every box of every image of the
   set.  Nothing here imports the verifiers of run_all.sh.
2. Boundary cases: the equality code of Theorem 3, the k = 2 coset that defeats the
   rigidity step of Theorem 1 outside its hypothesis, Proposition 1 failing at d = 3, and the
   arithmetic behind Corollary 1 and the remarks after Theorem 2.
3. Mutations: corrupted certificates and data files must make the verifiers stop.
4. Every script refuses to run under python -O (checked by the build, and here for this file).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import gzip
import itertools
import json
import math
import random
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = 9
COUNTS = {"identity_sets": 0, "realised_slices": 0, "boundary": 0, "mutations": 0}


# ---------------------------------------------------------------- independent sets
def indicator(words, n):
    a = np.zeros((P,) * n, dtype=np.int64)
    for w in words:
        a[tuple(w)] = 1
    return a


def steps(n):
    return [v for v in itertools.product((-1, 0, 1), repeat=n) if any(v)]


def is_independent(a):
    n = a.ndim
    for g in steps(n):
        if (a * np.roll(a, g, axis=tuple(range(n)))).any():
            return False
    return True


def code_18():
    # 18 words of C_9^2: y = 2x + c, c in {0, 4}
    return [(x, (2 * x + c) % P) for x in range(P) for c in (0, 4)]


def code_81():
    # 81 words of C_9^3: x1 + 2x2 + 4x3 = 0
    return [(a, b, (-(a + 2 * b) * pow(4, -1, P)) % P) for a in range(P) for b in range(P)]


def greedy_random(n, seed):
    rng = random.Random(seed)
    cells = list(itertools.product(range(P), repeat=n))
    rng.shuffle(cells)
    a = np.zeros((P,) * n, dtype=np.int64)
    nb = steps(n)
    for c in cells:
        if all(a[tuple((c[i] + g[i]) % P for i in range(n))] == 0 for g in nb):
            a[c] = 1
    return a


# ---------------------------------------------------------------- profiles
def absmod(x):
    x %= P
    return min(x, P - x)


def profile(g):
    return tuple(sorted(absmod(x) for x in g))


def signed_perms(n):
    for perm in itertools.permutations(range(n)):
        for signs in itertools.product((1, -1), repeat=n):
            yield perm, signs


def apply(a, perm, signs):
    """Image of the indicator array a under x -> (s_i x_{perm(i)})_i."""
    b = np.transpose(a, perm)
    for i, s in enumerate(signs):
        if s < 0:
            b = np.roll(np.flip(b, axis=i), 1, axis=i)   # x -> -x on axis i
    return b


def autocorrelation(a):
    """A[h] = |S cap (S + h)|, computed by FFT and rounded after a closeness check."""
    F = np.fft.fftn(a)
    A = np.fft.ifftn(F * np.conj(F)).real
    R = np.rint(A)
    assert np.abs(A - R).max() < 1e-6
    return R.astype(np.int64)


def averaged(a):
    """F[g] = sum over signed permutations gamma of |gamma S cap (gamma S + g)| (= m |Gamma| f(g)).
    The autocorrelation of gamma S is the image under gamma of the autocorrelation of S."""
    n = a.ndim
    A = autocorrelation(a)
    assert all(A[tuple(x % P for x in g)] == 0 for g in steps(n))       # S is independent
    tot = np.zeros_like(a)
    count = 0
    for perm, signs in signed_perms(n):
        tot += apply(A, perm, signs)
        count += 1
    assert count == math.factorial(n) * 2 ** n
    return tot, count


def profile_values(F):
    vals = {}
    for g in itertools.product(range(P), repeat=F.ndim):
        key = profile(g)
        v = int(F[g])
        assert vals.setdefault(key, v) == v, ("f not constant on a profile class", key)
    return vals


def orbit_size(prof):
    n = len(prof)
    c = {}
    for v in prof:
        c[v] = c.get(v, 0) + 1
    return math.factorial(n) * 2 ** sum(v != 0 for v in prof) // math.prod(math.factorial(k) for k in c.values())


# ---------------------------------------------------------------- slices
PLANAR = [p for p in itertools.combinations_with_replacement(range(5), 2) if p[-1] >= 2]   # 12 profiles


DISP = {}
for _dx in range(P):
    for _dy in range(P):
        DISP[(_dx, _dy)] = profile((_dx, _dy))


def slices(a):
    """Line slices (free last coordinate) and planar slices (free last two coordinates) of a,
    over all boxes; returns integer arrays with rows (|M|, c_2, c_3, c_4) and (|T|, h_rho for
    rho in PLANAR), one row per nonempty slice."""
    n = a.ndim
    box = np.zeros_like(a)
    for sh in itertools.product((0, -1), repeat=n - 1):
        box += np.roll(a, sh, axis=tuple(range(n - 1)))
    assert box.max() <= 1, "line box projection not injective"
    M = box.reshape(-1, P)
    M = M[M.any(axis=1)]
    L = np.stack([M.sum(axis=1)] + [(M * np.roll(M, -d, axis=1)).sum(axis=1) for d in (2, 3, 4)], axis=1)
    k = n - 2
    box = np.zeros_like(a)
    for sh in itertools.product((0, -1), repeat=k):
        box += np.roll(a, sh, axis=tuple(range(k)))
    assert box.max() <= 1, "planar box projection not injective"
    T = box.reshape(-1, P, P)
    T = T[T.any(axis=(1, 2))]
    H = np.zeros((len(T), 12), dtype=np.int64)
    col = {r: i for i, r in enumerate(PLANAR)}
    for (dx, dy), r in DISP.items():
        if (dx, dy) == (0, 0):
            continue
        ordered = (T * np.roll(T, (-dx, -dy), axis=(1, 2))).sum(axis=(1, 2))
        if r[-1] <= 1:
            assert not ordered.any(), "two words of a planar box are confusable"
        else:
            H[:, col[r]] += ordered            # each unordered pair is counted twice over +-(dx,dy)
    assert (H % 2 == 0).all()
    H //= 2
    return L, np.concatenate([T.sum(axis=(1, 2))[:, None], H], axis=1)


def check_identities(a, cert, label):
    """Lemma 2 identities in exact integers and Proposition 2 for this set and certificate."""
    n = a.ndim
    k = n - 2
    m = int(a.sum())
    F, G = averaged(a)
    fv = profile_values(F)                     # m*G*f_P
    assert fv[(0,) * n] == m * G               # f(0) = 1
    for g in steps(n):
        assert fv[profile(g)] == 0             # f = 0 on U_n
    # mass identity: m = 1 + sum_P |O_P| f_P
    tot = sum(orbit_size(p) * v for p, v in fv.items() if p[-1] >= 2)
    assert m * G + tot == m * m * G
    # slices over all images gamma S and all boxes
    sl = {"s": 0, "c": [0, 0, 0], "sT": 0, "h": [0] * 12}
    realised = 0
    line_fail = plane_fail = 0
    e0, e2, e3, e4 = cert["line"]
    a0, *arho = cert["plane"]
    ev = np.array([e0, -e2, -e3, -e4], dtype=object)
    av = np.array([a0] + arho, dtype=object)
    av_mut = np.array([-1] + arho, dtype=object)       # mutation: planar constant a_0 = -1
    plane_fail_mut = 0
    for perm, signs in signed_perms(n):
        b = apply(a, perm, signs)
        assert b.sum() == m
        L, T = slices(b)
        sl["s"] += int(L[:, 0].sum())
        for i in range(3):
            sl["c"][i] += int(L[:, i + 1].sum())
        sl["sT"] += int(T[:, 0].sum())
        for i in range(12):
            sl["h"][i] += int(T[:, i + 1].sum())
        line_fail += int(((L.astype(object) @ ev) < 0).sum())
        plane_fail += int(((T.astype(object) @ av) < 0).sum())
        plane_fail_mut += int(((T.astype(object) @ av_mut) < 0).sum())
        realised += len(L) + len(T)
    # first identities: sum s(M) x_M = sum s(T) y_T = 1
    assert sl["s"] == m * 2 ** (n - 1) * G and sl["sT"] == m * 2 ** k * G
    # line identities
    for i, d in enumerate((2, 3, 4)):
        rhs = sum(math.comb(n - 1, j) * fv[tuple(sorted((0,) * (n - 1 - j) + (1,) * j + (d,)))] for j in range(n))
        assert sl["c"][i] == 2 ** (n - 1) * rhs, ("line identity", d)
    # planar identities (factor 1/2 for unordered pairs)
    for i, r in enumerate(PLANAR):
        rhs = sum(math.comb(k, j) * fv[tuple(sorted((0,) * (k - j) + (1,) * j + r))] for j in range(k + 1))
        assert 2 * sl["h"][i] == 2 ** k * orbit_size(r) * rhs, ("planar identity", r)
    # the certificate's line and planar inequalities hold on every realised slice (exact)
    assert line_fail == 0 and plane_fail == 0
    # mutations of this test: a_0 = -1 must fail on some realised slice, and the identities
    # with the binomial weights replaced by 1 must fail for some delta or rho
    assert plane_fail_mut > 0
    wrong = 0
    for i, d in enumerate((2, 3, 4)):
        rhs = sum(fv[tuple(sorted((0,) * (n - 1 - j) + (1,) * j + (d,)))] for j in range(n))
        wrong += sl["c"][i] != 2 ** (n - 1) * rhs
    for i, r in enumerate(PLANAR):
        rhs = sum(fv[tuple(sorted((0,) * (k - j) + (1,) * j + r))] for j in range(k + 1))
        wrong += 2 * sl["h"][i] != 2 ** k * orbit_size(r) * rhs
    assert wrong > 0
    COUNTS["mutations"] += 2
    # Proposition 2 chain, floating point (sanity check, not a proof):
    # m - 1 <= sum_q lam_q (1 - fhat(q)) + sum_M x_M sum e c - sum_T y_T sum a h <= sum lam + e0 + a0
    D = cert["denominator"]
    fP = {p: v / (m * G) for p, v in fv.items() if p[-1] >= 2}
    reps = {}
    for g in itertools.product(range(P), repeat=n):
        reps.setdefault(profile(g), []).append(g)
    lhs = m - 1
    mid = 0.0
    lam_sum = 0
    for *q, w in cert["fourier"]:
        fhat = 1.0
        for p, v in fP.items():
            Fq = sum(math.cos(2 * math.pi * sum(x * y for x, y in zip(q, g)) / P) for g in reps[p])
            fhat += Fq * v
        assert fhat > -1e-9, ("Fourier transform negative", q, fhat)
        mid += w / D * (1 - fhat)
        lam_sum += w
    xs = m * 2 ** (n - 1) * G
    ys = m * 2 ** k * G
    mid += (e2 * sl["c"][0] + e3 * sl["c"][1] + e4 * sl["c"][2]) / D / xs
    mid -= sum(x * y for x, y in zip(arho, sl["h"])) / D / ys
    top = (lam_sum + e0 + a0) / D
    assert lhs <= mid + 1e-6 and mid <= top + 1e-6, (lhs, mid, top)
    COUNTS["identity_sets"] += 1
    COUNTS["realised_slices"] += realised
    print(f"{label}: m={m}, |Gamma|={G}; Lemma 2 identities exact; certificate inequalities hold on "
          f"{realised} realised slices; Proposition 2 chain {lhs} <= {mid:.4f} <= {top:.4f}")


def load(n):
    return json.loads((HERE / "planar" / f"c9_power{n}_dual.json").read_text())


def part1():
    c4, c5 = load(4), load(5)
    sets4 = [("C_9^4 product 18 x 18", indicator([u + v for u in code_18() for v in code_18()], 4)),
             ("C_9^4 product 81 x 4", indicator([u + (z,) for u in code_81() for z in (0, 2, 4, 6)], 4)),
             ("C_9^4 random greedy (seed 1)", greedy_random(4, 1)),
             ("C_9^4 random greedy (seed 2)", greedy_random(4, 2))]
    for label, a in sets4:
        assert is_independent(a)
        check_identities(a, c4, label)
    a5 = indicator([u + v for u in code_81() for v in code_18()], 5)
    assert is_independent(a5) and a5.sum() == 1458
    check_identities(a5, c5, "C_9^5 product 81 x 18")


# ---------------------------------------------------------------- boundary cases
def part2():
    # Theorem 3 equality code: A = x1+2x2+4x3 = 0, B = x4+2x5 in {0,4}
    words = [x for x in itertools.product(range(P), repeat=5)
             if (x[0] + 2 * x[1] + 4 * x[2]) % P == 0 and (x[3] + 2 * x[4]) % P in (0, 4)]
    a = indicator(words, 5)
    assert len(words) == 1458 and is_independent(a)
    stab = 0
    for g in itertools.product(range(P), repeat=5):
        if (g[0] + 2 * g[1] + 4 * g[2]) % P:
            continue                                    # moves every word off A = 0
        if np.array_equal(np.roll(a, g, axis=(0, 1, 2, 3, 4)), a):
            stab += 1
    assert stab == 729
    COUNTS["boundary"] += 1
    print("Theorem 3 equality code: 1458 words, independent, 729 translation symmetries")

    # outside the hypothesis of Theorem 1 (k = 2): p = 17, d = 3, the coset x1+2x2+4x3+8x4 = 0
    p = 17
    coset = [x for x in itertools.product(range(p), repeat=4) if (x[0] + 2 * x[1] + 4 * x[2] + 8 * x[3]) % p == 0]
    assert len(coset) == p ** 3
    assert all((g[0] + 2 * g[1] + 4 * g[2] + 8 * g[3]) % p for g in steps(4))      # independent
    alpha3 = 2 * p ** 2                                    # alpha(C_17^3), k = 2, d = 3
    for u in range(4):
        sizes = [sum(1 for x in coset if x[u] in (i, (i + 1) % p)) for i in range(p)]
        assert max(sizes) == alpha3                        # a maximum window on every coordinate
    COUNTS["boundary"] += 1
    print("p=17, d=3 (k=2): coset with 4913 words has a window of size 578 on all 4 coordinates")

    # Theorem 1 values and Proposition 1 at its boundary d = 3, by 60-digit decimal arithmetic
    from decimal import Decimal, getcontext
    getcontext().prec = 60

    def pi_dec():
        # Machin's formula
        def arctan_inv(x):
            x = Decimal(x)
            s, t, k = Decimal(0), 1 / x, 0
            while abs(t) > Decimal(10) ** -58:
                s += t / (2 * k + 1) * (-1) ** k
                t /= x * x
                k += 1
            return s
        return 16 * arctan_inv(5) - 4 * arctan_inv(239)

    def cos_dec(x):
        s, t, k = Decimal(0), Decimal(1), 0
        while abs(t) > Decimal(10) ** -58:
            s += t
            k += 2
            t *= -x * x / (k * (k - 1))
        return s

    pi = pi_dec()
    for d in range(3, 9):
        q = 2 ** d + 1
        c = cos_dec(pi / q)
        th = q * c / (1 + c)
        lhs = th ** (d + 1)
        half = Decimal(q ** d) / 2
        assert (q ** d - q) // 2 == (q ** d - 3) // 2 - (2 ** (d - 1) - 1)
        if d == 3:
            assert lhs < half and (q ** d - q) // 2 == 360 and int(lhs) == 361
        else:
            assert lhs > half + 1, d                       # Proposition 1 (d >= 4)
    COUNTS["boundary"] += 1
    print("Proposition 1 holds for 4 <= d <= 8 and fails at d = 3 (theta^4 = 361.39 < 364.5)")

    # Corollary 1 and the remarks after Theorem 2
    assert 6784 < 28 * 243 and 27 * 243 == 6561
    assert 1516 ** 3 < 81 ** 5 < 1517 ** 3 and 6561 ** 1 == 81 ** 2
    assert 3 * 352 == 1056 < 1458 and 3 * 360 == 1080
    # Table 1: the slicing bound applied repeatedly from alpha(C_9^3) = 81
    v, rows = 81, []
    for n in (4, 5, 6):
        v = (9 * v) // 2
        rows.append(v)
    assert rows == [364, 1638, 7371]
    bounds = {4: Fraction(882358762021, 2500000000), 5: Fraction(15479790808149, 10 ** 10),
              6: Fraction(1356930740227, 2 * 10 ** 8)}
    for n, b in bounds.items():
        c = load(n)
        D = c["denominator"]
        assert Fraction(D + sum(w for *_, w in c["fourier"]) + c["line"][0] + c["plane"][0], D) == b
        assert math.floor(b) == {4: 352, 5: 1547, 6: 6784}[n]
        assert {4: 324, 5: 1458, 6: 6561}[n] < b < {4: 361, 5: 1575, 6: 6870}[n]
    COUNTS["boundary"] += 1
    print("Corollary 1 arithmetic; certificate values 352.94, 1547.98, 6784.65 lie strictly between the best codes and the Lovasz floors")


# ---------------------------------------------------------------- mutations
def must_fail(cmd, cwd, label):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    assert r.returncode != 0, ("mutant accepted", label)
    assert "AssertionError" in r.stderr or "Error" in r.stderr, (label, r.stderr[-300:])
    COUNTS["mutations"] += 1
    print("rejected:", label)


def part3():
    py = sys.executable
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        # planar certificates: global checks of verifier 1 and verifier 2
        shutil.copytree(HERE / "planar", tmp / "planar")
        for n in (4, 5, 6):
            base = load(n)
            mutants = {
                "largest Fourier weight dropped": dict(base, fourier=sorted(base["fourier"], key=lambda r: r[-1])[:-1]),
                "planar multipliers set to zero": dict(base, plane=[base["plane"][0]] + [0] * 12),
                "line multipliers negated": dict(base, line=[base["line"][0]] + [-x for x in base["line"][1:]]),
                "denominator doubled": dict(base, denominator=2 * base["denominator"]),
            }
            for name, mut in mutants.items():
                f = tmp / "planar" / "mutant.json"
                f.write_text(json.dumps(mut))
                for script in ("check_planar_certificate.py", "replay_planar_global.py"):
                    must_fail([py, script, str(f)], tmp / "planar", f"n={n} {name} ({script})")
        # translation-symmetry data
        shutil.copytree(HERE / "symmetry", tmp / "symmetry")
        sym = tmp / "symmetry"
        orig = (sym / "free-duals.json.gz").read_bytes()
        rows = json.loads(gzip.decompress(orig))
        rows[0]["fourier"][0][1] //= 2
        (sym / "free-duals.json.gz").write_bytes(gzip.compress(json.dumps(rows).encode()))
        must_fail([py, "free_duals_replay.py"], sym, "free-type dual: one Fourier multiplier halved (primary)")
        must_fail([py, "independent_duals.py"], sym, "free-type dual: one Fourier multiplier halved (independent)")
        (sym / "free-duals.json.gz").write_bytes(orig)
        orig = (sym / "hist-duals.json").read_text()
        rows = json.loads(orig)
        rows[0]["boxes"][0][1] *= 3
        (sym / "hist-duals.json").write_text(json.dumps(rows))
        must_fail([py, "replay_histograms.py"], sym, "histogram dual: one box multiplier tripled")
        (sym / "hist-duals.json").write_text(orig)
        f = sym / "anchored" / "2111-12112-01.json"
        orig = f.read_text()
        cert = json.loads(orig)
        cert["fourier"] = cert["fourier"][1:]
        f.write_text(json.dumps(cert))
        must_fail([py, "replay_mixed.py"], sym, "mixed-type dual 2111-12112-01: first Fourier term dropped")
        f.write_text(orig)
        f = sym / "elementary_full.json"
        orig = f.read_text()
        cert = json.loads(orig)
        cert["fourier"] = [[c, w // 4] for c, w in cert["fourier"]]
        f.write_text(json.dumps(cert))
        must_fail([py, "replay_elementary.py"], sym, "elementary dual: Fourier multipliers divided by 4")
        f.write_text(orig)


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("stress: all assertions held: {} codes, {} slices, {} boundary checks, {} mutants rejected".format(
        COUNTS["identity_sets"], COUNTS["realised_slices"], COUNTS["boundary"], COUNTS["mutations"]))
