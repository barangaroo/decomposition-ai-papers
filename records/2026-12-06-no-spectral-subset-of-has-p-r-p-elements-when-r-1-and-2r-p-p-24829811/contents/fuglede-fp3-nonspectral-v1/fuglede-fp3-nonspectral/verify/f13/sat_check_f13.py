"""Second, separately written check of the cap statements (Lemma 9) behind Theorem 6
(spectral sets of size 26 in F_13^3), the existence part of Lemma 10(2), and the
identities of Theorem 8 for small primes.  The exclusions of Lemma 10 and Theorem 9
are checked separately by column_search_f13.c / column_check_f13.py.

Written from the statements in the paper only; it shares no code with
verify_all.py / verify_radon_f13.c in this folder and uses a different method:
each statement is reformulated as a Boolean satisfiability problem on the plane
F_13^2 and decided with a SAT solver (PySAT, CaDiCaL 1.5.3 backend), after a
PGL(2,13) orbit reduction computed here from scratch.

Formulation: a cap is a set of points of F_13^2 with at most 2 on each of the 182
lines; we search for a k-cap whose chord directions all lie in a given set S (or use
every direction of S, or satisfy the equal-chord condition of Lemma 9(5)).  For
Lemma 10(2) we search for f : F_13^2 -> {0,1,2} with line sums 2 in the directions
of O_8rad and at most 12 in the others.

Requirements: Python 3.9+, python-sat (pip install python-sat).  Exact integer data
only; the only external trust is in the SAT solver (no proof certificates are
produced).  Every reported line is backed by an assert; the script exits non-zero on
any failure.
"""
import itertools
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

P = 13
INF = P  # index of the point at infinity of PG(1,13)
PTS = [(x, y) for x in range(P) for y in range(P)]
INV = [0] + [pow(a, P - 2, P) for a in range(1, P)]


def slope(dx, dy):
    """Direction of the nonzero vector (dx, dy) as an element of PG(1,13)."""
    dx %= P
    dy %= P
    assert (dx, dy) != (0, 0)
    return INF if dx == 0 else (dy * INV[dx]) % P


def dir_vector(s):
    return (0, 1) if s == INF else (1, s)


# ---------------------------------------------------------------- PGL(2,13) orbits
def mobius_group():
    maps = set()
    for a, b, c, d in itertools.product(range(P), repeat=4):
        if (a * d - b * c) % P == 0:
            continue
        img = []
        for t in range(P + 1):
            if t == INF:
                num, den = a, c
            else:
                num, den = (a * t + b) % P, (c * t + d) % P
            img.append(INF if den == 0 else (num * INV[den]) % P)
        maps.add(tuple(img))
    return sorted(maps)


GROUP = mobius_group()
assert len(GROUP) == P * (P * P - 1)  # |PGL(2,13)| = 2184


def canon(subset):
    return min(tuple(sorted(g[t] for t in subset)) for g in GROUP)


def orbit_reps(k):
    seen = {}
    for sub in itertools.combinations(range(P + 1), k):
        c = canon(sub)
        seen[c] = seen.get(c, 0) + 1
    assert sum(seen.values()) == len(list(itertools.combinations(range(P + 1), k)))
    return seen  # rep -> orbit size


# ---------------------------------------------------------------- plane geometry
def lines_in_direction(s):
    """The 13 lines of F_13^2 with direction s, each as a list of point indices."""
    vx, vy = dir_vector(s)
    out, seen = [], set()
    for i, (x, y) in enumerate(PTS):
        if i in seen:
            continue
        ln = [PTS.index(((x + t * vx) % P, (y + t * vy) % P)) for t in range(P)]
        seen.update(ln)
        out.append(ln)
    assert len(out) == P
    return out


LINES = {s: lines_in_direction(s) for s in range(P + 1)}
PAIRS_BY_DIR = {s: [] for s in range(P + 1)}
for i, j in itertools.combinations(range(len(PTS)), 2):
    (x1, y1), (x2, y2) = PTS[i], PTS[j]
    PAIRS_BY_DIR[slope(x2 - x1, y2 - y1)].append((i, j))
assert all(len(v) == P * P * (P * P - 1) // 2 // (P + 1) == 1014 for v in PAIRS_BY_DIR.values())


def solve(clauses, assumptions=()):
    with Solver(name="cd15", bootstrap_with=clauses) as s:
        ok = s.solve(assumptions=list(assumptions))
        return ok, (s.get_model() if ok else None)


# ---------------------------------------------------------------- Radon formulation
def radon_cnf(U, m, fmax, B, forbid_full_profiles=False):
    """f: F_13^2 -> {0..fmax}; line sums == m in directions of U, <= B elsewhere.
    f(P) is encoded in unary: bits b_1 >= b_2 >= ... >= b_fmax."""
    pool = IDPool()
    bit = {(i, r): pool.id(("b", i, r)) for i in range(len(PTS)) for r in range(1, fmax + 1)}
    cls = []
    for i in range(len(PTS)):
        for r in range(2, fmax + 1):
            cls.append([-bit[(i, r)], bit[(i, r - 1)]])
    for s in range(P + 1):
        for ln in LINES[s]:
            lits = [bit[(i, r)] for i in ln for r in range(1, fmax + 1)]
            if s in U:
                enc = CardEnc.equals(lits=lits, bound=m, vpool=pool, encoding=EncType.seqcounter)
            else:
                enc = CardEnc.atmost(lits=lits, bound=B, vpool=pool, encoding=EncType.seqcounter)
            cls.extend(enc.clauses)
        if forbid_full_profiles and s not in U:
            # some line of direction s has a sum strictly between 0 and P
            sel = []
            for ln in LINES[s]:
                z = pool.id(("mid", s, ln[0]))
                sel.append(z)
                lits = [bit[(i, r)] for i in ln for r in range(1, fmax + 1)]
                for enc in (CardEnc.atleast(lits=lits, bound=1, vpool=pool, encoding=EncType.seqcounter),
                            CardEnc.atmost(lits=lits, bound=P - 1, vpool=pool, encoding=EncType.seqcounter)):
                    cls.extend([c + [-z] for c in enc.clauses])
            cls.append(sel)
    return cls, bit, pool


def f_from_model(model, bit, fmax):
    pos = set(l for l in model if l > 0)
    return [sum(1 for r in range(1, fmax + 1) if bit[(i, r)] in pos) for i in range(len(PTS))]


def check_f(f, U, m, B):
    for s in range(P + 1):
        for ln in LINES[s]:
            t = sum(f[i] for i in ln)
            assert (t == m) if s in U else (t <= B)


# ---------------------------------------------------------------- cap formulation
def cap_cnf(k, allowed=None, use_all=None, equal_chord=False, normalize=False):
    pool = IDPool()
    x = [pool.id(("x", i)) for i in range(len(PTS))]
    cls = []
    if normalize:
        # an affine map of F_13^2 sends three non-collinear points of a cap to
        # (0,0), (1,0), (0,1); it preserves caps and the equal-chord property
        cls.extend([[x[PTS.index(q)]] for q in ((0, 0), (1, 0), (0, 1))])
    for s in range(P + 1):
        for ln in LINES[s]:
            cls.extend(CardEnc.atmost(lits=[x[i] for i in ln], bound=2, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    cls.extend(CardEnc.atleast(lits=x, bound=k, vpool=pool, encoding=EncType.seqcounter).clauses)
    if allowed is not None:
        for s in range(P + 1):
            if s not in allowed:
                for i, j in PAIRS_BY_DIR[s]:
                    cls.append([-x[i], -x[j]])
    if use_all is not None:
        for s in use_all:
            zs = []
            for i, j in PAIRS_BY_DIR[s]:
                z = pool.id(("z", i, j))
                cls.append([-z, x[i]])
                cls.append([-z, x[j]])
                zs.append(z)
            cls.append(zs)
    if equal_chord:
        # chord q - p = lam * dir_vector(s); class of lam up to sign
        for s in range(P + 1):
            vx, vy = dir_vector(s)
            ys = [pool.id(("y", s, c)) for c in range(1, (P - 1) // 2 + 1)]
            cls.extend(CardEnc.atmost(lits=ys, bound=1, vpool=pool, encoding=EncType.pairwise).clauses)
            for i, j in PAIRS_BY_DIR[s]:
                (x1, y1), (x2, y2) = PTS[i], PTS[j]
                lam = ((x2 - x1) * INV[vx]) % P if vx else ((y2 - y1) * INV[vy]) % P
                c = min(lam, P - lam)
                cls.append([-x[i], -x[j], ys[c - 1]])
    return cls, x


def cap_from_model(model, x):
    pos = set(l for l in model if l > 0)
    return [PTS[i] for i in range(len(PTS)) if x[i] in pos]


def directions(points):
    return {slope(q[0] - p[0], q[1] - p[1]) for p, q in itertools.combinations(points, 2)}


def is_cap(points):
    for a, b, c in itertools.combinations(points, 3):
        if ((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) % P == 0:
            return False
    return True


# ---------------------------------------------------------------- the checks
def main():
    t0 = time.time()
    reps = {k: orbit_reps(k) for k in (5, 6, 7, 8, 9)}
    counts = {k: len(v) for k, v in reps.items()}
    print(f"[orbits] PGL(2,13) orbits on k-subsets of PG(1,13): {counts}")
    assert counts[5] == 3 and counts[6] == 5 and counts[7] == 5 and counts[8] == 5

    O7 = canon((0, 1, 2, 4, 5, 6, INF))
    O8cap = canon((0, 1, 2, 3, 4, 5, 6, INF))
    O8rad_paper = (0, 1, 2, 3, 5, 6, 9, INF)
    O8rad = canon(O8rad_paper)
    O6 = canon((0, 1, 2, 3, 8, INF))
    assert O8cap != O8rad

    # ---- Lemma 9 (planar caps over F_13)
    for S in reps[9]:
        ok, _ = solve(cap_cnf(8, allowed=set(S))[0])
        assert not ok
    print("[Lemma 9(1)] no 8-cap has all chord directions in a 9-set (all 9-set orbits): UNSAT")

    for S in reps[6]:
        assert not solve(cap_cnf(7, allowed=set(S))[0])[0]
    sat7 = [T for T in reps[7] if solve(cap_cnf(7, allowed=set(T))[0])[0]]
    assert sat7 == [O7], sat7
    for S in reps[8]:
        assert not solve(cap_cnf(7, allowed=set(S), use_all=S)[0])[0]
    O7_members = [T for T in itertools.combinations(range(P + 1), 7) if canon(T) == O7]
    sup = {canon(tuple(sorted(set(T) | {e}))) for T in O7_members for e in range(P + 1) if e not in T}
    assert sup == {O8cap}
    print("[Lemma 9(2)] 7-caps with <= 8 directions: exactly 7 directions, one orbit O_7;"
          " every 8-superset of an O_7 set lies in orbit O_8cap")

    # the coordinates used in the paper
    assert canon((0, 1, 2, 4, 5, 6, INF)) == O7
    assert not solve(cap_cnf(6, allowed=set(O8rad_paper))[0])[0]
    lifts = cap_lifts = 0
    mind = 99
    for z2, z3, z4 in itertools.product(range(P), repeat=3):
        Spts = [(0, 0), (0, 1), (1, 0), (5, z2), (8, z3), (12, z4)]
        lifts += 1
        if is_cap(Spts):
            cap_lifts += 1
            mind = min(mind, len(directions(Spts)))
    assert lifts == 2197 and cap_lifts == 464 and mind == 8
    print(f"[Lemma 9(3)] no 6-cap with directions in O_8rad: UNSAT; lifts: {cap_lifts}/{lifts} are 6-caps, min #dirs = {mind}")

    for S in reps[5]:
        assert not solve(cap_cnf(5, allowed=set(S))[0])[0]
    for k in (5, 6):
        satk = [T for T in reps[6] if solve(cap_cnf(k, allowed=set(T))[0])[0]]
        assert satk == [O6], (k, satk)
    print("[Lemma 9(4)] 5-caps need >= 6 directions; 5- and 6-caps with 6 directions: one orbit O_6")

    ok, model = solve(cap_cnf(8, equal_chord=True, normalize=True)[0])
    assert not ok
    cls, xv = cap_cnf(7, equal_chord=True, normalize=True)
    ok, model = solve(cls)
    assert ok
    w = cap_from_model(model, xv)
    assert len(w) >= 7 and is_cap(w)
    print(f"[Lemma 9(5)] no 8-cap with parallel chords equal up to sign: UNSAT; a 7-point example exists: {w[:7]}")

    # ---- Lemma 10(2), existence part: a line-sum function for U = O_8rad exists
    ok, model = solve(radon_cnf(set(O8rad_paper), 2, 2, 12)[0])
    assert ok
    cls, bit, _ = radon_cnf(set(O8rad_paper), 2, 2, 12)
    ok, model = solve(cls)
    fsol = f_from_model(model, bit, 2)
    check_f(fsol, set(O8rad_paper), 2, 12)
    print("[Lemma 10(2)] a function f with uniform set O_8rad exists (SAT; witness re-checked line by line)")
    # Regression example (found by an independent referee): an f whose uniform set is in
    # the orbit of O_8rad and whose other line sums are all <= 6.  It shows that Lemma
    # 10(3)-(5) must be stated for an exact uniform set U (|U| = 7, 6, 5), not |U| >= 7.
    wpts = {(0, 0): 1, (0, 2): 1, (0, 3): 1, (0, 5): 1, (1, 1): 1, (1, 9): 1, (1, 11): 1,
            (1, 12): 1, (2, 1): 1, (3, 0): 1, (3, 7): 1, (3, 8): 1, (3, 10): 2, (3, 12): 1,
            (4, 6): 1, (5, 6): 1, (5, 8): 1, (5, 9): 1, (5, 11): 1, (6, 2): 1, (6, 4): 1,
            (6, 5): 1, (6, 7): 1, (8, 3): 1, (11, 4): 1}
    fw = [wpts.get(q, 0) for q in PTS]
    assert sum(fw) == 26
    Uw = [s for s in range(P + 1) if all(sum(fw[i] for i in ln) == 2 for ln in LINES[s])]
    assert len(Uw) == 8 and canon(tuple(Uw)) == O8rad
    assert max(sum(fw[i] for i in ln) for s in range(P + 1) if s not in Uw for ln in LINES[s]) == 6
    print(f"[Lemma 10, exactness] regression example: uniform set {Uw} (orbit O_8rad), other line sums <= 6")

    # The exclusions of Lemma 10 and Theorem 9 are hard for SAT solvers.  Lemma 10(1)-(2)
    # are checked by column_search_f13.c (driven by column_check_f13.py); Lemma 10(3)-(5)
    # and Theorem 9 are checked only by verify_f13.py / verify_radon_f13.c.

    # Step 8 count
    assert 1 + 14 * 3 == 43 and 7 * 43 == 301 < 325 == 26 * 25 // 2
    print("[Thm 6, Step 8] |D(E)| <= 43 and 7*43 = 301 < 325 = C(26,2)")

    # ---- Theorem 8 identity, exact, for primes up to 1009
    primes = [p for p in range(5, 1010) if all(p % q for q in range(2, p) if q * q <= p)]
    assert len(primes) == 167
    good = []
    for p in primes:
        q = p * p + p + 1
        for m, sign in (((p - 1) // 2, -1), ((p + 1) // 2, 1)):
            E = m * p
            lin = sum(r * r for r in (range(0, p) if sign < 0 else range(1, p + 1)))
            uni = p * m * m
            con = m * p * p
            rhs = p * p * E + (p + 1) * E * E
            # q*lin - u*(lin-uni) - c*(lin-con) = rhs  =>  (lin-uni)*(u - 2c) = q*lin - rhs
            assert lin - con == -2 * (lin - uni)
            num, den = q * lin - rhs, lin - uni  # u - 2c = num / den
            if sign < 0:
                assert 12 * den == p * (p - 1) * (p + 1)
                assert num * (p + 1) == (p - 2) * (p - 1) ** 2 * den
                if num % den == 0:
                    good.append(p)
            else:
                assert num == (p * p - 5 * p - 2) * den
    assert good == [5, 11]
    print("[Thm 8] identities (p+1)(u-2c) = (p-2)(p-1)^2 and u-2c = p^2-5p-2 hold for 167 primes; divisibility only at p = 5, 11")
    print(f"ALL CAP SAT CHECKS PASSED ({time.time() - t0:.1f} s)")


if __name__ == "__main__":
    main()
