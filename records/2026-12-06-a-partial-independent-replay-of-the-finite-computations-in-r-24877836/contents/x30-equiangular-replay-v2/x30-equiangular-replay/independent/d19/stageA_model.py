"""Own model of the Stage-A relaxation (paper arXiv:2611.34855, Sections 3.1-3.4): component data, patterns,
multiplicity caps and deficit bounds. The rows built on top of it are in stageA_rows.py.

Provenance, stated plainly. This model was written from the manuscript text, not ported from the authors'
verifier, with one exception: the grouped one-label row on A_d factors ("at most one label per A_d factor
uses ANY nonsingleton slot k >= 2", built in stageA_rows.py). The manuscript states only the per-slot rule
(lines 1675, 1713, 1734 of reference/arxiv_2611.34855v1.txt). With the per-slot rows three types (A8+A9,
A1+A7+A9, A1^3+A5^3) were not excluded, and the grouped row was adopted after consulting the authors'
root19_mixed_deficit.py (lines 29 and 143), which uses it. It is justified by Lemma 3.7 of the paper: two
distinct labels with subset sizes k, l >= 2 on one A_d factor have pairing width 2 min(k, l) >= 4, while all
pairings must lie in {-1, 1}. `stageA_lp.py --per-slot` reproduces the three non-exclusions.

A later row-by-row comparison with the authors' setup() on all 6,705 types found the two relaxations to be
the same in substance: identical deficit bounds on every shared column, every row of theirs present here,
and identical columns except on 25 types (and 154 of 15,797 c = 1 branches) where this model is tighter.
The differences are marked in stageA_rows.py: the partner restriction in filter (5) and the row "at least
one positive-residual line when c = 1"; both are valid, and no exclusion depends on them. Because the two
models coincide, agreement with the authors' code is no protection against a modelling error shared with
the paper.

Standard library only (this module is on the import path of the solver-free verifier stageA_verify.py).

Units: original line vectors v have v^2 = 5, roots s have s^2 = 4 (the paper's 'square-four normalization').
"""
from fractions import Fraction as Fr
from math import comb, floor, isqrt
from itertools import product

# ---------- B(d), eq. (9) ----------
_b = {14: 28, 16: 40, 17: 48, 18: 59}


def B(d):
    if d < 0:
        raise ValueError(d)
    if d == 0:
        return 0
    t = (24 * d) // (25 - d)
    return min(t, _b.get(d, t))


# ---------- component data (Table 5) ----------
def rank(t):
    return t[1]


def coxeter(t):
    k, n = t
    return {"A": n + 1, "D": 2 * n - 2, "E": {6: 12, 7: 18, 8: 30}.get(n)}[k]


def slots(t):
    """Nonzero minuscule slots of a component type: list of dicts with
    name, w (projection square), delta, orbit, fiber, one_label (<=1 label per component),
    single (max within-component weighted contribution of one norm-8 pair vector)."""
    k, n = t
    out = []
    if k == "A":
        q = n + 1
        for s in range(1, q // 2 + 1):
            out.append(dict(name=f"A{n}k{s}", w=Fr(2 * s * (q - s), q), delta=s, orbit=comb(q, s),
                            fiber=comb(q, s - 1) // s, one_label=(s >= 2), single=(Fr(0) if s == 1 else Fr(8, q)),
                            singleton=(s == 1)))
    elif k == "D":
        if n == 4:
            for nm in ("v", "s+", "s-"):
                out.append(dict(name=f"D4{nm}", w=Fr(2), delta=2, orbit=8, fiber=2, one_label=True, single=Fr(2), singleton=False))
        else:
            out.append(dict(name=f"D{n}v", w=Fr(2), delta=2, orbit=2 * n, fiber=2, one_label=True, single=Fr(2), singleton=False))
            out.append(dict(name=f"D{n}s", w=Fr(n, 2), delta=n // 2, orbit=2 ** (n - 1), fiber=(2 ** n) // (n + 1),
                            one_label=True, single=Fr(2), singleton=False))
    elif k == "E":
        if n == 6:
            out.append(dict(name="E6", w=Fr(8, 3), delta=2, orbit=27, fiber=27, one_label=True, single=Fr(2), singleton=False))
        elif n == 7:
            out.append(dict(name="E7", w=Fr(3), delta=3, orbit=56, fiber=56, one_label=True, single=Fr(2), singleton=False))
    return out


def patterns(rtype):
    """rtype: dict type->count. Returns list of patterns: tuple of (type, slotindex) sorted, with at most
    n_t slots of type t (distinct components), total energy <= 5, and h>0 => sum delta <= 3."""
    types = sorted(rtype)
    per_type_choices = []
    for t in types:
        sl = slots(t)
        # multisets of slot indices of size 0..n_t
        ch = []

        def rec(i, cur):
            ch.append(tuple(cur))
            if len(cur) == rtype[t]:
                return
            for j in range(i, len(sl)):
                cur.append(j)
                rec(j, cur)
                cur.pop()

        rec(0, [])
        per_type_choices.append([(t, c) for c in ch])
    res = []

    def rec2(i, cur, energy):
        if energy > 5:
            return
        if i == len(types):
            res.append(tuple(cur))
            return
        t = types[i]
        sl = slots(t)
        for (_, c) in per_type_choices[i]:
            e = sum((sl[j]["w"] for j in c), Fr(0))
            if energy + e <= 5:
                rec2(i + 1, cur + [(t, j) for j in c], energy + e)

    rec2(0, [], Fr(0))
    out = []
    for p in res:
        w = sum((slots(t)[j]["w"] for t, j in p), Fr(0))
        h = 5 - w
        dl = sum(slots(t)[j]["delta"] for t, j in p)
        if h > 0 and dl > 3:
            continue
        out.append(p)
    return out


def pattern_info(p, c):
    sl = [slots(t)[j] for t, j in p]
    w = sum((s["w"] for s in sl), Fr(0))
    h = 5 - w
    dact = sum(rank(t) for t, j in p)
    return sl, w, h, dact


def mult_cap(p, c):
    """Upper bound on multiplicity of a label with pattern p (Sec 3.3.1)."""
    sl, w, h, dact = pattern_info(p, c)
    if len(p) == 0:
        return 1  # empty support labels have multiplicity one
    cap = B(dact + (1 if h > 0 else 0))
    if h > 1:
        cap = min(cap, int(floor(Fr(4) / (h - 1))))
    # fiber x orbit products
    orb = [s["orbit"] for s in sl]
    fib = [s["fiber"] for s in sl]
    best = None
    for i in range(len(sl)):
        v = fib[i]
        for j in range(len(sl)):
            if j != i:
                v *= orb[j]
        best = v if best is None else min(best, v)
    cap = min(cap, best)
    if h == 0 and len(p) == 5 and all(t == ("A", 1) for t, j in p):
        cap = min(cap, 5)
    return cap


def deficit(p, m, refine=True):
    """Lower bound (15) for the total deficit of one label of pattern p, multiplicity m."""
    sl = [(t, slots(t)[j]) for t, j in p]
    if not sl:
        return Fr(0)
    pairs = comb(m, 2)
    two = len(sl) >= 2
    Ci = []
    for i, (t, s) in enumerate(sl):
        ci = s["single"] if s["delta"] != 1 else Fr(0)
        if two:
            ci = max(ci, Fr(2, coxeter(t)))
        Ci.append(ci)
    C = max((s["single"] if s["delta"] != 1 else Fr(0)) for t, s in sl)
    if two:
        for i in range(len(sl)):
            for j in range(len(sl)):
                if i != j:
                    C = max(C, Fr(2, coxeter(sl[i][0])) + Fr(2, coxeter(sl[j][0])))
    W = [s["w"] for t, s in sl]
    a = m * sum(W, Fr(0)) - C * pairs
    b = sum((max(Fr(0), m * W[i] - Ci[i] * pairs) for i in range(len(sl))), Fr(0))
    best = max(Fr(0), a, b)
    # refinement (16): labels using only A-singleton slots, except the zero-residual all-A1 label
    if refine and all(s["singleton"] for t, s in sl) and len(sl) >= 2:
        h = 5 - sum(W, Fr(0))
        if not (h == 0 and all(t == ("A", 1) for t, s in sl)):
            q = [t[1] + 1 for t, s in sl]
            def P(mm, L):
                return (mm // L) * comb(L, 2) + comb(mm % L, 2)
            tot = Fr(0)
            per = [Fr(0)] * len(sl)
            for i in range(len(sl)):
                for j in range(i + 1, len(sl)):
                    pij = P(m, min(q[i], q[j]))
                    tot += (Fr(2, q[i]) + Fr(2, q[j])) * pij
                    per[i] += Fr(2, q[i]) * pij
                    per[j] += Fr(2, q[j]) * pij
            best = max(best, m * sum(W, Fr(0)) - tot, sum((max(Fr(0), m * W[i] - per[i]) for i in range(len(sl))), Fr(0)))
    return best


def rho_upper(d):
    """Rational upper bound for sqrt((70-16/19) d (19-d)/19), rounded up to 1/100 (checked by squaring)."""
    r2 = Fr(70 * 19 - 16, 19) * d * (19 - d) / 19
    # ceil(100*sqrt(r2))/100
    num = r2 * 10000
    k = isqrt(num.numerator // num.denominator)
    while Fr(k * k) < num:
        k += 1
    while k > 0 and Fr((k - 1) ** 2) >= num:
        k -= 1
    r = Fr(k, 100)
    if r * r < r2:  # explicit check (not an assert, so it survives python -O)
        raise ArithmeticError(f"rho_upper({d}): {r} is not an upper bound")
    return r
