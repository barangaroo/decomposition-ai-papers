"""Solver-free construction of the Stage-A relaxation rows (arXiv:2611.34855, Sections 3.3-3.4).

Standard library only. This module is on the import path of stageA_verify.py, so it must never import
numpy or scipy: the float LP oracle (stageA_lp.py) imports this module, not the other way round.

A Model holds, for one root type (and, when c = 1, one rational square class of the residuals):
  * the columns (pattern, multiplicity) that survive the filters of Sections 3.3 and 3.4.1 (5),(6);
  * the "static" rows A x <= b, each with a unique name that serves as its stable row identifier;
  * the per-block tangent rows (19) and the energy row of Lemma 3.6, built on demand.

Row identifiers used in certificates:
  <static row name>     a row of Model.rows (names are unique; Model.add refuses duplicates)
  "tangent:<i>"         the i-th entry [block, g] of the certificate's own "tangents" list
  "energy"              4*D + sum_B s_B <= 70

Variants of the one-label rows on A_d factors:
  grouped  (default)  at most one label per A_d factor uses ANY nonsingleton slot (k >= 2). This is the
                      row the authors' verifier uses; it follows from Lemma 3.7 (two labels with subset
                      sizes k, l >= 2 on one A_d factor have pairing width 2 min(k, l) >= 4).
  per-slot            one row per slot k >= 2, which is what the manuscript text literally states
                      (lines 1675, 1713, 1734 of reference/arxiv_2611.34855v1.txt). Weaker.
"""
from fractions import Fraction as Fr
from math import comb
from itertools import product

from stageA_model import B, rank, slots, patterns, pattern_info, mult_cap, deficit, rho_upper
from coverage import ALL, allowed, multisets

EXCEPTIONAL = ("A1^11", "A1^12", "A1^13", "A2^7")
VARIANT_GROUPED = "grouped"
VARIANT_PER_SLOT = "per-slot"
ENERGY_ID = "energy"
TANGENT_PREFIX = "tangent:"


def sqclass(fr):
    """Squarefree positive integer representing the rational square class of positive Fraction fr."""
    n = fr.numerator * fr.denominator
    res = 1
    d = 2
    while d * d <= n:
        cnt = 0
        while n % d == 0:
            n //= d
            cnt += 1
        if cnt % 2 == 1:
            res *= d
        d += 1
    return res * n


def exceeds_rho_lower(upper_val, d):
    """True if upper_val < 365*d/19 - sqrt((70 - 16/19)*d*(19-d)/19) (exact rational squaring)."""
    centre = Fr(365 * d, 19)
    diff = centre - upper_val
    if diff <= 0:
        return False
    r2 = Fr(70 * 19 - 16, 19) * d * (19 - d) / 19
    return diff * diff > r2


class Model:
    def __init__(self, rtype, sq_cls=None, per_slot=False):
        self.rtype = dict(rtype)
        self.types = sorted(self.rtype)
        self.r = sum(rank(t) * n for t, n in self.rtype.items())
        self.c = 19 - self.r
        self.sq_cls = sq_cls
        self.per_slot = bool(per_slot)
        c = self.c
        all_pats = patterns(self.rtype)
        cols = []
        for p in all_pats:
            sl, w, h, dact = pattern_info(p, c)
            if h > 0 and c == 0:
                continue
            if len(p) == 0 and c == 0:
                continue
            if sq_cls is not None and h > 0 and sqclass(h) != sq_cls:
                continue
            cap = mult_cap(p, c)
            # Section 3.4.2 (2) and (3): exact fiber bounds for A1^3+D6+D10 and A5^3+D4
            if self.rtype == {("A", 1): 3, ("D", 6): 1, ("D", 10): 1}:
                if sorted(p) == [(("A", 1), 0), (("D", 6), 0), (("D", 10), 0)]:
                    cap = min(cap, 24)
            if self.rtype == {("A", 5): 3, ("D", 4): 1}:
                if len(p) == 2 and any(t == ("A", 5) and j == 2 for t, j in p) and any(t == ("D", 4) for t, j in p):
                    cap = min(cap, 12)
            for m in range(1, cap + 1):
                if h == 0 and not self._zero_res_allowed(p, m, all_pats):
                    continue
                cols.append((p, m))
        self.cols = cols
        n = len(cols)
        self.n = n
        # exact features
        self.m = [m for p, m in cols]
        self.h = [pattern_info(p, c)[2] for p, m in cols]
        self.st = {t: [sum(1 for tt, j in p if tt == t) for p, m in cols] for t in self.types}
        self.wt = {t: [sum((slots(tt)[j]["w"] for tt, j in p if tt == t), Fr(0)) for p, m in cols] for t in self.types}
        self.defi = [deficit(p, m) for p, m in cols]
        # blocks
        self.blocks = [(t, self.rtype[t] * rank(t)) for t in self.types]
        if c > 0:
            self.blocks.append(("res", c))
        self.nb = len(self.blocks)
        self.rows = []  # static rows: (name, x-coefficients [Fr], epigraph coefficients {block: Fr}, rhs Fr)
        self.row_index = {}  # name -> index in self.rows
        self._build_static()

    def _zero_res_allowed(self, p, m, all_pats):
        """Section 3.4.1 (5): zero-residual filter on A_d non-half-size slots."""
        c = self.c
        for idx_i, (t, j) in enumerate(p):
            if t[0] != "A":
                continue
            d = t[1]
            s = j + 1
            if 2 * s == d + 1:
                continue  # half-size slot
            w_slot = slots(t)[j]["w"]
            extra = Fr(0)
            if s == 1 and (d + 1) % 2 == 0:
                half_j = (d + 1) // 2 - 1
                w_half = slots(t)[half_j]["w"]
                # remaining components of p
                rem_p = {}
                for idx_k, (tk, jk) in enumerate(p):
                    if idx_k != idx_i:
                        rem_p[tk] = rem_p.get(tk, 0) + 1
                for p2 in all_pats:
                    _, _, h2, _ = pattern_info(p2, c)
                    # Only partner labels that can exist in this model: no positive residual when c = 0,
                    # and only the branch's square class when c = 1 (item (5): "if such a slot can occur").
                    # This is tighter than the authors' code, which maximises over all patterns.
                    if h2 > 0 and c == 0:
                        continue
                    if self.sq_cls is not None and h2 > 0 and sqclass(h2) != self.sq_cls:
                        continue
                    # must contain (t, half_j)
                    pos = [k for k, (tk, jk) in enumerate(p2) if tk == t and jk == half_j]
                    if not pos:
                        continue
                    # remaining components of p2 must be disjoint from rem_p (fit in rtype - {t} - rem_p)
                    rem_p2 = {}
                    for idx_k, (tk, jk) in enumerate(p2):
                        if idx_k != pos[0]:
                            rem_p2[tk] = rem_p2.get(tk, 0) + 1
                    ok_fit = True
                    for tk, cnt in rem_p2.items():
                        used = rem_p.get(tk, 0) + (1 if tk == t else 0)
                        if used + cnt > self.rtype[tk]:
                            ok_fit = False
                            break
                    if ok_fit:
                        cap2 = mult_cap(p2, c)
                        extra = max(extra, cap2 * w_half)
            if exceeds_rho_lower(m * w_slot + extra, d):
                return False
        return True

    def Tcoef(self, bi):
        t, d = self.blocks[bi]
        if t == "res":
            return [self.m[j] * self.h[j] for j in range(self.n)]
        return [self.m[j] * self.wt[t][j] for j in range(self.n)]

    def add(self, name, coef, rhs, scoef=None):
        if name in self.row_index or name == ENERGY_ID or name.startswith(TANGENT_PREFIX):
            raise ValueError(f"row identifier is not unique or is reserved: {name!r}")
        self.row_index[name] = len(self.rows)
        self.rows.append((name, coef, scoef or {}, Fr(rhs)))

    def _build_static(self):
        n, c, r = self.n, self.c, self.r
        M = [Fr(x) for x in self.m]
        self.add("total<=73", M, 73)
        self.add("total>=73", [-x for x in M], -73)
        if c > 0:
            self.add("empty<=B(c)", [Fr(1) if len(self.cols[j][0]) == 0 else Fr(0) for j in range(n)], B(c))
        self.add("zero-residual lines<=B(r)", [M[j] if self.h[j] == 0 else Fr(0) for j in range(n)], B(r))
        for t in self.types:
            nt = self.rtype[t]
            if nt >= 2:
                self.add(f"pairs {t}", [Fr(comb(s, 2)) for s in self.st[t]], comb(nt, 2))
        for a in range(len(self.types)):
            for b_ in range(a + 1, len(self.types)):
                t, u = self.types[a], self.types[b_]
                self.add(f"pairs {t}x{u}", [Fr(self.st[t][j] * self.st[u][j]) for j in range(n)], self.rtype[t] * self.rtype[u])
        for t in self.types:
            if t[0] == "A":
                if self.per_slot:
                    # Paper-literal reading: each nonsingleton slot k >= 2 separately (weaker).
                    for si, s in enumerate(slots(t)):
                        if si >= 1:
                            coef = [Fr(sum(1 for tt, jj in self.cols[j][0] if tt == t and jj == si)) for j in range(n)]
                            if any(coef):
                                self.add(f"one-label {s['name']} per-slot", coef, self.rtype[t])
                else:
                    # Lemma 3.7: any two nonsingleton A_d slots (k, l >= 2) have pairing width >= 4,
                    # so at most one label per A_d component can use any nonsingleton slot.
                    nonsing = [Fr(sum(1 for tt, jj in self.cols[j][0] if tt == t and jj >= 1)) for j in range(n)]
                    if any(nonsing):
                        self.add(f"one-label {t[0]}{t[1]} nonsing", nonsing, self.rtype[t])
            else:
                for si, s in enumerate(slots(t)):
                    if s["one_label"]:
                        self.add(f"one-label {s['name']}", [Fr(sum(1 for tt, jj in self.cols[j][0] if tt == t and jj == si)) for j in range(n)], self.rtype[t])
            if t[0] == "A":
                single = ((t, 0),)
                bound = (4 + 8 // (t[1] - 1)) if t[1] >= 2 else c
                self.add(f"singleton-only {t}", [M[j] if self.cols[j][0] == single else Fr(0) for j in range(n)], self.rtype[t] * bound)
        # Section 3.4.1 (3): higher support packing
        for t in self.types:
            nt = self.rtype[t]
            if nt == 5:
                self.add(f"nt=5 triple+ {t}", [Fr(1) if self.st[t][j] >= 3 else Fr(0) for j in range(n)], 2)
            for u in self.types:
                a = self.rtype[u] - (1 if t == u else 0)
                for k in range(2, a + 1):
                    coef = [Fr(self.st[t][j]) if (self.st[u][j] - (1 if t == u else 0)) >= k else Fr(0) for j in range(n)]
                    if any(coef):
                        self.add(f"pack3 {t} {u} k={k}", coef, nt * (a // k))
        # Section 3.4.2 (1): seven A2 components and c < 5
        if self.rtype.get(("A", 2), 0) == 7 and c < 5:
            p_coef = [Fr(1) if (len(self.cols[j][0]) == 3 and all(tt == ("A", 2) for tt, _ in self.cols[j][0])) else Fr(0) for j in range(n)]
            p_bound = max(5, (8 * c) // (9 - c))
            self.add("A2^7 pure triples", p_coef, p_bound)
            if self.rtype == {("A", 1): 1, ("A", 2): 7}:
                q_coef = [Fr(1) if sorted(tt for tt, _ in self.cols[j][0]) == [("A", 1), ("A", 2), ("A", 2)] else Fr(0) for j in range(n)]
                self.add("A1+A2^7 2p+q<=13", [2 * p_coef[j] + q_coef[j] for j in range(n)], 13)
        # Section 3.4.1 (6): when c==1, at least one positive-residual line (not a row of the authors' code)
        if c == 1:
            self.add("c=1 pos-res>=1", [-M[j] if self.h[j] > 0 else Fr(0) for j in range(n)], -1)
        # averaging (17)
        ranges = [range(self.rtype[t] + 1) for t in self.types]
        combos = list(product(*ranges))
        if len(combos) > 4000:
            combos = [k for k in combos if sum(1 for x in k if x) <= 2]
        for k in combos:
            d = sum(k[i] * rank(self.types[i]) for i in range(len(k)))
            if d == 0 or d > 19:
                continue
            coef = []
            for j in range(n):
                f = Fr(1)
                for i, t in enumerate(self.types):
                    f *= Fr(comb(self.rtype[t] - self.st[t][j], k[i]), comb(self.rtype[t], k[i]))
                coef.append(M[j] * f)
            self.add(f"avg {k}", coef, B(19 - d))
            if r - d >= 0:
                self.add(f"avg0 {k}", [coef[j] if self.h[j] == 0 else Fr(0) for j in range(n)], B(r - d))
        # two-sided trace bounds on unions of blocks
        T = [self.Tcoef(bi) for bi in range(self.nb)]
        for mask in range(1, 2 ** self.nb):
            if self.nb > 12:
                break
            idx = [bi for bi in range(self.nb) if mask >> bi & 1]
            d = sum(self.blocks[bi][1] for bi in idx)
            coef = [sum((T[bi][j] for bi in idx), Fr(0)) for j in range(n)]
            rho = rho_upper(d)
            centre = Fr(365 * d, 19)
            self.add(f"trace<= {idx}", coef, centre + rho)
            self.add(f"trace>= {idx}", [-x for x in coef], -(centre - rho))
        self.T = T

    def tangent_row(self, bi, g):
        """Tangent row (19) for one block: 2 g T_B - s_B <= d_B (38 g + g^2). Valid for every rational g,
        because s_B stands for (T_B - 19 d_B)^2 / d_B >= 2 g T_B - d_B (38 g + g^2)."""
        g = Fr(g)
        d = self.blocks[bi][1]
        return (f"tangent b{bi} g={g}", [2 * g * x for x in self.T[bi]], {bi: Fr(-1)}, d * (38 * g + g * g))

    def energy_row(self):
        """Lemma 3.6 with merged blocks: 4 D + sum_B s_B <= 70."""
        return (ENERGY_ID, [4 * x for x in self.defi], {bi: Fr(1) for bi in range(self.nb)}, Fr(70))


def rtype_str(rt):
    return "+".join(f"{t[0]}{t[1]}" + (f"^{k}" if k > 1 else "") for t, k in sorted(rt.items()))


def parse_type(s):
    """Inverse of rtype_str. Raises ValueError unless s is exactly the canonical string of a root type."""
    rt = {}
    for part in s.split("+"):
        base, _, power = part.partition("^")
        if len(base) < 2 or base[0] not in "ADE" or not base[1:].isdigit():
            raise ValueError(f"bad component {part!r} in type {s!r}")
        k = int(power) if power else 1
        t = (base[0], int(base[1:]))
        if t in rt or k < 1:
            raise ValueError(f"bad component {part!r} in type {s!r}")
        rt[t] = k
    if rtype_str(rt) != s:
        raise ValueError(f"type string is not canonical: {s!r}")
    return rt


def all_types():
    """All allowed root types of rank 11..19 (6,709), as dicts, in a fixed order."""
    alw = [m for m in multisets([c for c in ALL if allowed(c)], 19) if sum(c[1] for c in m) >= 11]
    out = []
    for m in alw:
        d = {}
        for cc in m:
            d[cc] = d.get(cc, 0) + 1
        out.append(d)
    return out


def stage_a_types():
    """The 6,705 non-exceptional types treated by the rational certificates, in a fixed order."""
    return [t for t in all_types() if rtype_str(t) not in EXCEPTIONAL]


def type_rank(rt):
    return sum(rank(t) * n for t, n in rt.items())


def square_classes(rtype):
    """Section 3.4.1 (6), c = 1: the square classes of all positive residual squares of the permitted
    patterns (the empty support, h = 5, included). Every real configuration falls in one of them."""
    return sorted({sqclass(pattern_info(p, 1)[2]) for p in patterns(rtype) if pattern_info(p, 1)[2] > 0})
