#!/usr/bin/env python3
"""Recompute the Theorem 3 constants C_{i,t} and C'_{i,t} (t = 3, 4, 5) from the
term-by-term formulas of Appendix A (Appendix A of the paper).

Exact rational arithmetic only (fractions.Fraction); no floating point.
Every term is written from the appendix's numbered formulas (A.1)-(A.18) and
(A'.1)-(A'.9), and carries the label used there.  The existing package functions
are imported ONLY at the end, for the equality comparison.

Usage:  python3 recompute.py         (refuses to run under python -O)
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("theorem3_constants.py requires assertions; do not run it under python -O")

import math
import sys
from fractions import Fraction as Fr
from pathlib import Path

C = math.comb
Q1, Q2, Q3P, Q3C = "Q1", "Q2", "Q3[qpi*qc]", "Q3[qc^2]"


def stirling2(n: int, k: int) -> int:
    """S(n, k) from the recurrence S(n,k) = k S(n-1,k) + S(n-1,k-1)."""
    table = [[0] * (k + 1) for _ in range(n + 1)]
    table[0][0] = 1
    for i in range(1, n + 1):
        for j in range(1, min(i, k) + 1):
            table[i][j] = j * table[i - 1][j] + table[i - 1][j - 1]
    return table[n][k]


def bell(n: int) -> int:
    return sum(stirling2(n, m) for m in range(0, n + 1))


def p87(e: int) -> Fr:
    return Fr(8, 7) ** e


class Ledger:
    """Collects (label, order, value) triples; the order says which monomial the term multiplies."""

    def __init__(self) -> None:
        self.rows: list[tuple[str, str, Fr]] = []

    def add(self, label: str, order: str, value: Fr) -> None:
        assert value >= 0, (label, value)
        if value:
            self.rows.append((label, order, Fr(value)))

    def total(self, order: str) -> Fr:
        return sum((v for _, o, v in self.rows if o == order), Fr(0))

    def by_label(self) -> dict[tuple[str, str], Fr]:
        out: dict[tuple[str, str], Fr] = {}
        for lab, o, v in self.rows:
            key = (lab.split("[")[0], o)
            out[key] = out.get(key, Fr(0)) + v
        return out


# ---------------------------------------------------------------------------
# Order-assignment rules (R1)-(R3) of Appendix A.0, for a monomial
#   q_pi^a q_c^c / N^b   (c in {1, 2}).
# ---------------------------------------------------------------------------

def rule_R1(t: int, a: int, b: int, c: int) -> bool:
    """q_pi^a q_c^c N^-b <= q_pi^t q_c N^-t  when a >= t and a + c <= b + 1."""
    return a >= t and a + c <= b + 1


def rule_R2(a: int, b: int) -> bool:
    """q_pi^a q_c^2 N^-b <= q_c^2 N^-2  when 0 <= a <= b - 2."""
    return 0 <= a <= b - 2


def rule_R3(a: int, b: int) -> bool:
    """q_pi^a q_c N^-b <= q_pi q_c N^-2  when 1 <= a <= b - 1."""
    return 1 <= a <= b - 1


# ---------------------------------------------------------------------------
# A.1-A.6: single public permutation, Theorem 3(1)
# ---------------------------------------------------------------------------

def single_perm(t: int) -> tuple[Ledger, dict]:
    assert t >= 3
    L = Ledger()
    e = lambda s: Fr(32, 15) * p87(s)          # e(s) = 2 * (16/15) (8/7)^s
    ct2 = C(t, 2)

    # (A.1) Pr[B_0] <= Q1
    L.add("A.1 Pr(B0)", Q1, Fr(1))
    # (A.2) 2 * E|G_bad,1out|/N <= 2t Q1
    L.add("A.2 2x bad-1out", Q1, Fr(2 * t))
    # (A.3) 2 * E|G_bad,1coll|/N <= 2 * 3t^2 Q1 (Lemma 3.3 coefficient rounded up to 3t^2)
    exact_l33 = Fr(15, 7) * (t + Fr(t - 1, 8)) + Fr(16, 7) * t * (t - 1) + Fr(1, 7) * (t - 1) * (t - 2)
    assert exact_l33 == Fr(136 * t * t - 17 * t + 1, 56) <= 3 * t * t
    L.add("A.3 2x bad-1coll", Q1, Fr(2 * 3 * t * t))
    # (A.4) 2 * E|G_bad,2sq|/N <= 16 C(t,2) q_pi^{t-2} q_c/(alpha N^{t-1}) <= 16 C(t,2) q_pi q_c/(alpha N^2)
    assert rule_R3(t - 2, t - 1)
    L.add("A.4 2x bad-2sq", Q3P, Fr(16 * ct2))

    # (A.5) Regime 1, v-part: (8/3) v^2/N^2 per j in I_2, v <= (2t+1) q_pi, E|I_2| <= C(t,2) q_pi^{t-2} q_c/(alpha N^{t-2})
    L.add("A.5 R1 v^2", Q1, Fr(8, 3) * (2 * t + 1) ** 2 * ct2)
    # (A.6) Regime 1, r_2-part: (8/3)(2/N) per j, -> 16/3 C(t,2) q_pi^{t-2} q_c/(alpha N^{t-1})
    L.add("A.6 R1 r2", Q3P, Fr(16, 3) * ct2)

    # (A.7)+(A.8) self-collision (2 delta_self, all s >= 3) and non-injective (2 N C(s,2) v^{s-2}/(M_0)_s, odd s)
    a_self, b_self = Fr(3 * ct2), Fr(3 * t * ct2 + 2 * ct2 * ct2)
    a_ni, b_ni = e(t) * ct2, t * e(t) * ct2
    # check that s = t dominates the odd-s non-injective coefficient e(s) C(s,2) 8^{-(s-3)}
    for s in range(3, t + 1, 2):
        assert e(s) * C(s, 2) * Fr(1, 8) ** (s - 3) <= e(t) * ct2
    self_coeff = max(a_self + a_ni, b_self + b_ni)
    L.add("A.7-8 self+noninj (max of qpi*qc and qc^2 coefficients)", Q3C, self_coeff)

    # (A.9) Regime 2, even s in [4, t]
    for s in range(4, t + 1, 2):
        if s < t:
            L.add(f"A.9 R2 even s<t[s={s}]", Q1, e(s) * C(t, s) * t ** (2 * s))
        else:
            L.add(f"A.9 R2 even s=t[s={s}]", Q1, e(t) * 2 ** (t - 1))
            L.add(f"A.9 R2 even s=t[s={s}]", Q2, e(t) * 2 ** (t - 1) * t ** t)

    # Regime 3, odd s in [3, t]
    for s in range(3, t + 1, 2):
        # (A.10) Delta-tilde mean and variance
        tail = Fr(16, 15) * p87(s)
        quad = 4 * Fr(16, 15) ** 2 * p87(2 * s) * Fr(1, 8) ** (s - 1)
        L.add(f"A.10 R3 Delta[s={s}]", Q1, (tail + quad) * C(t, s))
        # (A.11) k = 0: tuples with a coordinate in P_{I_1}(z)
        if s < t:
            L.add(f"A.11 R3 k=0[s={s}]", Q1, e(s) * s * t * t * (t + 1) ** (s - 2))
        else:
            L.add(f"A.11 R3 k=0[s={s}]", Q1, e(s) * s * t * (t + 1) ** (s - 2))
        # (A.12) Case I
        for k in range(1, s + 1):
            base = e(s) * 2 * p87(s) * C(s, k) * bell(k) * t ** k * (t + 1) ** (s - k)
            if s < t:
                L.add(f"A.12 R3 CaseI[s={s},k={k}]", Q1, base * t ** k * C(t, s))
            else:
                L.add(f"A.12 R3 CaseI[s={s},k={k}]", Q1, base * Fr(t - k, t))
                L.add(f"A.12 R3 CaseI[s={s},k={k}]", Q2, base * Fr(k, t))
        # (A.13) Case IIa
        L.add(f"A.13 R3 CaseIIa[s={s}]", Q3C, e(s) * Fr(math.factorial(s), 2))
        # (A.14)-(A.17) Case IIb
        for ss in range(2, s):
            MA = C(t, ss)
            for k in range(ss, s + 1):
                mlo = 1 if k < s else 2
                for m in range(mlo, k - ss + 2):
                    cnt = e(s) * C(s, k) * stirling2(k, m) * t ** k
                    if s == t:
                        val = cnt * MA ** m * ((t + 1) ** (s - k - 1) if k < s else 1)
                        a = (t - ss + m - 1) + (s - k - 1 if k < s else 0)
                        b = 2 * t - ss - 1
                        if rule_R1(t, a, b, 2):                       # (A.14)
                            L.add(f"A.14 R3 IIb s=t ->Q1[{s},{ss},{k},{m}]", Q1, val)
                        elif rule_R2(a, b):                           # (A.15)
                            L.add(f"A.15 R3 IIb s=t ->Q3[{s},{ss},{k},{m}]", Q3C, val)
                        else:                                         # (A.16), Young
                            assert (t, ss, k, m, a, b) == (3, 2, 3, 2, 2, 3)
                            L.add(f"A.16 R3 IIb Young[{s},{ss},{k},{m}]", Q1, val * Fr(2, 3))
                            L.add(f"A.16 R3 IIb Young[{s},{ss},{k},{m}]", Q2, val * Fr(1, 3))
                    elif k < s:                                       # (A.17a)
                        a, b = t + m - k - 1, t - 1
                        assert rule_R3(a, b)
                        val = cnt * (t + 1) ** (s - k - 1) * t ** m * C(t, s)
                        L.add(f"A.17a R3 IIb s<t k<s[{s},{ss},{k},{m}]", Q3P, val)
                    else:                                             # (A.17b), k = s, two pair classes
                        val = cnt * MA ** m * C(t, s)
                        # class (B not subset A), worst u = t - ss + 1; q_pi-exponent u + m - 1
                        a1, b1 = (t - ss + 1) + m - 1, (t - ss + 1) + s - 1
                        # class (B subset A); q_pi-exponent t - ss + m, q_c^1
                        a2, b2 = t - ss + m, t - ss + s - 1
                        if a1 >= t:
                            assert rule_R1(t, a1, b1, 2)
                            L.add(f"A.17b R3 IIb s<t k=s notsub->Q1[{s},{ss},{m}]", Q1, val)
                        else:
                            assert m <= s - 2            # (R2) for every u >= t - ss + 1
                            L.add(f"A.17b R3 IIb s<t k=s notsub->Q3[{s},{ss},{m}]", Q3C, val)
                        if a2 >= t:
                            assert rule_R1(t, a2, b2, 1)
                            L.add(f"A.17b R3 IIb s<t k=s sub->Q1[{s},{ss},{m}]", Q1, val)
                        else:
                            assert rule_R3(a2, b2)
                            L.add(f"A.17b R3 IIb s<t k=s sub->Q3[{s},{ss},{m}]", Q3P, val)

    c1, c2 = L.total(Q1), L.total(Q2)
    c3_uncapped = L.total(Q3P) + L.total(Q3C)
    c3 = max(c3_uncapped, Fr(64 * t ** 4))                            # (A.18)
    return L, {"C1": c1, "C2": c2, "C3": c3, "C3_uncapped": c3_uncapped}


# ---------------------------------------------------------------------------
# A'.1-A'.9: t independent permutations, Theorem 3(3)
# ---------------------------------------------------------------------------

def t_perm(t: int) -> tuple[Ledger, dict]:
    assert t >= 3
    L = Ledger()
    e = lambda s: 2 * p87(s)                   # e'(s) = 2 (8/7)^s
    ct2 = C(t, 2)
    exact_coll = Fr(15, 7) * t + Fr(8, 7) * t * (t - 1)
    assert exact_coll == Fr(8, 7) * t * t + t <= 2 * t * t
    L.add("A'.1 Pr(B0)+2x(bad-1out)+2x(bad-1coll)", Q1, Fr(1 + 2 * t + 4 * t * t))
    L.add("A'.2 R1 v^2", Q1, Fr(8, 3) * (t + 1) ** 2 * ct2)
    for s in range(4, t + 1, 2):
        if s < t:
            L.add(f"A'.3 R2 even s<t[s={s}]", Q1, e(s) * C(t, s) * t ** (2 * s))
        else:
            L.add(f"A'.3 R2 even s=t[s={s}]", Q1, e(t) * 2 ** (t - 1))
            L.add(f"A'.3 R2 even s=t[s={s}]", Q2, e(t) * 2 ** (t - 1))
    for s in range(3, t + 1, 2):
        L.add(f"A'.4 R3 Delta[s={s}]", Q1,
              (p87(s) + 4 * p87(2 * s) * Fr(1, 8) ** (s - 1)) * C(t, s))
        L.add(f"A'.5 R3 k=0[s={s}]", Q1,
              e(s) * s * t * (t if s < t else 1) * (t + 1) ** (s - 2))
        for k in range(1, s + 1):
            base = e(s) * 2 * p87(s) * C(s, k) * bell(k) * (t + 1) ** (s - k)
            if s < t:
                L.add(f"A'.6 R3 CaseI[s={s},k={k}]", Q1, base * t ** k * C(t, s))
            else:
                L.add(f"A'.6 R3 CaseI[s={s},k={k}]", Q1, base * Fr(t - k, t))
                L.add(f"A'.6 R3 CaseI[s={s},k={k}]", Q2, base * Fr(k, t))
        L.add(f"A'.7 R3 CaseIIa[s={s}]", Q3C, e(s) / 2)
        for ss in range(2, s):
            MA = C(t, ss)
            for k in range(ss, s + 1):
                for m in range(1 if k < s else 2, k - ss + 2):
                    cnt = e(s) * C(s, k) * stirling2(k, m)           # no t^k: branch-determined element
                    if s == t:
                        val = cnt * MA ** m * ((t + 1) ** (s - k - 1) if k < s else 1)
                        a = (t - ss + m - 1) + (s - k - 1 if k < s else 0)
                        b = 2 * t - ss - 1
                        if rule_R1(t, a, b, 2):
                            L.add(f"A'.8 IIb s=t ->Q1[{s},{ss},{k},{m}]", Q1, val)
                        elif rule_R2(a, b):
                            L.add(f"A'.8 IIb s=t ->Q3[{s},{ss},{k},{m}]", Q3C, val)
                        else:
                            assert (t, ss, k, m) == (3, 2, 3, 2)
                            L.add(f"A'.8 IIb Young[{s},{ss},{k},{m}]", Q1, val * Fr(2, 3))
                            L.add(f"A'.8 IIb Young[{s},{ss},{k},{m}]", Q2, val * Fr(1, 3))
                    elif k < s:
                        assert rule_R3(t + m - k - 1, t - 1)
                        L.add(f"A'.9 IIb s<t k<s[{s},{ss},{k},{m}]", Q3P,
                              cnt * (t + 1) ** (s - k - 1) * t ** m * C(t, s))
                    else:
                        val = cnt * MA ** m * C(t, s)
                        L.add(f"A'.9 IIb s<t k=s notsub[{s},{ss},{m}]",
                              Q1 if t - ss + m >= t else Q3C, val)
                        L.add(f"A'.9 IIb s<t k=s sub[{s},{ss},{m}]",
                              Q1 if t - ss + m >= t else Q3P, val)
    c3 = L.total(Q3P) + L.total(Q3C)
    return L, {"C1": L.total(Q1), "C2": L.total(Q2), "C3": c3}


# ---------------------------------------------------------------------------
# Informational only: single-charge variant of (A.17b) (each (A,B) pair charged once).
# Not used for Table 5; shows the size of the factor-2 slack.
# ---------------------------------------------------------------------------

def single_charge_delta(t: int, tperm: bool) -> dict:
    """Return the amount by which (A.17b)/(A'.9, k=s) could be lowered per order."""
    e = (lambda s: 2 * p87(s)) if tperm else (lambda s: Fr(32, 15) * p87(s))
    saved = {Q1: Fr(0), Q3C: Fr(0), Q3P: Fr(0)}
    charged = {Q1: Fr(0), Q3C: Fr(0), Q3P: Fr(0)}
    for s in range(3, t, 2):
        for ss in range(2, s):
            dA, dB, MA, MB = t - ss, t - s, C(t, ss), C(t, s)
            for m in range(2, s - ss + 2):
                unit = e(s) * stirling2(s, m) * (1 if tperm else t ** s) * MA ** (m - 1)
                # pairs with B subset A, per A: C(dA, dB)
                o_sub = Q1 if t - ss + m >= t else Q3P
                charged[o_sub] += unit * MA * C(dA, dB)
                for u in range(dA + 1, min(t, dA + dB) + 1):
                    n_u = C(dA, dB - (u - dA)) * C(t - dA, u - dA)
                    o_u = Q1 if u + m - 1 >= t else Q3C
                    charged[o_u] += unit * MA * n_u
                # the ledger charges unit*MA*MB to each of two classes
                full = unit * MA * MB
                saved[Q1 if t - ss + m >= t else Q3C] += full
                saved[Q1 if t - ss + m >= t else Q3P] += full
    return {o: saved[o] - charged[o] for o in saved}


def ceil(x: Fr) -> int:
    return -((-x.numerator) // x.denominator)


TABLE5 = {
    3: (3715, 3883, 5184, 691, 357, 29),
    4: (1294783, 7454, 16384, 43019, 28, 145),
    5: (1735629236, 9279848, 387970079, 7708510, 68665, 143557),
}


def main() -> None:
    here = Path(__file__).resolve().parent
    verify = here
    sys.path.insert(0, str(verify))
    import micro_test                      # comparison only
    import verify_independent              # comparison only

    for t in (3, 4, 5):
        L1, r1 = single_perm(t)
        L3, r3 = t_perm(t)
        print(f"=== t = {t} ===")
        print("Theorem 3(1) term ledger (label, order, exact value):")
        for (lab, o), v in sorted(L1.by_label().items()):
            print(f"  {lab:<60s} {o:<11s} {v}")
        print(f"  C1 = {r1['C1']}  (ceil {ceil(r1['C1'])})")
        print(f"  C2 = {r1['C2']}  (ceil {ceil(r1['C2'])})")
        print(f"  C3 uncapped = {r1['C3_uncapped']}  (ceil {ceil(r1['C3_uncapped'])}); 64 t^4 = {64 * t ** 4}")
        print(f"  C3 = {r1['C3']}  (ceil {ceil(r1['C3'])})")
        print("Theorem 3(3) term ledger:")
        for (lab, o), v in sorted(L3.by_label().items()):
            print(f"  {lab:<60s} {o:<11s} {v}")
        print(f"  C1' = {r3['C1']}  (ceil {ceil(r3['C1'])})")
        print(f"  C2' = {r3['C2']}  (ceil {ceil(r3['C2'])})")
        print(f"  C3' = {r3['C3']}  (ceil {ceil(r3['C3'])})")

        mine = (ceil(r1["C1"]), ceil(r1["C2"]), ceil(r1["C3"]),
                ceil(r3["C1"]), ceil(r3["C2"]), ceil(r3["C3"]))
        assert mine == TABLE5[t], (t, mine, TABLE5[t])

        for name, fn in (("micro_test.theorem3_constants_method_a", micro_test.theorem3_constants_method_a),
                         ("verify_independent.constants_independent_b", verify_independent.constants_independent_b)):
            p1, p3 = fn(t)
            assert Fr(p1["C1_exact"]) == r1["C1"] and Fr(p1["C2_exact"]) == r1["C2"] and Fr(p1["C3_exact"]) == r1["C3"], name
            assert Fr(p3["C1_prime_exact"]) == r3["C1"] and Fr(p3["C2_prime_exact"]) == r3["C2"] \
                and Fr(p3["C3_prime_exact"]) == r3["C3"], name
            print(f"  exact equality with {name}: OK")

        for tperm in (False, True):
            d = single_charge_delta(t, tperm)
            tag = "C'" if tperm else "C"
            if any(d.values()):
                print(f"  [info] single-charge (A.17b) would lower {tag}_1 by {d[Q1]}, {tag}_3 by {d[Q3C] + d[Q3P]}")
        print(f"  Table 5 row t={t}: {mine} == {TABLE5[t]}  OK")
    print("RECOMPUTE_OK: all 18 Table 5 integers and all 18 exact values reproduced from Appendix A formulas")


if __name__ == "__main__":
    main()
