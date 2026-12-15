#!/usr/bin/env python3
"""Supplementary exact checks for the 7-dimensional part of the note.

Single implementation (not duplicated in C++), standard library only, integers and
fractions only.  It checks statements that the two main verifiers do not check:

  S1  6D calibration: the edge filter and the neighbour filter of Garber
      (arXiv:2611.28562, Lemmas 6.1 and 6.2 of Section "Possible types of neighbors")
      give 17822 edges and 23 facet types, as in his paper.
  S2  7D: the same filters with the threshold det > 2^8 11^6 / 15^7 give the norm
      bound 64, the number of candidate edges, and exactly the 214 facet types of
      data/f4_7d_step2_facet_screen_certs.json (191 rejected + 23 not rejected).
  S3  7D volume bound: a Delaunay simplex has normalized volume at most 2.
  S4  The 2520 simplices of the dual certificate for Q_7^c have empty circumspheres,
      so they are Delaunay simplices of Q_7^c.
  S5  The 650 simplices of the witness satisfy condition (a) of Garber's Definition of a
      configuration: no edge in the trivial parity class, and every parity class is
      represented by at most one edge up to sign.
  S6  Each of the 650 simplices of the witness has an empty circumsphere with respect
      to the witness form Q_w (no lattice point inside, only its 8 vertices on it), so
      each is a Delaunay simplex of Q_w.
"""
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
sys.path.insert(0, str(HERE))
import verifier_v1_py as V1  # exact Fincke-Pohst enumeration and linear algebra


def f_inertia(x: Fraction, d: int) -> Fraction:
    """x * ((d+1-x)/(d-1))^(d-1): AM-GM upper bound for det of the inertia matrix
    with smallest eigenvalue x and trace at most d+1."""
    return x * ((d + 1 - x) / (d - 1)) ** (d - 1)


def norm_bound(d: int, det_lower: Fraction) -> int:
    """Largest integer B such that (sum x)^2 + sum x^2 <= B is forced for edges.
    For a unimodular Delaunay simplex, f(lambda) >= det Q/(d+1) > det_lower/(d+1), f is
    increasing on [0,(d+1)/d], so lambda > r whenever f(r) <= det_lower/(d+1).  Then the
    edge norm is < 4/r.  We take r = 4/(B+1) for the smallest B that works."""
    B = 1
    while True:
        r = Fraction(4, B + 1)
        if r <= Fraction(d + 1, d) and f_inertia(r, d) <= det_lower / (d + 1):
            return B
        B += 1


def edges_up_to_sign(d: int, B: int):
    """Integer vectors x with (sum x)^2 + sum x^2 <= B, not all even, and, if x is in the
    parity class of an edge of the standard simplex, equal to that edge up to sign.
    Returned as a set containing both signs."""
    out = set()
    x = [0] * d

    def rec(i, s, s2):
        if i == d:
            if s * s + s2 > B:
                return
            par = [v & 1 for v in x]
            w = sum(par)
            if w == 0:
                return
            if w == 1 and s2 != 1:
                return
            if w == 2 and not (s2 == 2 and s == 0):
                return
            out.add(tuple(x))
            return
        m = 0
        while m * m + s2 <= B:
            m += 1
        for v in range(-m + 1, m):
            x[i] = v
            rec(i + 1, s + v, s2 + v * v)
        x[i] = 0

    rec(0, 0, 0)
    return out


def facet_types(d: int, B: int, E: set):
    """Sorted integer vectors x with sum 2 such that x - e_i is in E for every i."""
    types = set()
    x = [0] * d

    def rec(i, s, s2, hi):
        # non-increasing coordinates; |x - e_i|^2 + 1 <= B  =>  s2 <= B + 2*max - 2
        if i == d:
            if s != 2:
                return
            for k in range(d):
                y = list(x)
                y[k] -= 1
                if tuple(y) not in E:
                    return
            types.add(tuple(x))
            return
        for v in range(hi, -B - 1, -1):
            if s2 + v * v > B + 2 * abs(x[0] if i else v) + 2:
                if v < 0:
                    break
                continue
            x[i] = v
            rec(i + 1, s + v, s2 + v * v, v)
        x[i] = 0

    rec(0, 0, 0, B)
    return types


def main():
    # ---- S1: 6D calibration against Garber ----
    # Garber uses det Q > 4.395397 and obtains lambda > 0.128040, norm bound 31.
    B6 = norm_bound(6, Fraction(4395397, 1000000))
    E6 = edges_up_to_sign(6, B6)
    T6 = facet_types(6, B6, E6)
    assert B6 == 31, B6
    assert len(E6) == 2 * 17822, len(E6)
    assert len(T6) == 23, len(T6)
    print(f"[PASS] S1 6D calibration: norm bound {B6}, {len(E6)//2} edges up to sign, {len(T6)} facet types (Garber: 31, 17822, 23)")

    # ---- S2: 7D ----
    thr = Fraction(2 ** 8 * 11 ** 6, 15 ** 7)
    B7 = norm_bound(7, thr)
    assert B7 == 64, B7
    # strict version used in the paper: f(4/65) < thr/8, hence lambda > 4/65 and norm < 65
    assert f_inertia(Fraction(4, 65), 7) < thr / 8
    # the analogue of Garber's bound for normalized volume 2 only gives lambda > 0.2962 (4/lambda > 13.4)
    assert f_inertia(Fraction(2962, 10000), 7) < thr / 2 < f_inertia(Fraction(2963, 10000), 7)
    E7 = edges_up_to_sign(7, B7)
    T7 = facet_types(7, B7, E7)
    screen = json.loads((DATA / "f4_7d_step2_facet_screen_certs.json").read_text())
    rej = {tuple(sorted(e["facet_type"], reverse=True)) for e in screen["rejected_certificates_7d"]}
    acc = {tuple(sorted(e["facet_type"], reverse=True)) for e in screen["accepted_types_7d"]}
    assert len(rej) == 191 and len(acc) == 23 and not (rej & acc)
    assert len(E7) // 2 == int(screen["num_candidate_edges_7d"]), len(E7) // 2
    assert T7 == rej | acc, (len(T7), len(T7 - (rej | acc)), len((rej | acc) - T7))
    print(f"[PASS] S2 7D: norm bound {B7}, {len(E7)//2} edges up to sign, {len(T7)} facet types = 191 rejected + 23 not rejected in the certificate file")

    # ---- S3: 7D volume bound V^2 <= 8 (8/7)^7 / det Q < 9 ----
    v2 = Fraction(8) * Fraction(8, 7) ** 7 / thr
    assert v2 < 9
    print(f"[PASS] S3 7D volume bound: V^2 <= {float(v2):.6f} < 9, so V <= 2")

    # ---- S4: the 2520 simplices are Delaunay simplices of Q_7^c ----
    q = json.loads((DATA / "f4_L7c_Q7c_orbit_cert.json").read_text())
    Qi = [[int(a) for a in r] for r in q["G_num"]]
    G = [[Fraction(a) for a in r] for r in Qi]
    fp = V1.ExactFinckePohstRat(G)
    simps = q["secondary_cone_exact_dual"]["deep_simplices_all"]
    assert len(simps) == 2520
    R2 = Fraction(15, 2)
    for S in simps:
        vs = [tuple(int(a) for a in v) for v in S]
        c, r2 = V1.exact_simplex_circumcenter_y(Qi, 1, 1, vs)
        assert r2 == R2
        pts = fp.enumerate_shifted(list(c), R2, strict=False)
        on = set()
        for z, d2 in pts:
            assert d2 >= R2, "lattice point strictly inside a circumsphere"
            on.add(tuple(z))
        assert on == set(vs), "circumsphere contains further lattice points"
    print("[PASS] S4 all 2520 simplices of the dual certificate are Delaunay simplices of Q_7^c (empty circumspheres, R^2 = 15/2)")

    # ---- S5: parity condition (a) for the 650-simplex witness ----
    w = json.loads((DATA / "f4_7d_650simplex_6type_witness.json").read_text())
    classes = {}
    for S in w["simplices_z"]:
        vs = [tuple(int(a) for a in v) for v in S]
        for a, b in combinations(vs, 2):
            e = tuple(b[i] - a[i] for i in range(7))
            ne = tuple(-t for t in e)
            e = max(e, ne)
            par = tuple(t & 1 for t in e)
            assert any(par), "edge in the trivial parity class"
            classes.setdefault(par, set()).add(e)
    bad = {p: es for p, es in classes.items() if len(es) > 1}
    assert not bad, f"{len(bad)} parity classes with more than one edge"
    print(f"[PASS] S5 witness parity condition: {len(classes)} parity classes, one edge each up to sign")

    # ---- S6: the 650 simplices are Delaunay simplices of the witness form Q_w ----
    Qw = [[int(a) for a in r] for r in w["Q_witness_num"]]
    den = int(w["Q_witness_den"])
    Gw = [[Fraction(a, den) for a in r] for r in Qw]
    fpw = V1.ExactFinckePohstRat(Gw)
    r2max = Fraction(0)
    for S in w["simplices_z"]:
        vs = [tuple(int(a) for a in v) for v in S]
        c, r2 = V1.exact_simplex_circumcenter_y(Qw, den, 1, vs)
        assert r2 <= 1, "witness simplex with circumradius above 1"
        r2max = max(r2max, r2)
        on = set()
        for z, d2 in fpw.enumerate_shifted(list(c), r2, strict=False):
            assert d2 >= r2, "lattice point strictly inside a witness circumsphere"
            on.add(tuple(z))
        assert on == set(vs), "witness circumsphere contains further lattice points"
    print(f"[PASS] S6 all 650 witness simplices are Delaunay simplices of Q_w (empty circumspheres, largest R^2 = {float(r2max):.6f} <= 1)")
    print("ALL SUPPLEMENTARY CHECKS PASSED")


if __name__ == "__main__":
    main()
