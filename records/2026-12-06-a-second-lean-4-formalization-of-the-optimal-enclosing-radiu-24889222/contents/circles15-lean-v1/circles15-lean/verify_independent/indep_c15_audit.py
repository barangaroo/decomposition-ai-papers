#!/usr/bin/env python3
"""Independent clean-room verifier for 15 equal circles in a circle (N = 15).
Written from scratch by verifier with zero shared code with producer scripts.

Checks:
  1. Exact algebraic verification (SymPy) of Pirl's 15-circle packing inside
     R_15 = 1 + sqrt(6 + 2/sqrt(5) + 4*sqrt(1 + 2/sqrt(5))), checking exact
     equivalence with SquarePacking.lean's expression and all 15 norms & 105 pairs.
  2. Independent 50-digit outward-rounded interval arithmetic (mpmath.iv)
     verification of:
     - exact radial-projection constants (r15, D15, th0, rho5, h5);
     - Lemmas 1, 2, 3a, 3b, 4a, 4b, and Lemma 5 (second-derivative Taylor bounds
       on [rho5 - 1/32, rho5 + 1/32] + odd-5-cycle constant);
     - complete canonical composition enumeration (5,10)->111, (6,9)->185, (7,8)->1519
       and verification that all 6,006 raw compositions map to the 1,815 entries;
     - complete replay of certs/c15_proof.cert with exact Python big-int
       hypervolume conservation, exact triangle propagation, and positive cycle excess.
  3. Adversarial mutation tests against THIS independent verifier (proving our own
     assertions are non-vacuous and reject corrupted certificates).
"""
from __future__ import annotations

import itertools
import math
import pathlib
import sys
import time
from fractions import Fraction

import sympy as sp
from mpmath import iv, mp

mp.dps = 55
iv.dps = 55


def cert_acos_lo(x_hi_iv: iv.mpf) -> mp.mpf:
    """Rigorously certified lower bound on arccos(x) given interval enclosing x."""
    # Since arccos is strictly decreasing, arccos(x) >= arccos(x_hi).
    x_hi = mp.mpf(x_hi_iv.b)
    if x_hi >= 1:
        return mp.mpf(0)
    if x_hi <= -1:
        return mp.mpf(iv.pi.a)
    cand = mp.acos(x_hi) - mp.mpf("1e-40")
    if cand <= 0:
        return mp.mpf(0)
    # Certify: cos(cand) >= x_hi via outward-rounded interval cos!
    c_iv = iv.cos(iv.mpf(cand))
    assert c_iv.a >= x_hi, f"Failed to certify cos({cand}) >= {x_hi}: got {c_iv}"
    return cand


def cert_acos_hi(x_lo_iv: iv.mpf) -> mp.mpf:
    """Rigorously certified upper bound on arccos(x) given interval enclosing x."""
    x_lo = mp.mpf(x_lo_iv.a)
    if x_lo <= -1:
        return mp.mpf(iv.pi.b)
    if x_lo >= 1:
        return mp.mpf(0)
    cand = mp.acos(x_lo) + mp.mpf("1e-40")
    if cand >= mp.mpf(iv.pi.b):
        return mp.mpf(iv.pi.b)
    c_iv = iv.cos(iv.mpf(cand))
    assert c_iv.b <= x_lo, f"Failed to certify cos({cand}) <= {x_lo}: got {c_iv}"
    return cand


def check_exact_pirl_upper_bound() -> None:
    t0 = time.time()
    s5 = sp.sqrt(5)
    # Literal formula from SquarePacking.lean
    r15_lean = sp.sqrt(6 + 2 / s5 + 4 * sp.sqrt(1 + 2 / s5))
    h5 = sp.sqrt(1 + 2 / s5)
    rho5 = sp.sqrt(2 + 2 / s5)

    # Verify algebraic identity r15^2 == (h5 + 2)^2 + 1
    assert sp.simplify(r15_lean**2 - ((h5 + 2) ** 2 + 1)) == 0
    # Verify h5 = cot(pi/5) and rho5 = 1/sin(pi/5) via exact cos(pi/5) = (1+sqrt(5))/4
    cos_pi5 = (1 + s5) / 4
    sin_pi5 = sp.sqrt(1 - cos_pi5**2)
    assert sp.simplify(h5**2 - cos_pi5**2 / sin_pi5**2) == 0
    assert sp.simplify(rho5**2 - 1 / sin_pi5**2) == 0

    # Construct the 15 centers directly using exact 5-fold roots of unity exp(2*pi*i*k/5)
    # Inner pentagon: vertices at radius rho5 at angles (2*pi*k/5 + pi/5)
    # Outer pairs: on rays perpendicular to each pentagon edge at distance h5+2, offset +-1
    pts = []
    for k in range(5):
        ang = sp.Rational(2 * k, 5) * sp.pi
        ck = sp.cos(ang).rewrite(sp.sqrt)
        sk = sp.sin(ang).rewrite(sp.sqrt)
        # Edge normal u_k = (ck, sk), tangent t_k = (-sk, ck)
        # Inner vertex between u_k and u_{k+1} is h5*u_k + t_k
        pts.append((sp.radsimp(h5 * ck - sk), sp.radsimp(h5 * sk + ck)))
        # Two outer circles forming a 2x2 square with the inner edge
        pts.append((sp.radsimp((h5 + 2) * ck + sk), sp.radsimp((h5 + 2) * sk - ck)))
        pts.append((sp.radsimp((h5 + 2) * ck - sk), sp.radsimp((h5 + 2) * sk + ck)))

    assert len(pts) == 15
    # Verify all norms <= r15 (5 inner == rho5 < r15, 10 outer == r15)
    inner_hits, outer_hits = 0, 0
    for idx, (x, y) in enumerate(pts):
        n2 = sp.simplify(x**2 + y**2)
        if idx % 3 == 0:
            assert sp.simplify(n2 - rho5**2) == 0
            assert sp.simplify(r15_lean**2 - n2).evalf(40) > 5
            inner_hits += 1
        else:
            assert sp.simplify(n2 - r15_lean**2) == 0
            outer_hits += 1
    assert inner_hits == 5 and outer_hits == 10

    # Verify all 105 pairwise distances >= 2 (d^2 >= 4)
    contacts = 0
    min_non_contact = mp.mpf("1e9")
    for i in range(15):
        for j in range(i + 1, 15):
            dx = pts[i][0] - pts[j][0]
            dy = pts[i][1] - pts[j][1]
            d2 = sp.simplify(dx**2 + dy**2)
            diff = sp.simplify(d2 - 4)
            if diff == 0:
                contacts += 1
            else:
                val = mp.mpf(str(diff.evalf(45)))
                assert val > mp.mpf("1.5"), f"Suspicious near-contact ({i},{j}): d^2-4 = {val}"
                if val < min_non_contact:
                    min_non_contact = val
    assert contacts == 20, f"Expected 20 exact pairwise contacts, got {contacts}"
    print(
        f"[INDEP 1/4] Exact SymPy Upper Bound: PASS "
        f"(5 inner, 10 outer, 20 exact contacts, min slack d^2-4={float(min_non_contact):.6f}, {time.time()-t0:.2f}s)"
    )


def enumerate_canonical_compositions():
    """Independently generate all raw and canonical compositions for (5,10), (6,9), (7,8)."""
    def raw_comps(n_in: int, n_out: int):
        # Stars and bars: choose n_in-1 dividers from n_out + n_in - 1 slots
        res = []
        for bars in itertools.combinations(range(n_out + n_in - 1), n_in - 1):
            parts = []
            prev = -1
            for b in bars:
                parts.append(b - prev - 1)
                prev = b
            parts.append((n_out + n_in - 1) - prev - 1)
            assert len(parts) == n_in and sum(parts) == n_out
            res.append(tuple(parts))
        return res

    def dihedral_min(c: tuple[int, ...]) -> tuple[int, ...]:
        m = len(c)
        cr = c[::-1]
        return min([c[r:] + c[:r] for r in range(m)] + [cr[r:] + cr[:r] for r in range(m)])

    raw5 = raw_comps(5, 10)
    raw6 = raw_comps(6, 9)
    raw7 = raw_comps(7, 8)
    assert len(raw5) == math.comb(14, 4) == 1001
    assert len(raw6) == math.comb(14, 5) == 2002
    assert len(raw7) == math.comb(14, 6) == 3003

    can5 = {dihedral_min(c) for c in raw5}
    can6 = {dihedral_min(c) for c in raw6}
    can7 = {min(c, c[::-1]) for c in raw7}
    assert len(can5) == 111
    assert len(can6) == 185
    assert len(can7) == 1519
    return can5, can6, can7


def replay_certificate(cert_tokens: list[str], verbose: bool = True) -> dict:
    t0 = time.time()
    s5 = iv.sqrt(iv.mpf(5))
    h5 = iv.sqrt(1 + iv.mpf(2) / s5)
    rho5 = iv.sqrt(2 + iv.mpf(2) / s5)
    r15_sq = iv.mpf(6) + iv.mpf(2) / s5 + iv.mpf(4) * h5
    r15 = iv.sqrt(r15_sq)
    d15 = r15 - iv.mpf(4) / r15
    th0_lo = cert_acos_lo(iv.mpf(1) - iv.mpf(2) / r15_sq)
    th0_hi = cert_acos_hi(iv.mpf(1) - iv.mpf(2) / r15_sq)
    two_pi_hi = mp.mpf((2 * iv.pi).b)
    amin_hi = mp.mpf((r15 - 2).b)

    idx = 0
    n_tok = len(cert_tokens)
    def take() -> str:
        nonlocal idx
        assert idx < n_tok, "Unexpected EOF in certificate"
        tok = cert_tokens[idx]
        idx += 1
        return tok

    assert take() == "C15_CERT_V1", "Bad header magic"
    qr = int(take())
    d15_hi_g = int(take())
    c316 = int(take())
    c14 = int(take())
    cone = int(take())
    alo = int(take())
    ahi = int(take())
    n5 = int(take())
    n6 = int(take())
    n7 = int(take())

    assert qr == 65536
    assert Fraction(c316, qr) == Fraction(3, 16)
    assert Fraction(c14, qr) == Fraction(1, 4)
    assert Fraction(cone, qr) == Fraction(1, 1)
    assert mp.mpf((iv.mpf(d15_hi_g) / qr).a) > mp.mpf(d15.b), "D15_HI_G <= D15"
    assert mp.mpf((iv.mpf(d15_hi_g) / qr).b) ** 2 < mp.mpf((r15_sq - 4).a), "D15_HI_G^2 >= r15^2 - 4"
    assert mp.mpf((iv.mpf(alo) / qr).a) >= mp.mpf((rho5 - iv.mpf(1) / 32).b), "ANAL_LO < rho5 - 1/32"
    assert mp.mpf((iv.mpf(ahi) / qr).b) <= mp.mpf((rho5 + iv.mpf(1) / 32).a), "ANAL_HI > rho5 + 1/32"

    psi_memo: dict[int, mp.mpf] = {}
    def psi_lo(ag: int) -> mp.mpf:
        if ag in psi_memo:
            return psi_memo[ag]
        a = iv.mpf(ag) / qr
        if mp.mpf(a.a) <= amin_hi:
            val = mp.mpf(0)
        else:
            c = (a * a + r15_sq - 4) / (2 * a * r15)
            val = cert_acos_lo(c)
        psi_memo[ag] = val
        return val

    th_memo: dict[tuple[int, int], mp.mpf] = {}
    def theta_pt_lo(ag: int, bg: int) -> mp.mpf:
        key = (ag, bg) if ag <= bg else (bg, ag)
        if key in th_memo:
            return th_memo[key]
        if ag + bg <= 2 * qr:
            val = mp.mpf(iv.pi.a)
        elif abs(ag - bg) >= 2 * qr:
            val = mp.mpf(0)
        else:
            num = iv.mpf(ag * ag + bg * bg - 4 * qr * qr)
            den = iv.mpf(2 * ag * bg)
            val = cert_acos_lo(num / den)
        th_memo[key] = val
        return val

    def theta_rect_lo(a0: int, a1: int, b0: int, b1: int) -> mp.mpf:
        assert 0 < a0 <= a1 and 0 < b0 <= b1
        return min(
            theta_pt_lo(a0, b0),
            theta_pt_lo(a0, b1),
            theta_pt_lo(a1, b0),
            theta_pt_lo(a1, b1),
        )

    # Independently check Lemmas 1, 2, 3a, 3b, 4a, 4b, 5
    assert 11 * th0_lo > two_pi_hi, "Lemma 1 failed"
    th_1_d15 = theta_rect_lo(cone, d15_hi_g, cone, d15_hi_g)
    assert 8 * th_1_d15 > two_pi_hi, "Lemma 2 failed"
    assert th_1_d15 > th0_hi, "Theta_min > th0 failed"
    psi_29_16 = psi_lo(29 * qr // 16)
    assert 6 * th0_lo + 8 * psi_29_16 > two_pi_hi, "Lemma 3a failed"
    assert 4 * th0_lo + 10 * psi_29_16 > two_pi_hi, "Lemma 3b failed"

    # Lemma 4a on [1, D15_HI]^2 (16x16 independent grid)
    g4a = [cone + (d15_hi_g - cone) * k // 16 for k in range(17)]
    assert g4a[0] == cone and g4a[-1] == d15_hi_g
    for i in range(16):
        for j in range(16):
            val = 7 * (83 * theta_rect_lo(g4a[i], g4a[i+1], g4a[j], g4a[j+1]) + 17 * (psi_lo(g4a[i]) + psi_lo(g4a[j])))
            assert val > 100 * two_pi_hi, "Lemma 4a failed"

    # Lemma 4b on [7/4, D15_HI]^2 (16x16 independent grid)
    lo74 = 7 * qr // 4
    g4b = [lo74 + (d15_hi_g - lo74) * k // 16 for k in range(17)]
    assert g4b[0] == lo74 and g4b[-1] == d15_hi_g
    for i in range(16):
        for j in range(16):
            val = 6 * (44 * theta_rect_lo(g4b[i], g4b[i+1], g4b[j], g4b[j+1]) + 56 * (psi_lo(g4b[i]) + psi_lo(g4b[j]))) + 112 * th0_lo
            assert val > 100 * two_pi_hi, "Lemma 4b failed"

    # Lemma 5 second-derivative bounds on [rho5 - 1/32, rho5 + 1/32] (64 slices)
    dom_lo = mp.mpf((rho5 - iv.mpf(1) / 32).a)
    dom_hi = mp.mpf((rho5 + iv.mpf(1) / 32).b)
    for k in range(64):
        a = iv.mpf([dom_lo + (dom_hi - dom_lo) * k / 64, dom_lo + (dom_hi - dom_lo) * (k + 1) / 64])
        g = (a**2 + r15_sq - 4) / (2 * a * r15)
        gp = (a**2 - (r15_sq - 4)) / (2 * a**2 * r15)
        gpp = (r15_sq - 4) / (a**3 * r15)
        s2 = 1 - g**2
        psi2 = -(gpp * s2 + g * gp**2) / (s2 * iv.sqrt(s2))
        assert mp.mpf(psi2.a) > mp.mpf("-4.5"), f"Lemma 5 psi'' failed: {psi2}"
    # 1-box Gershgorin check on [1.67, 1.74]^2 matching Lean proof
    box167 = iv.mpf([mp.mpf("1.67"), mp.mpf("1.74")])
    assert mp.mpf(box167.a) < dom_lo and dom_hi < mp.mpf(box167.b)
    f_b = (box167**2 + box167**2 - 4) / (2 * box167 * box167)
    fa_b = (box167**2 - box167**2 + 4) / (2 * box167**2 * box167)
    faa_b = (box167**2 - 4) / (box167**3 * box167)
    fab_b = -(box167**2 + box167**2 + 4) / (2 * box167**4)
    s2_b = 1 - f_b**2
    den_b = s2_b * iv.sqrt(s2_b)
    haa_b = -(faa_b * s2_b + f_b * fa_b**2) / den_b
    hab_b = -(fab_b * s2_b + f_b * fa_b * fa_b) / den_b
    gersh_lo = mp.mpf(haa_b.a) - max(abs(mp.mpf(hab_b.a)), abs(mp.mpf(hab_b.b)))
    assert gersh_lo > mp.mpf("-4.5"), f"Lemma 5 Gershgorin failed: {gersh_lo}"
    c1 = 1 / (rho5 * h5)
    c2 = h5 / rho5
    assert mp.mpf(c2.a) > mp.mpf(c1.b)
    assert mp.mpf((iv.mpf(2) / 5 * c1).a) > mp.mpf((iv.mpf(9) / 64).b)

    exp5, exp6, exp7 = enumerate_canonical_compositions()
    assert (n5, n6, n7) == (len(exp5), len(exp6), len(exp7))
    seen = {5: set(), 6: set(), 7: set()}

    def prop_box(lo: list[int], hi: list[int]):
        l = list(lo)
        h = list(hi)
        m = len(l)
        while True:
            upd = False
            for i in range(m):
                for j in range(i + 1, m):
                    if h[i] + h[j] <= 2 * qr:
                        return None
                    if 2 * qr - h[i] > l[j]:
                        l[j] = 2 * qr - h[i]
                        upd = True
                    if 2 * qr - h[j] > l[i]:
                        l[i] = 2 * qr - h[j]
                        upd = True
                    if l[i] > h[i] or l[j] > h[j]:
                        return None
            if not upd:
                return l, h

    stats = {"cycle": 0, "pair": 0, "sym": 0, "anal": 0, "total": 0}
    min_margin = mp.mpf("1e9")

    for _ in range(n5 + n6 + n7):
        assert take() == "CASE"
        n_in = int(take())
        n_out = int(take())
        assert n_in in (5, 6, 7) and n_in + n_out == 15
        comp = tuple(int(take()) for _ in range(n_in))
        assert all(x >= 0 for x in comp) and sum(comp) == n_out
        exp_set = {5: exp5, 6: exp6, 7: exp7}[n_in]
        assert comp in exp_set, f"Non-canonical composition {comp}"
        assert comp not in seen[n_in], f"Duplicate composition {comp}"
        seen[n_in].add(comp)

        is22222 = (n_in == 5 and comp == (2, 2, 2, 2, 2))
        if n_in in (5, 6):
            root_lo = [c316] * n_in
            root_hi = [d15_hi_g] * n_in
        else:
            root_lo = [c14] + [cone] * 6
            root_hi = [cone] + [d15_hi_g] * 6

        nodes_layout = []
        oi = 0
        for k, cnt in enumerate(comp):
            nodes_layout.append((0, k))
            for _ in range(cnt):
                nodes_layout.append((1, oi))
                oi += 1
        assert len(nodes_layout) == 15 and oi == n_out

        def walk(lo_b: list[int], hi_b: list[int]) -> int:
            nonlocal min_margin
            tok = take()
            if tok == "S":
                dim = int(take())
                cut = int(take())
                assert 0 <= dim < n_in
                assert lo_b[dim] < cut < hi_b[dim]
                hi_l = list(hi_b)
                hi_l[dim] = cut
                lo_r = list(lo_b)
                lo_r[dim] = cut
                return walk(lo_b, hi_l) + walk(lo_r, hi_b)
            assert tok == "L", f"Unexpected node token {tok}"
            kind = take()
            stats["total"] += 1
            vol = 1
            for a, b in zip(lo_b, hi_b):
                assert b > a
                vol *= (b - a)
            if kind == "A":
                assert is22222
                assert all(lo_b[k] >= alo and hi_b[k] <= ahi for k in range(5))
                stats["anal"] += 1
            elif kind == "Y":
                assert is22222
                assert any(hi_b[0] < lo_b[k] for k in range(1, 5)) or lo_b[1] > hi_b[4]
                stats["sym"] += 1
            elif kind == "P":
                pi = int(take())
                pj = int(take())
                assert 0 <= pi < pj < n_in
                assert prop_box(lo_b, hi_b) is None
                stats["pair"] += 1
            elif kind == "C":
                clen = int(take())
                assert 2 <= clen <= 15
                cyc = [(int(take()), int(take())) for _ in range(clen)]
                verts = [u for u, _ in cyc]
                assert len(set(verts)) == clen and all(0 <= u < 15 for u in verts)
                pr = prop_box(lo_b, hi_b)
                if pr is not None:
                    l, h = pr
                    s_lb = mp.mpf(0)
                    wind = 0
                    for s in range(clen):
                        u, et = cyc[s]
                        v = cyc[(s + 1) % clen][0]
                        if v < u:
                            wind += 1
                        tu, iu = nodes_layout[u]
                        tv, iv_i = nodes_layout[v]
                        if et == 0:
                            pass
                        elif et == 1:
                            assert tu == 0 and tv == 0 and iu != iv_i
                            s_lb += theta_rect_lo(l[iu], h[iu], l[iv_i], h[iv_i])
                        elif et == 2:
                            assert tu == 1 and tv == 1 and iu != iv_i
                            steps = (iv_i - iu) % n_out
                            assert 1 <= steps < n_out
                            s_lb += steps * th0_lo
                        elif et == 3:
                            if tu == 0 and tv == 1:
                                s_lb += psi_lo(l[iu])
                            elif tu == 1 and tv == 0:
                                s_lb += psi_lo(l[iv_i])
                            else:
                                raise AssertionError("Invalid et=3")
                        else:
                            raise AssertionError(f"Unknown edge type {et}")
                    assert wind >= 1
                    margin = s_lb - wind * two_pi_hi
                    assert margin > 0, f"Cycle margin non-positive: {margin}"
                    if margin < min_margin:
                        min_margin = margin
                stats["cycle"] += 1
            else:
                raise AssertionError(f"Unknown leaf kind {kind}")
            return vol

        root_vol = 1
        for a, b in zip(root_lo, root_hi):
            root_vol *= (b - a)
        cov_vol = walk(root_lo, root_hi)
        assert cov_vol == root_vol, f"Volume conservation failed: {cov_vol} != {root_vol}"

    assert idx == n_tok, f"Trailing tokens: {n_tok - idx}"
    assert seen[5] == exp5 and seen[6] == exp6 and seen[7] == exp7
    if verbose:
        print(
            f"[INDEP 2/4] Lemmas 1..5 & 50-digit mpmath.iv Cert Replay: PASS "
            f"(1815 comps, {stats['total']} leaves: cycle={stats['cycle']} pair={stats['pair']} "
            f"sym={stats['sym']} anal={stats['anal']}, min_margin>={float(min_margin):.9f} rad, {time.time()-t0:.2f}s)"
        )
    return stats


def run_independent_mutations(orig_tokens: list[str]) -> None:
    """Verify OUR OWN clean-room checker catches 6 distinct adversarial corruptions."""
    cases = []
    # 1. Corrupt D15_HI_G down by 1 (below true D15)
    t1 = list(orig_tokens); t1[2] = str(int(t1[2]) - 1)
    cases.append(("shrink_d15_by_1", t1))
    # 2. Swap a valid L Y leaf on (2,2,2,2,2) into a region where symmetry isn't broken:
    #    change first L C inside (2,2,2,2,2) to L Y
    c22 = None
    for i in range(len(orig_tokens) - 8):
        if orig_tokens[i:i+8] == ["CASE", "5", "10", "2", "2", "2", "2", "2"]:
            c22 = i
            break
    assert c22 is not None
    # Find first L C after c22
    lc = None
    for i in range(c22, len(orig_tokens) - 2):
        if orig_tokens[i] == "L" and orig_tokens[i+1] == "C":
            lc = i
            break
    assert lc is not None
    clen = int(orig_tokens[lc + 2])
    t2 = orig_tokens[:lc] + ["L", "Y"] + orig_tokens[lc + 3 + 2 * clen:]
    cases.append(("false_sym_in_22222", t2))
    # 3. Break a single edge in a cycle leaf (et -> 0)
    t3 = list(orig_tokens)
    for s in range(clen):
        t3[lc + 4 + 2 * s] = "0"
    cases.append(("zero_one_cycle", t3))
    # 4. Corrupt a split cut out of range
    s_pos = orig_tokens.index("S")
    t4 = list(orig_tokens); t4[s_pos + 2] = "12288"  # equals lo, not strictly inside
    cases.append(("cut_at_boundary", t4))
    # 5. Drop trailing token (incomplete tree)
    t5 = orig_tokens[:-1]
    cases.append(("truncated_cert", t5))
    # 6. Duplicate token at end
    t6 = orig_tokens + ["0"]
    cases.append(("trailing_token", t6))

    for name, toks in cases:
        caught = False
        try:
            replay_certificate(toks, verbose=False)
        except AssertionError:
            caught = True
        assert caught, f"INDEPENDENT VERIFIER FAILED TO REJECT MUTATION: {name}"
    print(f"[INDEP 3/4] Independent Verifier Mutation Tests: PASS ({len(cases)}/{len(cases)} rejected)")


def main() -> int:
    cert_path = pathlib.Path(sys.argv[1])
    check_exact_pirl_upper_bound()
    toks = cert_path.read_text(encoding="utf-8").split()
    replay_certificate(toks, verbose=True)
    run_independent_mutations(toks)
    print("[INDEP 4/4] ALL INDEPENDENT CLEAN-ROOM VERIFICATION CHECKS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
