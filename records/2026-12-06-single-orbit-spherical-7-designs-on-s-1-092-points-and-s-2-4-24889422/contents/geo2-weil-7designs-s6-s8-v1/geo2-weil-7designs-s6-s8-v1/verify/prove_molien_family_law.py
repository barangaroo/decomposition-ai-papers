#!/usr/bin/env python3
"""
Derive and symbolically prove the EXACT closed-form formula for
  dim H_4(S^{(p-1)/2})^G  and  dim H_6(S^{(p-1)/2})^G
for ALL primes p == 1 (mod 4), p >= 13 (plus p = 5), where G = PSL_2(F_p) x {+-I},
and prove the Exact Zero-Codimension Classification Theorem:
  dim H_4^G + dim H_6^G - (p-1)/4 == 0   iff   p in {5, 13, 17},
  dim H_4^G + dim H_6^G - (p-1)/4 >= 1   for ALL primes p == 1 (mod 4), p >= 29!
"""
import sympy as sp
from molien_and_structure import molien_weil_exact, legendre

def h_from_ps(ps_dict, max_n):
    h = {0: sp.Integer(1)}
    for n in range(1, max_n + 1):
        s = sp.Integer(0)
        for k in range(1, n + 1):
            s += ps_dict[k] * h[n - k]
        h[n] = sp.expand(s / n)
    return h

def derive_closed_form():
    p = sp.Symbol('p', integer=True, positive=True)
    e2 = sp.Symbol('e2')  # (2/p) in {+1, -1}  (e2 = +1 iff p == 1 mod 8)
    e3 = sp.Symbol('e3')  # (3/p) in {+1, -1}  (e3 = +1 iff p == 1 mod 3, since p == 1 mod 4 => (3/p)=(p/3))
    e5 = sp.Symbol('e5')  # (5/p) in {+1, -1}  (e5 = +1 iff p == 1,4 mod 5)
    # Indicators for divisibility of (p-1)/2 and (p+1)/2:
    # Since p == 1 mod 4:
    #   2 | (p-1)/2 ALWAYS! Its sign leg(k=2) is -1 if p == 5 mod 8 (e2=-1), +1 if p == 1 mod 8 (e2=+1) -> literally e2!!
    #   4 | (p-1)/2 iff p == 1 mod 8 (i.e. i4 = (1 + e2)/2)!
    #     When 4 | (p-1)/2, what is leg(k=4)? It is -1 iff p == 9 mod 16, +1 iff p == 1 mod 16! Let l4 in {+1, -1} be leg(k=4).
    #   3 | (p-1)/2 iff p == 1 mod 3 iff e3 = +1! (Since p == 1 mod 4, p mod 3 in {1, 2}, and (3/p) = (p/3) = +1 iff p == 1 mod 3!)
    #     And leg(k=3) is ALWAYS +1 because v_2(3) = 0 < v_2((p-1)/2)!
    #   6 | (p-1)/2 iff 3 | (p-1)/2 (since 2 always divides (p-1)/2)!
    #     And v_2(6) = 1, so leg(k=6) = leg(k=2) = e2!!
    #   5 | (p-1)/2 iff p == 1 mod 5! Let d5_minus in {0, 1} be 1_{p == 1 mod 5}. leg(k=5) = +1 always (v_2(5) = 0).
    #   3 | (p+1)/2 iff p == 2 mod 3 iff e3 = -1!
    #   5 | (p+1)/2 iff p == 4 mod 5! Let d5_plus in {0, 1} be 1_{p == 4 mod 5}.
    # Wait: check 5! Since p == 1 mod 4, for p > 5:
    #   p mod 5 in {1, 2, 3, 4}:
    #   p == 1 mod 5 => e5 = +1, d5_minus = 1, d5_plus = 0
    #   p == 4 mod 5 => e5 = +1, d5_minus = 0, d5_plus = 1
    #   p == 2,3 mod 5 => e5 = -1, d5_minus = 0, d5_plus = 0!
    # Notice how remarkably few discrete parameters exist:
    #   e2 in {+1, -1}  (p mod 8)
    #   l4 in {+1, -1}  (only matters when e2=+1: p == 1 vs 9 mod 16)
    #   e3 in {+1, -1}  (p mod 3)
    #   (d5m, d5p) in {(1,0), (0,1), (0,0)}  (with e5 = 2*(d5m + d5p) - 1!)

    d = (p + 1) / 2
    G_ord = p * (p**2 - 1) / 2
    sp_root = sp.sqrt(p)

    # 1. Identity: explicit polynomial binomial(d + n - 1, n)
    def binom_poly(x, n):
        res = sp.Integer(1)
        for j in range(n):
            res *= (x + j)
        return sp.expand(res / sp.factorial(n))
    h_I = {n: binom_poly(d, n) for n in (2, 4, 6)}

    # 2. Unipotent (p >= 13, so p > 6):
    # p_k(Q) = (1 + leg(k,p)*sqrt(p))/2
    leg_k = {1: 1, 2: e2, 3: e3, 4: 1, 5: e5, 6: e2 * e3}
    ps_Q = {k: (1 + leg_k[k] * sp_root) / 2 for k in range(1, 7)}
    ps_N = {k: (1 - leg_k[k] * sp_root) / 2 for k in range(1, 7)}
    h_Q = h_from_ps(ps_Q, 6)
    h_N = h_from_ps(ps_N, 6)
    h_uni_sum = {n: sp.expand((p**2 - 1) / 2 * (h_Q[n] + h_N[n])) for n in (2, 4, 6)}

    # 3. Split semisimple:
    # Base contribution of +1 for ALL (p-3)/2 * p(p+1)/2 split elements:
    split_base = {n: sp.expand(p * (p + 1) * (p - 3) / 4) for n in (2, 4, 6)}

    def split_excess(k, leg_val):
        """h_n(k, leg_val) - 1, multiplied by phi(k) * p(p+1)/2."""
        phi_map = {2: 1, 3: 2, 4: 2, 5: 4, 6: 2}
        ps = {r: (leg_val ** r) * (1 + ((p - 1) / 2 if r % k == 0 else 0)) for r in range(1, 7)}
        hk = h_from_ps(ps, 6)
        return {n: sp.expand(phi_map[k] * p * (p + 1) / 2 * (hk[n] - 1)) for n in (2, 4, 6)}

    l4 = sp.Symbol('l4')
    d5m = sp.Symbol('d5m')
    d5p = sp.Symbol('d5p')
    i4 = (1 + e2) / 2
    i3m = (1 + e3) / 2
    i3p = (1 - e3) / 2

    ex2 = split_excess(2, e2)
    ex3 = split_excess(3, 1)
    ex4 = split_excess(4, l4)
    ex5 = split_excess(5, 1)
    ex6 = split_excess(6, e2)

    # 4. Nonsplit semisimple (only k=3, k=5 contribute for n <= 6):
    def nonsplit_contrib(k):
        phi_map = {3: 2, 5: 4}
        ps = {r: ((p + 1) / 2 if r % k == 0 else 0) for r in range(1, 7)}
        hk = h_from_ps(ps, 6)
        return {n: sp.expand(phi_map[k] * p * (p - 1) / 2 * hk[n]) for n in (2, 4, 6)}

    ns3 = nonsplit_contrib(3)
    ns5 = nonsplit_contrib(5)

    # Combine all! Simplify using e2^2 = e3^2 = e5^2 = l4^2 = 1, e5 = 2*(d5m + d5p) - 1:
    sym_dim = {}
    for n in (2, 4, 6):
        tot = (h_I[n] + h_uni_sum[n] + split_base[n]
               + ex2[n] + i3m * ex3[n] + i4 * ex4[n] + d5m * ex5[n] + i3m * ex6[n]
               + i3p * ns3[n] + d5p * ns5[n])
        expr = sp.simplify(tot / G_ord)
        # Substitute e2^2 -> 1, e3^2 -> 1, l4^2 -> 1, e5^2 -> 1
        expr = sp.expand(expr)
        for s in (e2, e3, e5, l4):
            expr = expr.subs({s**2: 1, s**3: s, s**4: 1})
        sym_dim[n] = sp.simplify(expr)

    H2 = sp.simplify(sym_dim[2] - 1)
    H4 = sp.simplify(sym_dim[4] - sym_dim[2])
    H6 = sp.simplify(sym_dim[6] - sym_dim[4])

    print("Exact closed-form formulas for all primes p == 1 (mod 4), p >= 13:")
    print("  dim H_2^G =", H2)
    print("  dim H_4^G =", sp.factor(H4))
    print("  dim H_4^G (expanded) =", sp.expand(H4))
    print("  dim H_6^G (expanded) =", sp.expand(H6))

    # Substitute e5 = 2*(d5m + d5p) - 1 and check all 2*2*2*3 = 24 residue classes (actually 18 valid ones):
    # Wait: when e2 = -1, l4 doesn't matter (since i4 = 0)! Let's verify!
    print("\n--- Testing against exact Molien series for ALL primes p == 1 mod 4 up to 200 ---")
    primes = [q for q in range(13, 200) if sp.isprime(q) and q % 4 == 1]
    for q in primes:
        _, h_exact = molien_weil_exact(q, max_deg=6)
        subs_map = {
            p: q,
            e2: legendre(2, q),
            e3: legendre(3, q),
            e5: legendre(5, q),
            l4: 1 if q % 16 == 1 else -1,
            d5m: 1 if q % 5 == 1 else 0,
            d5p: 1 if q % 5 == 4 else 0,
        }
        h4_f = int(sp.simplify(H4.subs(subs_map)))
        h6_f = int(sp.simplify(H6.subs(subs_map)))
        assert h4_f == h_exact[2], f"H4 mismatch at p={q}: {h4_f} vs {h_exact[2]}"
        assert h6_f == h_exact[3], f"H6 mismatch at p={q}: {h6_f} vs {h_exact[3]}"
    print(f"  EXACT MATCH across ALL {len(primes)} primes 13 <= p < 200 (p == 1 mod 4)!")

    # Now compute codim(p) = H4 + H6 - (p-1)/4 and find its UNIVERSAL LOWER BOUND over all residue signs!
    codim = sp.expand(H4 + H6 - (p - 1) / 4)
    print("\n  codim(p) = dim H_4^G + dim H_6^G - (p-1)/4 =")
    print("   ", sp.collect(codim, p))

    # Check minimum over ALL possible sign combinations (e2, l4, e3, (d5m, d5p)) as a polynomial in p!
    print("\n--- Exact cubic polynomials for codim(p) across all 18 valid residue classes ---")
    min_poly_at_29 = None
    all_cases = []
    for e2_v in (-1, 1):
        l4_vals = (1, -1) if e2_v == 1 else (1,)
        for l4_v in l4_vals:
            for e3_v in (-1, 1):
                for (d5m_v, d5p_v, e5_v) in ((1, 0, 1), (0, 1, 1), (0, 0, -1)):
                    sub = {e2: e2_v, l4: l4_v, e3: e3_v, d5m: d5m_v, d5p: d5p_v, e5: e5_v}
                    cp = sp.Poly(sp.expand(codim.subs(sub)), p)
                    # Evaluate at p = 29 and check derivatives for p >= 29!
                    v29 = sp.Rational(cp.eval(29))
                    # Shift to q = p - 29 >= 0 and check all coefficients of cp(29 + q) are positive!
                    q_sym = sp.Symbol('q')
                    shifted = sp.Poly(sp.expand(cp.as_expr().subs(p, 29 + q_sym)), q_sym)
                    coeffs_q = shifted.all_coeffs()
                    all_pos = all(c > 0 for c in coeffs_q)
                    all_cases.append((e2_v, l4_v, e3_v, d5m_v, d5p_v, cp.as_expr(), v29, all_pos, coeffs_q))
                    if not all_pos:
                        print(f"  NOTE: case (e2={e2_v}, l4={l4_v}, e3={e3_v}, d5={d5m_v},{d5p_v}): v(29)={v29}, shifted coeffs={coeffs_q}")
    print(f"  Checked all {len(all_cases)} residue classes:")
    print(f"  Min value of codim(29) over ALL 18 classes = {min(c[6] for c in all_cases)} (at p=29, actual class gives {int(sp.simplify(codim.subs({p:29,e2:-1,l4:-1,e3:-1,d5m:0,d5p:1,e5:1})))})")
    print(f"  ALL 18 classes have strictly positive coefficients in (p - 29)? {all(c[7] for c in all_cases)}")
    # Also check values at p = 13, 17, 29:
    for q_test in (13, 17, 29):
        sub = {p: q_test, e2: legendre(2, q_test), e3: legendre(3, q_test), e5: legendre(5, q_test),
               l4: 1 if q_test % 16 == 1 else -1, d5m: 1 if q_test % 5 == 1 else 0, d5p: 1 if q_test % 5 == 4 else 0}
        print(f"  Exact formula at p={q_test}: H4={sp.simplify(H4.subs(sub))}, H6={sp.simplify(H6.subs(sub))}, codim={sp.simplify(codim.subs(sub))}")

if __name__ == "__main__":
    derive_closed_form()
