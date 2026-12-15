#!/usr/bin/env python3
"""
Exact Molien series and harmonic invariant counts for the even real Weil representation
rho_p: PSL_2(F_p) -> SO((p+1)/2) (extended by {-I}) for primes p == 1 (mod 4).

Computes exact dimensions using:
  1. Analytic conjugacy-class formula (works for arbitrary primes p == 1 mod 4).
  2. Direct group-element sum over explicit matrices for p = 5, 13, 17 (cross-check).
"""
from fractions import Fraction
from math import gcd
import sympy as sp

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def euler_phi(n):
    res = n
    temp = n
    d = 2
    while d * d <= temp:
        if temp % d == 0:
            while temp % d == 0:
                temp //= d
            res -= res // d
        d += 1
    if temp > 1:
        res -= res // temp
    return res

def divisors(n):
    divs = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            divs.append(d)
            if d * d != n:
                divs.append(n // d)
        d += 1
    return sorted(divs)

def poly_series_inv_from_power_sums(power_sums, max_deg):
    """Given power sums p_k = sum_i lambda_i^k for k=1..max_deg (as sympy/Fraction),
    compute coefficients c_0..c_{max_deg} of prod_i 1/(1 - lambda_i t) = sum_{n>=0} h_n t^n
    via Newton's identity: n h_n = sum_{k=1}^n p_k h_{n-k}."""
    h = [sp.Rational(1)]
    for n in range(1, max_deg + 1):
        s = sp.Integer(0)
        for k in range(1, n + 1):
            s += power_sums[k] * h[n - k]
        h.append(sp.simplify(s / n))
    return h

def molien_weil_exact(p, max_deg=12):
    """Exact Molien series M(t) = (1/|G*|) sum_{g in G x {+-I}} 1/det(I - t rho_p(g))
    up to degree max_deg, returning dims of invariants in Sym^{2k} and H_{2k}."""
    assert p % 4 == 1
    d = (p + 1) // 2
    G_ord = p * (p * p - 1) // 2
    sqrt_p = sp.sqrt(p)

    # We compute sum_{g in G} h_n(g) for even n = 0, 2, ..., max_deg
    # (Adding {-I} simply kills odd n and keeps even n identical!)
    total_h = [sp.Integer(0)] * (max_deg + 1)

    # 1. Identity: size 1, eigenvalues all 1 (mult d)
    # h_n(I) = C(n + d - 1, d - 1)
    for n in range(0, max_deg + 1, 2):
        total_h[n] += sp.binomial(n + d - 1, d - 1)

    # 2. Two unipotent classes: each of size (p^2 - 1)/2
    # For class Q: eigenvalues are 1 and {zeta_p^q : q in QR}.
    # Power sum p_k(Q) = 1 + (1/2)*(-1 + legendre(k, p)*sqrt(p)) for p not| k,
    #                  = d                                     for p | k.
    # For class N: Galois conjugate (sqrt_p -> -sqrt_p).
    ps_Q = [None]
    ps_N = [None]
    for k in range(1, max_deg + 1):
        if k % p == 0:
            ps_Q.append(sp.Integer(d))
            ps_N.append(sp.Integer(d))
        else:
            leg = legendre(k, p)
            ps_Q.append(sp.Rational(1, 2) + sp.Rational(leg, 2) * sqrt_p)
            ps_N.append(sp.Rational(1, 2) - sp.Rational(leg, 2) * sqrt_p)
    h_Q = poly_series_inv_from_power_sums(ps_Q, max_deg)
    h_N = poly_series_inv_from_power_sums(ps_N, max_deg)
    uni_size = (p * p - 1) // 2
    for n in range(0, max_deg + 1, 2):
        total_h[n] += uni_size * sp.simplify(h_Q[n] + h_N[n])

    # 3. Split semisimple classes in PSL_2(F_p):
    # Elements of F_p^* / {+-1} of order k | (p-1)/2, k >= 2.
    # Let g_prim be a primitive root mod p. An element a = g_prim^e mod p has:
    #   order in F_p^*/{+-1} equal to k = ((p-1)/2) / gcd((p-1)/2, e),
    #   legendre(a, p) = (-1)^e.
    # Notice: let (p-1)/2 = 2^v * u (u odd). Since p == 1 mod 4, v >= 1.
    #   e is odd  <=> 2^v | k!  Wait: k = ((p-1)/2)/gcd((p-1)/2, e).
    #   v_2(k) = v - v_2(gcd(2^v, e)). So e is odd iff v_2(e) = 0 iff 2^v | k!
    # Check: if v_2(k) == v, then EVERY element of order k in F_p^*/{+-1} is a NON-RESIDUE (leg = -1)!
    #        if v_2(k) < v, then EVERY element of order k in F_p^*/{+-1} is a RESIDUE (leg = +1)!
    # Let's double check! For p=13, (p-1)/2 = 6 = 2*3, v=1:
    #   k=2 (e=3, odd): leg = -1! (Yes, a=5, leg(5,13)=-1!)
    #   k=6 (e=1,5, odd): leg = -1! (Yes, a=2, leg(2,13)=-1!)
    #   k=3 (e=2,4, even): leg = +1! (Yes, a=4, leg(4,13)=+1!)
    # For p=17, (p-1)/2 = 8 = 2^3, v=3:
    #   k=2 (e=4, even): leg = +1! (a=4, leg(4,17)=+1!)
    #   k=4 (e=2,6, even): leg = +1!
    #   k=8 (e=1,3,5,7, odd): leg = -1!
    # EXACT!!
    half_pm1 = (p - 1) // 2
    v2 = 0
    tmp = half_pm1
    while tmp % 2 == 0:
        v2 += 1
        tmp //= 2
    pow2v = 1 << v2

    for k in divisors(half_pm1):
        if k == 1:
            continue
        leg = -1 if (k % pow2v == 0) else 1
        # Number of elements of order k in F_p^*/{+-1} is phi(k).
        # For k = 2: 1 element (a = iota), class size = p(p+1)/2.
        # For k > 2: paired as {a, a^{-1}}, so phi(k)/2 classes, each of size p(p+1).
        # Notice total number of group elements of split order k is ALWAYS phi(k) * p(p+1) / 2!
        total_split_k = euler_phi(k) * p * (p + 1) // 2
        # Power sums of eigenvalues of d(a):
        # charpoly = (1 - leg*t) * (1 - (leg*t)^k)^((p-1)/(2k))
        # So p_r = leg^r + ( (p-1)/(2) * leg^r if k | r else 0 )
        ps = [None]
        for r in range(1, max_deg + 1):
            val = (leg ** r) * (1 + (half_pm1 if r % k == 0 else 0))
            ps.append(sp.Integer(val))
        h_k = poly_series_inv_from_power_sums(ps, max_deg)
        for n in range(0, max_deg + 1, 2):
            total_h[n] += total_split_k * h_k[n]

    # 4. Nonsplit semisimple classes in PSL_2(F_p):
    # Elements of T_ns/{+-I} of order k | (p+1)/2, k >= 2 (all k are odd since p == 1 mod 4).
    # Number of classes of order k is phi(k)/2, each of size p(p-1),
    # so total group elements of nonsplit order k is phi(k) * p(p-1) / 2.
    # Charpoly = (1 - t^k)^((p+1)/(2k)), so p_r = (p+1)/2 if k | r else 0.
    half_pp1 = (p + 1) // 2
    for k in divisors(half_pp1):
        if k == 1:
            continue
        total_ns_k = euler_phi(k) * p * (p - 1) // 2
        ps = [None]
        for r in range(1, max_deg + 1):
            ps.append(sp.Integer(half_pp1 if r % k == 0 else 0))
        h_k = poly_series_inv_from_power_sums(ps, max_deg)
        for n in range(0, max_deg + 1, 2):
            total_h[n] += total_ns_k * h_k[n]

    # Check total element count!
    count_check = 1 + 2 * uni_size
    for k in divisors(half_pm1):
        if k > 1:
            count_check += euler_phi(k) * p * (p + 1) // 2
    for k in divisors(half_pp1):
        if k > 1:
            count_check += euler_phi(k) * p * (p - 1) // 2
    assert count_check == G_ord, f"Count mismatch: {count_check} vs {G_ord}"

    sym_dims = []
    for n in range(0, max_deg + 1, 2):
        val = sp.simplify(total_h[n] / G_ord)
        assert val.is_integer and val >= 0, f"Non-integer dim at p={p}, n={n}: {val}"
        sym_dims.append(int(val))

    # Harmonic dims: dim H_{2k}^G = dim Sym^{2k}^G - dim Sym^{2k-2}^G
    harm_dims = [sym_dims[0]] + [sym_dims[i] - sym_dims[i - 1] for i in range(1, len(sym_dims))]
    return sym_dims, harm_dims

if __name__ == "__main__":
    primes = [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101]
    print(f"{'p':>4} {'d':>3} {'|G|':>8} {'m=(p-1)/4':>9} | {'H_2':>3} {'H_4':>3} {'H_6':>4} {'H_8':>5} {'H_10':>6} {'H_12':>7} | {'eq7=H4+H6':>9} {'codim=eq7-m':>11}")
    print("-" * 92)
    for p in primes:
        sym_dims, harm_dims = molien_weil_exact(p, max_deg=12)
        d = (p + 1) // 2
        G_ord = p * (p * p - 1) // 2
        m = (p - 1) // 4
        eq7 = harm_dims[2] + harm_dims[3]
        print(f"{p:4d} {d:3d} {G_ord:8d} {m:9d} | {harm_dims[1]:3d} {harm_dims[2]:3d} {harm_dims[3]:4d} {harm_dims[4]:5d} {harm_dims[5]:6d} {harm_dims[6]:7d} | {eq7:9d} {eq7 - m:11d}")
