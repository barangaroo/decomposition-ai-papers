#!/usr/bin/env python3
"""
Compute the EXACT symbolic G-invariant harmonic polynomials H_{2k}^G |_{Fix(J)}
for p = 5, 13, 17 (2k = 4, 6, 8) using 100% exact cyclotomic arithmetic in Q(zeta_p)
via the Bruhat decomposition (ZERO floats!).

Verifies that all restricted harmonic invariants on Fix(J) have coefficients purely
in Q(sqrt(p)) (and checks which ones lie in Q!).
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from collections import defaultdict
import sympy as sp
from exact_weil_explore import RealWeilRep, mu_2k, legendre

def cyclo_mul(a, b, p):
    """Multiply two elements of Q[T]/(T^p - 1) represented as length-p lists of ints/Fractions."""
    res = [0] * p
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[(i + j) % p] += ai * bj
    return res

def cyclo_add(a, b, p):
    return [a[i] + b[i] for i in range(p)]

def cyclo_reduce_to_sqrt_p(vec, p):
    """Given vec = sum_{k=0}^{p-1} c_k zeta_p^k (exact ints/Fractions),
    express it as a + b*sqrt(p) if it lies in Q(sqrt(p)) (p == 1 mod 4).
    Note: sum_{q in QR} zeta_p^q = (-1 + sqrt(p))/2, sum_{n in NR} zeta_p^n = (-1 - sqrt(p))/2.
    In Q[zeta_p] = Q[T]/(1+T+...+T^{p-1}), subtract c_0 from all entries so c_0' = 0;
    Wait: easier! Project modulo (1 + T + ... + T^{p-1}) by setting c'_k = c_k - c_0 for k=1..p-1:
    Then vec = c_0 + sum_{k=1}^{p-1} c_k zeta_p^k = (c_0 - c_nr?)
    Actually: let c_q = val for all q in QR, c_n = val for all n in NR (must be constant on QR and NR!).
    Then:
      vec = c_0 + c_q * (-1 + sqrt(p))/2 + c_n * (-1 - sqrt(p))/2
          = (c_0 - (c_q + c_n)/2) + ((c_q - c_n)/2) * sqrt(p)!
    Check if vec lies in Q(sqrt(p)) by verifying c_k is constant on QR and constant on NR!
    """
    q_vals = set()
    n_vals = set()
    for k in range(1, p):
        if legendre(k, p) == 1:
            q_vals.add(vec[k])
        else:
            n_vals.add(vec[k])
    if len(q_vals) != 1 or len(n_vals) != 1:
        return None  # Not in Q(sqrt(p))!
    cq = next(iter(q_vals))
    cn = next(iter(n_vals))
    c0 = vec[0]
    a = Fraction(c0) - Fraction(cq + cn, 2)
    b = Fraction(cq - cn, 2)
    return (a, b)

def monomials_of_degree(n_vars, deg):
    """List of exponent tuples (e_0, ..., e_{n-1}) summing to deg."""
    out = []
    for comb in combinations_with_replacement(range(n_vars), deg):
        exp = [0] * n_vars
        for idx in comb:
            exp[idx] += 1
        out.append(tuple(exp))
    return out

def exact_moment_poly_FixJ(rep, y_int, deg):
    """Compute EXACT polynomial P_y^(deg)(x) = (1/|G|) sum_{g in G} <x, rho_p(g) y>^deg
    for x in Fix(J) and integer vector y_int in Z^{m+1}.
    Returns dict: exp_tuple -> (a, b) representing a + b*sqrt(p) in Q(sqrt(p)).
    """
    assert deg % 2 == 0
    k = deg // 2
    p = rep.p
    m = rep.m
    n_vars = m + 1
    assert len(y_int) == n_vars
    r_list = [(u * u) % p for (u, _v) in rep.pairs]

    # Helper: given linear form L(x; b1) = c_0 x_0 + sum_{j=1}^m x_j (A_j T^{r_j} + B_j T^{-r_j})
    # where c_0, A_j, B_j are in Z[zeta_p] (length-p integer vectors, scaled by 2 if needed),
    # compute (1/p) sum_{b1=0}^{p-1} (L(x; b1))^deg as a polynomial in x with coefficients in Z[zeta_p]!
    # Trick: Represent a polynomial in (x_0..x_m, T) where T has order p (for the b1-exponent),
    # or even faster: for each monomial alpha = (e_0, ..., e_m) of degree deg,
    # its coefficient in (1/p) sum_{b1} L^{deg} is:
    #   (deg! / prod e_i!) * c_0^{e_0} * [T^0] prod_{j=1}^m (A_j T^{r_j} + B_j T^{-r_j})^{e_j}!
    # Notice: each factor (A_j T^{r_j} + B_j T^{-r_j})^{e_j} is a polynomial in T (deg <= e_j)
    # with coefficients in Z[zeta_p]. Even better, we multiply ONLY the univariate polynomials in T
    # by DP over j = 1..m, OR for fixed b2 we precompute powers c_0^e and (A_j T^{r_j} + B_j T^{-r_j})^e
    # for e = 0..deg! That's super fast!

    # Wait: even simpler! For fixed z = d(a) y and fixed b2, we only have m+1 variables and deg <= 8.
    # For each j = 1..m and e = 0..deg, precompute P_{j, e}[t] = coeff of T^t in (A_j T^{r_j} + B_j T^{-r_j})^e
    # (a dict t -> length-p int vector in Z[zeta_p]).
    # Notice: for B-part, A_j = B_j = z_j (just an integer, no zeta_p!).
    # For NwB-part, 2*A_j, 2*B_j, 2*A_0 are in Z[zeta_p] (we clear the factor 1/2 by multiplying by 2^deg!).

    fact = [1] * (deg + 1)
    for i in range(1, deg + 1):
        fact[i] = fact[i - 1] * i

    monos = monomials_of_degree(n_vars, deg)
    # To avoid summing over all (p-1)/2 values of a in A, notice that d(a) just cyclically shifts
    # (y_1, ..., y_m) by s = 0..m-1 (each shift occurs 2 times in A = F_p^*/{+-1} since iota gives the same shift on Fix(J)!)
    # Check: |A| = (p-1)/2 = 2*m. Each cyclic shift s in {0..m-1} appears exactly twice (a and iota*a),
    # and d(a) multiplies all coords by legendre(a, p) in {+-1}, which cancels in even degree deg!
    # Wait: verify the cyclic shift order! Let's just loop over the m distinct shifts produced by d(g^s) for s=0..m-1!
    shifts = []
    for s in range(m):
        a = pow(rep.g_prim, s, p)
        ai = pow(a, p - 2, p)
        z = [0] * n_vars
        z[0] = y_int[0]
        for j, (u, _v) in enumerate(rep.pairs):
            yy = (ai * u) % p
            if yy > (p - 1) // 2:
                yy = p - yy
            k_slot, _sgn = rep.u_to_slot[yy]
            z[1 + k_slot] = y_int[1 + j]
        shifts.append(z)

    # Accumulator for sum over all shifts s=0..m-1:
    # Total average over G = (1/(m*(p+1))) * sum_{s=0}^{m-1} [ B_avg(z_s) + (1/p^k) * sum_{b2=0}^{p-1} NwB_avg(z_s, b2) ]
    # Note: B_avg(z) = (1/p) sum_{b=0}^{p-1} (z_0 x_0 + sum_j (z_j/2) x_j (T^{r_j} + T^{-r_j}))^deg
    #       NwB_avg(z, b2) = (1/p) sum_{b1=0}^{p-1} (A_0 x_0 + sum_j x_j (A_j T^{r_j} + B_j T^{-r_j}))^deg
    # Both have a factor 1/2^deg if we scale linear forms by 2!
    # Let's keep both scaled by 2^deg * p^k:
    #   total_scaled = p^k * sum_s (2^deg B_avg(z_s)) + sum_s sum_{b2} (2^deg NwB_avg(z_s, b2))
    # Then exact value = total_scaled / (m * (p + 1) * p^k * 2^deg)!
    acc = {alpha: [0] * p for alpha in monos}
    pk = p ** k
    two_deg = 1 << deg

    def add_poly_from_linear_form(c0_vec, A_vecs, B_vecs, weight_mult):
        """Accumulate weight_mult * [T^0] (c0 x_0 + sum_j x_j (A_j T^{r_j} + B_j T^{-r_j}))^deg into acc."""
        # Precompute c0_pow[e] for e = 0..deg
        one = [0] * p
        one[0] = 1
        c0_pow = [one]
        for e in range(1, deg + 1):
            c0_pow.append(cyclo_mul(c0_pow[-1], c0_vec, p))

        # Precompute for each j=0..m-1 and e=0..deg the T-polynomial (A_j T^{r_j} + B_j T^{-r_j})^e
        # stored as dict t_mod_p -> length-p int vector
        T_pows = []
        for j in range(m):
            rj = r_list[j]
            neg_rj = (-rj) % p
            pows_j = [{0: one}]
            # Base poly: {rj: A_j, neg_rj: B_j} (note rj != neg_rj since p is odd and rj != 0)
            for e in range(1, deg + 1):
                prev = pows_j[-1]
                nxt = {}
                for t, vec in prev.items():
                    t1 = (t + rj) % p
                    v1 = cyclo_mul(vec, A_vecs[j], p)
                    if t1 in nxt:
                        nxt[t1] = cyclo_add(nxt[t1], v1, p)
                    else:
                        nxt[t1] = v1
                    t2 = (t + neg_rj) % p
                    v2 = cyclo_mul(vec, B_vecs[j], p)
                    if t2 in nxt:
                        nxt[t2] = cyclo_add(nxt[t2], v2, p)
                    else:
                        nxt[t2] = v2
                pows_j.append(nxt)
            T_pows.append(pows_j)

        # Now traverse exponent tuples (e_1, ..., e_m) with sum <= deg recursively, maintaining T-poly product!
        def rec(j, rem_deg, cur_T_dict, exp_prefix, denom_fact):
            if j == m - 1:
                # Choose e_{m-1} from 0..rem_deg; then e_0 = rem_deg - e_{m-1}
                pows_last = T_pows[j]
                for e_last in range(rem_deg + 1):
                    e0 = rem_deg - e_last
                    # We only need T^0 term of cur_T_dict * pows_last[e_last]!
                    pl = pows_last[e_last]
                    zero_vec = None
                    for t, v_cur in cur_T_dict.items():
                        need = (-t) % p
                        if need in pl:
                            prod = cyclo_mul(v_cur, pl[need], p)
                            if zero_vec is None:
                                zero_vec = prod
                            else:
                                zero_vec = cyclo_add(zero_vec, prod, p)
                    if zero_vec is None or not any(zero_vec):
                        continue
                    if e0 > 0:
                        zero_vec = cyclo_mul(zero_vec, c0_pow[e0], p)
                    if not any(zero_vec):
                        continue
                    mult = weight_mult * (fact[deg] // (denom_fact * fact[e_last] * fact[e0]))
                    alpha = (e0,) + exp_prefix + (e_last,)
                    target = acc[alpha]
                    for idx in range(p):
                        if zero_vec[idx]:
                            target[idx] += mult * zero_vec[idx]
                return

            pows_j = T_pows[j]
            for ej in range(rem_deg + 1):
                if ej == 0:
                    rec(j + 1, rem_deg, cur_T_dict, exp_prefix + (0,), denom_fact)
                else:
                    pj = pows_j[ej]
                    nxt = {}
                    for t1, v1 in cur_T_dict.items():
                        for t2, v2 in pj.items():
                            t = (t1 + t2) % p
                            prod = cyclo_mul(v1, v2, p)
                            if t in nxt:
                                nxt[t] = cyclo_add(nxt[t], prod, p)
                            else:
                                nxt[t] = prod
                    # Drop zero entries
                    nxt = {t: v for t, v in nxt.items() if any(v)}
                    if nxt:
                        rec(j + 1, rem_deg - ej, nxt, exp_prefix + (ej,), denom_fact * fact[ej])

        rec(0, deg, {0: one}, (), 1)

    # 1. B-part: for each shift z:
    #    2 * L_B = (2 z_0) x_0 + sum_j x_j (z_j T^{r_j} + z_j T^{-r_j})
    for z in shifts:
        c0 = [0] * p
        c0[0] = 2 * z[0]
        A_v = []
        B_v = []
        for j in range(m):
            v = [0] * p
            v[0] = z[1 + j]
            A_v.append(v)
            B_v.append(v)
        add_poly_from_linear_form(c0, A_v, B_v, pk)

    # 2. NwB-part: for each shift z and each b2 in 0..p-1:
    #    2 * A_0(b2) = 2 z_0 + 2 sum_k z_k (zeta^{b2 r_k} + zeta^{-b2 r_k})
    #    2 * A_j(b2) = 2 z_0 + sum_k z_k [ (zeta^{2 u_j u_k} + zeta^{-2 u_j u_k}) zeta^{b2 r_k}
    #                                    + (zeta^{2 u_j v_k} + zeta^{-2 u_j v_k}) zeta^{-b2 r_k} ]
    #    2 * B_j(b2) = conj(2 * A_j(b2))  (i.e., index t -> (-t) mod p!)
    # Notice: if we sum over all shifts z, wait: replacing b2 -> (a^2 b2) corresponds to a Galois automorphism
    # AND shifting z! That's fine, looping over all m shifts and p values of b2 is only m*p <= 68 iterations!
    #Wait: for y = (1,0,...,0), all m shifts are identical! Deduplicate shifts with weights!
    shift_counts = defaultdict(int)
    for z in shifts:
        shift_counts[tuple(z)] += 1

    for z_tup, cnt in shift_counts.items():
        z = list(z_tup)
        for b2 in range(p):
            c0 = [0] * p
            c0[0] += 2 * z[0]
            for kk in range(m):
                if z[1 + kk]:
                    rk = r_list[kk]
                    c0[(b2 * rk) % p] += 2 * z[1 + kk]
                    c0[(-b2 * rk) % p] += 2 * z[1 + kk]
            A_v = []
            B_v = []
            for j in range(m):
                uj, vj = rep.pairs[j]
                aj = [0] * p
                aj[0] += 2 * z[0]
                for kk in range(m):
                    if z[1 + kk]:
                        zk = z[1 + kk]
                        uk, vk = rep.pairs[kk]
                        rk = r_list[kk]
                        e1 = (2 * rep.c_w * uj * uk) % p
                        e2 = (2 * rep.c_w * uj * vk) % p
                        br = (b2 * rk) % p
                        aj[(e1 + br) % p] += zk
                        aj[(-e1 + br) % p] += zk
                        aj[(e2 - br) % p] += zk
                        aj[(-e2 - br) % p] += zk
                bj = [aj[(-t) % p] for t in range(p)]
                A_v.append(aj)
                B_v.append(bj)
            add_poly_from_linear_form(c0, A_v, B_v, cnt)

    # Now divide by denom = m * (p + 1) * pk * two_deg and reduce every coefficient to Q(sqrt(p))!
    denom = m * (p + 1) * pk * two_deg
    out = {}
    has_sqrt_p = False
    for alpha, vec in acc.items():
        red = cyclo_reduce_to_sqrt_p(vec, p)
        assert red is not None, f"Coefficient at {alpha} did NOT land in Q(sqrt({p}))! vec={vec}"
        a, b = red
        a /= denom
        b /= denom
        if a != 0 or b != 0:
            out[alpha] = (a, b)
            if b != 0:
                has_sqrt_p = True
    return out, has_sqrt_p

def poly_eval_float(poly_dict, x, sqrt_p):
    tot = 0.0
    for alpha, (a, b) in poly_dict.items():
        c = float(a) + float(b) * sqrt_p
        term = c
        for xi, ei in zip(x, alpha):
            if ei:
                term *= xi ** ei
        tot += term
    return tot

def test_exact_invariants(p):
    rep = RealWeilRep(p)
    mats = rep.all_group_matrices()
    M_fix = mats[:, :rep.m+1, :rep.m+1]
    sqrt_p = p ** 0.5
    rng = np.random.default_rng(777 + p)
    x_test = rng.normal(size=rep.m + 1)
    x_test /= np.linalg.norm(x_test)

    print(f"\n================ EXACT INVARIANTS ON Fix(J) FOR p = {p} (d = {rep.d}, m = {rep.m}) ================")
    y_probes = [
        tuple([1] + [0]*rep.m),
        tuple([0, 1] + [0]*(rep.m - 1)),
        tuple([1, 1] + [0]*(rep.m - 1)),
    ]
    if rep.m >= 2:
        y_probes.append(tuple([0, 1, 1] + [0]*(rep.m - 2)))
        y_probes.append(tuple([0, 1, -1] + [0]*(rep.m - 2)))
    if rep.m >= 3:
        y_probes.append(tuple([1, 1, -1] + [0]*(rep.m - 2)))

    for deg in (4, 6):
        print(f"--- Degree {deg} ---")
        for y in y_probes[:4 if deg == 6 else 2]:
            poly, has_sp = exact_moment_poly_FixJ(rep, list(y), deg)
            # Cross-check against direct float group sum!
            val_exact = poly_eval_float(poly, x_test, sqrt_p)
            y_arr = np.array(y, dtype=float)
            dots = np.einsum('i,gij,j->g', x_test, M_fix, y_arr)
            val_num = float(np.mean(dots ** deg))
            err = abs(val_exact - val_num)
            assert err < 1e-12, f"Mismatch for p={p}, deg={deg}, y={y}: {val_exact} vs {val_num} (err={err})"
            print(f"  y={y}: terms={len(poly):3d}, needs_sqrt(p)={str(has_sp):5s}, float_check_err={err:.2e}")

if __name__ == "__main__":
    import numpy as np
    test_exact_invariants(5)
    test_exact_invariants(13)
    test_exact_invariants(17)
