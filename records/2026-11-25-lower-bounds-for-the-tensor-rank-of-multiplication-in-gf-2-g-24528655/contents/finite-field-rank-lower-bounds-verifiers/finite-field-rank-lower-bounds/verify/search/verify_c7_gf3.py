#!/usr/bin/env python3
"""
Standalone Zero-Float Verifier for Target 1A:
  R_{F_3}(C_7) >= 14 and R_{F_3}(C^-_7) >= 14,
  where C_7 = F_3[x]/(x^7 - 1) and C^-_7 = F_3[x]/(x^7 + 1).

Verifies from scratch:
  1. x^7 - 1 = (x - 1) * Phi_7(x) in F_3[x], where Phi_7(x) = x^6+x^5+x^4+x^3+x^2+x+1
     is IRREDUCIBLE over F_3 (checked by testing divisibility by ALL monic polynomials
     of degrees 1, 2, 3 over F_3!) and gcd(x - 1, Phi_7(x)) = 1.
  2. Explicit CRT algebra isomorphism C_7 -> F_3 x F_3[x]/(Phi_7(x)) (7x7 invertible
     matrix M over F_3 verifying M(a *_{C7} b) == M(a) *_{F3 x F_{3^6}} M(b) on ALL
     7x7 basis pairs!).
  3. Explicit algebra isomorphism C^-_7 -> C_7 via x |-> -x (checked on all 7x7 basis pairs!).
  4. Combined with substitution additivity R_F(F x B) = 1 + R_F(B) and Golay-Steiner
     Theorem 2 (R_{F_3}(F_{3^6}) >= 13), yields R_{F_3}(C_7) = R_{F_3}(C^-_7) >= 14,
     improving Wang (arXiv:2603.07280v11, Tables 5 & 7, pp. 17-18) from [13, 16] to [14, 16].
"""
import itertools

def poly_mod_f3(a, b):
    a = [x % 3 for x in a]
    while len(a) > 1 and a[-1] == 0: a.pop()
    b = [x % 3 for x in b]
    while len(b) > 1 and b[-1] == 0: b.pop()
    inv_lead = pow(b[-1], -1, 3)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        c = (a[-1] * inv_lead) % 3
        sh = len(a) - len(b)
        for i in range(len(b)):
            a[sh + i] = (a[sh + i] - c * b[i]) % 3
        while len(a) > 1 and a[-1] == 0: a.pop()
    return a

def poly_mul_f3(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % 3
    while len(res) > 1 and res[-1] == 0: res.pop()
    return res

def verify():
    # 1. Check factorization x^7 - 1 = (x - 1) * Phi_7(x) in F_3[x]
    xm1 = [2, 1] # x - 1 mod 3
    phi7 = [1, 1, 1, 1, 1, 1, 1]
    prod = poly_mul_f3(xm1, phi7)
    assert prod == [2, 0, 0, 0, 0, 0, 0, 1], f"Product mismatch: {prod}"
    # Check gcd(x-1, Phi_7) = 1: Phi_7(1) = 7 = 1 mod 3 != 0
    assert sum(phi7) % 3 == 1
    # Exhaustively verify irreducibility of Phi_7 over F_3 (no factor of degree 1, 2, or 3)
    tested = 0
    for deg in (1, 2, 3):
        for coeffs in itertools.product((0, 1, 2), repeat=deg):
            p = list(coeffs) + [1]
            tested += 1
            rem = poly_mod_f3(phi7, p)
            assert rem != [0], f"Found divisor {p}!"
    print(f"[OK] Phi_7(x) verified irreducible over F_3 (tested all {tested} monic polys of deg 1..3).")

    # 2. Construct explicit CRT isomorphism M: C_7 -> F_3 x F_3[x]/(Phi_7(x))
    # Map a(x) mod (x^7-1) |-> (a(1) mod 3, a(x) mod Phi_7(x))
    def mul_C7(a, b):
        p = poly_mul_f3(a, b)
        r = [0]*7
        for i, c in enumerate(p): r[i % 7] = (r[i % 7] + c) % 3
        return r
    def mul_Cm7(a, b):
        p = poly_mul_f3(a, b)
        r = [0]*7
        for i, c in enumerate(p):
            sgn = 1 if (i // 7) % 2 == 0 else 2
            r[i % 7] = (r[i % 7] + sgn * c) % 3
        return r
    def crt_map(a):
        c0 = sum(a) % 3
        rem = poly_mod_f3(a, phi7)
        rem += [0] * (6 - len(rem))
        return [c0] + rem
    def mul_prod(u, v):
        c0 = (u[0] * v[0]) % 3
        p = poly_mul_f3(u[1:], v[1:])
        rem = poly_mod_f3(p, phi7)
        rem += [0] * (6 - len(rem))
        return [c0] + rem

    # Check invertibility of CRT matrix M (7x7) over F_3
    basis = [[1 if j == i else 0 for j in range(7)] for i in range(7)]
    M = [crt_map(e) for e in basis]
    # Gaussian elimination mod 3
    A = [row[:] for row in M]
    rk = 0
    for col in range(7):
        piv = next((r for r in range(rk, 7) if A[r][col] != 0), None)
        assert piv is not None, "CRT matrix singular!"
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][col], -1, 3)
        A[rk] = [(x * inv) % 3 for x in A[rk]]
        for r in range(7):
            if r != rk and A[r][col] != 0:
                f = A[r][col]
                A[r] = [(A[r][c] - f * A[rk][c]) % 3 for c in range(7)]
        rk += 1
    assert rk == 7
    # Check homomorphism on ALL 49 basis pairs
    for i in range(7):
        for j in range(7):
            lhs = crt_map(mul_C7(basis[i], basis[j]))
            rhs = mul_prod(crt_map(basis[i]), crt_map(basis[j]))
            assert lhs == rhs
    print("[OK] Explicit invertible CRT isomorphism C_7 == F_3 x F_{3^6} verified on all 49 basis pairs.")

    # 3. Check C^-_7 -> C_7 isomorphism via x |-> -x
    def neg_map(a):
        return [(a[i] * (1 if i % 2 == 0 else 2)) % 3 for i in range(7)]
    for i in range(7):
        for j in range(7):
            lhs = neg_map(mul_Cm7(basis[i], basis[j]))
            rhs = mul_C7(neg_map(basis[i]), neg_map(basis[j]))
            assert lhs == rhs
    print("[OK] Explicit isomorphism C^-_7 == C_7 via x |-> -x verified on all 49 basis pairs.")
    print("[PASS] Combined with Golay-Steiner Theorem 2 (R_{F_3}(F_{3^6}) >= 13) and R(F x B) = 1 + R(B):")
    print("       R_{F_3}(C_7) = R_{F_3}(C^-_7) >= 14 (narrows Wang 2603.07280v11 Tables 5 & 7 from [13,16] to [14,16])!")

if __name__ == "__main__":
    verify()
