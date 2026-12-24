"""Nine general points of P^5 lie on a smooth Veronese surface (used in Section 5).

The incidence {(g.Sigma_0, p_1..p_9) : p_i in g.Sigma_0} has dimension 27 + 18 = 45 = dim (P^5)^9.
Its projection to (P^5)^9 is dominant iff its differential is onto at one point, i.e. iff the vectors
A q_i (A in gl_6), together with the affine tangent spaces of the cone over Sigma_0 at the q_i,
span C^6 x ... x C^6 (nine copies) modulo nothing, i.e. the 63 x 54 matrix below has rank 54.

Run:  python3 verify_veronese_incidence.py     (standard library only; < 1 s)
"""
import random
import sys

from common_exact import rank_mod_p, rank_rational


def sq(a, b):
    """Symmetric product a.b in S^2 C^3 in the monomial basis x0^2,x0x1,x0x2,x1^2,x1x2,x2^2 (coefficients)."""
    return [a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[0] * b[2] + a[2] * b[0],
            a[1] * b[1], a[1] * b[2] + a[2] * b[1], a[2] * b[2]]


def main():
    rng = random.Random(9)
    pts = [[rng.randint(-7, 7) for _ in range(3)] for _ in range(9)]
    q = [sq(a, a) for a in pts]
    rows = []
    for j in range(6):
        for k in range(6):
            row = []
            for qi in q:
                v = [0] * 6
                v[j] = qi[k]          # elementary matrix E_jk applied to q_i
                row += v
            rows.append(row)
    for i, a in enumerate(pts):
        for m in range(3):
            e = [0, 0, 0]
            e[m] = 1
            row = [0] * 54
            row[6 * i:6 * i + 6] = sq(a, e)
            rows.append(row)
    r = rank_rational(rows)
    assert r == 54, r
    r_p = rank_mod_p(rows, 101)          # second code path: plain elimination over GF(101)
    assert r_p == 54, r_p
    print(f"incidence differential has rank {r} = 9 * 6 over Q (and {r_p} modulo 101): nine general points lie on a smooth Veronese surface")
    print("ALL ASSERTIONS HOLD")
    return 0


if __name__ == "__main__":
    sys.exit(main())
