"""Independent reconstruction using Python integers and fractions, then mutations.

The independent calculation never calls the symbolic checker. Only the corruption
tests import that checker. All vector indices start at zero.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys


def transpose(A):
    return list(map(list, zip(*A)))


def times(A, B):
    return [[sum(x*y for x,y in zip(row, col)) for col in transpose(B)] for row in A]


def unit(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inverse(A):
    n = len(A)
    M = [[F(x) for x in r+b] for r,b in zip(A, unit(n))]
    for j in range(n):
        k = next((k for k in range(j, n) if M[k][j]), None)
        assert k is not None
        M[j], M[k] = M[k], M[j]
        M[j] = [x/M[j][j] for x in M[j]]
        for i in range(n):
            if i != j:
                M[i] = [x - M[i][j]*y for x,y in zip(M[i], M[j])]
    B = [r[n:] for r in M]
    assert times(A, B) == times(B, A) == unit(n)
    return B


def determinant(A):
    out = 0
    for p in permutations(range(len(A))):
        term = 1
        for i,j in enumerate(p):
            term *= A[i][j]
            for k in p[:i]:
                if k > j:
                    term *= -1
        out += term
    return out


def exterior():
    # Basis indexed by two-bit subsets. The sign counts out-of-order pairs.
    for a,b in product(range(4), repeat=2):
        g,h = unit(4)[a], unit(4)[b]
        expected = [0]*4
        if (a & b) == 0:
            expected[a | b] = -1 if ((a & 2) and (b & 1)) else 1
        p, q, r, s, t, u, v, w = (
            g[0]*h[0], (g[0]+g[1])*(h[0]+h[1]), (g[0]-g[1])*(h[0]-h[1]),
            (g[0]+g[2])*(h[0]+h[2]), (g[0]-g[2])*(h[0]-h[2]),
            g[0]*h[3], g[3]*h[0], (g[1]+g[2])*(h[1]-h[2]))
        actual = [2*p, q-r, s-t, 2*(u+v-w)+q+r-s-t]
        assert actual == [2*x for x in expected]


def eigenvector(A):
    # Generate a null vector by 2-by-2 minors of two rows.
    for a,b in permutations(A, 2):
        v = [a[(i+1)%3]*b[(i+2)%3]-b[(i+1)%3]*a[(i+2)%3] for i in range(3)]
        if any(v):
            assert times(A, transpose([v])) == [[0], [0], [0]]
            return v
    raise AssertionError("rank below two")


def reconstruct():
    # Three B-by-C slices of the residual H, read independently by coefficient.
    H = [
        [[-1,0,1,0], [0,1,0,1], [0,1,0,0], [0,0,0,0]],
        [[1,0,0,1], [0,-1,0,0], [1,2,0,0], [0,1,0,0]],
        [[0,0,0,0], [1,0,0,0], [0,0,1,0], [0,0,0,1]],
    ]
    # The 4-by-4 original will be tested on every triple of basis covectors.
    B = [[-3,2,2,0], [-1,1,0,1], [1,0,0,0], [0,1,-1,3]]
    Binv = inverse(B)
    assert determinant(B) == -2
    R = [times(B, S) for S in H]
    terms = []
    for i in (0, 1):
        P,Q = [[[S[2*i+a][j] for S in R] for j in range(4)] for a in (0, 1)]
        A = lambda s,l: [[s*p+l*q for p,q in zip(r,h)] for r,h in zip(P,Q)]
        minor = lambda s,l: [r for j,r in enumerate(A(s,l)) if i != j]
        # Recover rational roots by search, including the point at infinity.
        roots = [(1,l) for l in range(-6,7) if not determinant(minor(1,l))]
        if not determinant(minor(0,1)):
            roots.append((0,1))
        assert len(roots) == 3 and determinant(minor(1, 9)) != 0
        vectors = [eigenvector(minor(*root)) for root in roots]
        dual = inverse(transpose(vectors))
        for n,(s,l) in enumerate(roots):
            c1 = times(P, transpose([vectors[n]]))
            c2 = times(Q, transpose([vectors[n]]))
            # P v and Q v are proportional, including at the omitted row.
            C = [r[0] for r in (c2 if s else c1)]
            assert any(C) and all(s*x[0]+l*y[0] == 0 for x,y in zip(c1,c2))
            coords = [0]*4
            coords[2*i:2*i+2] = [-l, 1] if s else [1, 0]
            column = times(Binv, transpose([coords]))
            terms.append(([0]+dual[n], [v[0] for v in column], C))
    e = unit(4)
    terms += [([1,2,0,0],e[0],e[0]), ([1,-2,0,0],e[1],e[1])]
    assert len(terms) == 8
    for i,j,k in product(range(4), repeat=3):
        x,u,v,t = e[i]
        expected = ((x+u+v,0,u,v),(t,x-u-v,0,u),(v,u+2*v,t,0),(0,v,0,t))
        assert sum(a[i]*b[j]*c[k] for a,b,c in terms) == expected[j][k]
    return terms


def boundaries():
    # The nilpotent alternative matters. A scalar traceless part of zero
    # allows diagonalization, and a repeated nontrivial Jordan block does not.
    J = [[0,1],[0,0]]
    assert J != [[0,0],[0,0]] and times(J,J) == [[0,0],[0,0]]
    # In Lemma 9 the mixed coefficients can all be squares despite a simple
    # root in a linear coefficient. Here h=s, H=sI, q=0, b=t, r=(t,0).
    def test(s,t,w):
        return determinant([[0,0,0,t],[w,s,0,0],[0,0,s,0],[0,t,0,s]])
    for s,t in product(range(-2,3),repeat=2):
        assert test(s,t,1) - test(s,t,0) == s*t*t
    # Check an actual multiple factor at the excluded repeated eigenvalue.
    assert determinant([[0,1],[0,0]]) == 0
    for n in range(-2,3):
        assert determinant([[n,1],[0,n]]) == n*n


def mutations():
    import check
    from sympy import symbols
    x,u,v,t = symbols("x u v t")
    check.check_table(check.six_rows(u,v,t), x,u,v,t)
    trials = 0
    def reject(table, reason=None):
        try:
            check.check_table(table, x, u, v, t)
        except AssertionError as failure:
            if reason is not None:
                assert str(failure) == reason, (str(failure), reason)
            return
        raise AssertionError("mutated table accepted")
    for i in range(6):
        for j in range(10):
            table = check.six_rows(u,v,t)
            f,b,c = table[i]
            if j < 4:
                b[j] += 1
            elif j < 8:
                c[j-4] -= 1
            elif j == 8:
                table[i] = (-f,b,c)
            else:
                del table[i]
            reject(table)
            trials += 1
    # These two rescalings preserve the product symbolically.
    from sympy import sqrt
    for multiplier in (sqrt(2), x+1):
        table = check.six_rows(u,v,t)
        f,b,c = table[0]
        table[0] = (f*multiplier, [z/multiplier for z in b], c)
        reject(table, "constant rational vectors required")
    # Numerically equal floating-point values are outside the certificate type.
    table = check.six_rows(u,v,t)
    assert table[0][2][1] == 2
    table[0][2][1] = 2.0
    reject(table, "constant rational vectors required")
    # Also check the hypotheses on the variable factor separately.
    degree = "degree-one polynomial required"
    homogeneous = "rational homogeneous form required"
    for form, reason in ((0,degree), (1,degree), (u+1,homogeneous), (u*t,degree),
                         (sqrt(2)*u,homogeneous), (u/(x+1),degree), (u*symbols("w"),homogeneous)):
        table = check.six_rows(u,v,t)
        table[0] = (form, table[0][1], table[0][2])
        reject(table, reason)
    assert trials == 60
    return trials


def refusals():
    for filename in ("check.py", "stress.py"):
        r = subprocess.run([sys.executable, "-O", str(Path(__file__).with_name(filename))],
                           capture_output=True, text=True, check=False)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr


if __name__ == "__main__":
    exterior()
    terms = reconstruct()
    assert len(terms) == 8
    boundaries()
    n = mutations()
    refusals()
    print(f"Both constructions recomputed independently, {n} mutations rejected, -O refused")
