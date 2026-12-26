"""Exact checks in the six-variable tensor quotient using root shears."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial
import sys

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")


def rank(rows):
    pivots = {}
    for w in rows:
        r = dict(w)
        while r:
            key = min(r)
            val = r[key]
            if not val:
                del r[key]
            elif key not in pivots:
                pivots[key] = {j:Q(x,val) for j,x in r.items() if x}
                break
            else:
                for j,x in pivots[key].items():
                    r[j] = r.get(j,0) - val*x
    return len(pivots)


def monomials(n):
    for i in range(n+1):
        for j in range(n-i+1):
            yield (i,j,n-i-j)


def normal(u):
    # x3*y3 = -x1*y1 -x2*y2
    i,j,k,l,m,n = u
    s = min(k,n)
    for h in range(s+1):
        yield (i+h,j+s-h,k-s,l+h,m+s-h,n-s), (-1)**s * comb(s,h)


def shear(f, i, j, p):
    # coefficient of t^p in exp(t Eij)
    out = defaultdict(int)
    for v,c in f.items():
        for u in range(p+1):
            w = p-u
            if v[j] < u or v[3+i] < w:
                continue
            row = list(v)
            row[i] += u
            row[j] -= u
            row[3+i] -= w
            row[3+j] += w
            value = c*comb(v[j],u)*comb(v[3+i],w)*(-1)**w
            for term,alpha in normal(row):
                out[term] += alpha*value
    return {k:v for k,v in out.items() if v}


def check_images():
    tested = 0
    for a,b in product(range(8), range(6)):
        for p in range(a+1):
            rows = []
            for i in range(p+1):
                for j in range(b+1):
                    f = {(0,0,a,j,b-j,0):1}
                    f = shear(shear(f,0,2,i),1,2,p-i)
                    assert all(t[2]==a-p and not t[5] for t in f)
                    rows.append(f)
            assert rank(rows)==(p+1)*(b+1)
            tested += 1
    return tested


def check_sum_of_squares():
    # Sum Eij Eji, subtract trace contribution, in every bidegree tested.
    tested = 0
    for a,b in product(range(6),repeat=2):
        basis = [x+y for x in monomials(a) for y in monomials(b) if x[2]*y[2]==0]
        assert 2*len(basis)==(a+1)*(b+1)*(a+b+2)
        for m in basis:
            f = {m:1}
            z = defaultdict(int)
            z[m] = 3*sum((m[i]-m[i+3])**2 for i in range(3))-(a-b)**2
            for i,j in product(range(3),repeat=2):
                if i != j:
                    for u,c in shear(shear(f,j,i,1),i,j,1).items():
                        z[u] += 3*c
            assert z[m] == 2*(a*a+a*b+b*b)+6*(a+b) and all(k==m or not c for k,c in z.items()), (m,z)
            tested += 1
    return tested


def check_pascal(mutant):
    tested = 0
    for t in range(9):
        # Feasible vanishing patterns at 1 for polynomials supported at 0.
        # If e are missing coefficients, kernel vectors must lose their top term.
        for j in range(1,t+2):
            for cols in combinations(range(t),j-1):
                for missing in combinations(range(t+1), j):
                    mat = [{e:comb(d,e) for e in missing} for d in cols+(t,)]
                    if mutant:
                        mat[-1] = {}
                    assert rank(mat) > rank(mat[:-1]), "two-centre estimate failed"
                    tested += 1
    return tested


def check_free_strings():
    tested = 0
    for a,b in product(range(1,7),range(1,5)):
        for p in range(a):
            for i,j in product(range(p+1),range(b+1)):
                # F = u1^i u2^(p-i) y1^j y2^(b-j)
                # has j+1 terms at the first centre.
                v = {(0,0,a,j,b-j,0):1}
                f = shear(shear(v,0,2,i),1,2,p-i)
                fam = []
                for h in range(j+1):
                    a1 = shear(f,0,1,h)
                    for u in range(a-p+1):
                        for w in range(a-p-u+1):
                            fam.append(shear(shear(a1,0,2,u),1,2,w))
                assert rank(fam)==(j+1)*comb(a-p+2,2)
                tested += 1
    return tested


if __name__ == "__main__":
    n = check_pascal("--mutate" in sys.argv)
    print("all assertions held:", n, "Taylor support systems,", check_images(), "root charts,",
          check_sum_of_squares(), "Casimir columns,", check_free_strings(), "orbit tests")
