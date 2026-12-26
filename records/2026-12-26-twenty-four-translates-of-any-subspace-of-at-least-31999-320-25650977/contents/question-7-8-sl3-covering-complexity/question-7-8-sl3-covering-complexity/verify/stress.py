"""Stress tests for the proof of Theorem 1: exact arithmetic only, standard library only.

Checks (every line below is an assertion that can fail):
  controls()      the --mutate runs of check.py and independent.py stop with the expected
                  AssertionError, and all three scripts refuse python -O;
  arithmetic()    the numerical inequalities of Sections 5-8;
  laurent()       the corrected expansion (4), with the constant exponent lambda_1 = p - b - lambda_2,
                  against the original monomials and the root action, for 0 <= p, b <= 9;
  unbiased()      squared overlaps 1/3 between distinct phase bases B_s (Section 7; the coordinate basis has overlaps 1/3 with each B_s trivially);
  jet_matrix()    independence of the six jet lists of Section 6, modulo the prime 1009;
  weight_ranges() the integer roundings of Sections 5-7 at their endpoints.
Three mutations are rejected inside this file (wrong Laurent exponent, repeated phase,
repeated interpolation node); two more are the --mutate controls of the other scripts.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
import subprocess
import sys

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")

HERE = Path(__file__).resolve().parent


def controls():
    for program, why in [("check.py", b"contraction filtration mismatch"),
                         ("independent.py", b"two-centre estimate failed")]:
        mutation = subprocess.run([sys.executable,"-B",str(HERE/program),"--mutate"],
                                  capture_output=True,timeout=60)
        assert mutation.returncode and why in mutation.stderr and b"AssertionError" in mutation.stderr
    for program in ("check.py","independent.py","stress.py"):
        run = subprocess.run([sys.executable,"-B","-O",str(HERE/program)],
                             capture_output=True,timeout=10)
        assert run.returncode and b"Verification requires assertions" in run.stderr


def laurent(mutate=False):
    # Substitute L=u1*y1+u2*y2 in (4), keeping signed Laurent exponents.
    # For u1^i u2^(p-i) y1^k y2^(b-k) the polynomial is (1-X)^k X^(b-k).
    # Differentiate before back-substitution and compare to the original root action.
    n = 0
    for p,b in product(range(10),repeat=2):
        for i,k in product(range(p+1),range(b+1)):
            w1,w2 = i-k,p-i-b+k
            m = (i,p-i,k,b-k)
            orig = {m:1}
            for order in range(1+min(4,p+b+1)):
                f = Counter()
                for r in range(k+1):
                    j = b-k+r
                    alpha = p-w2-j if mutate else w1
                    beta = w2+j
                    c = (-1)**r*comb(k,r)*comb(beta,order)
                    for h in range(b-j+1):
                        term = (alpha+order+h,beta-order+b-j-h,h,b-h)
                        f[term] += c*comb(b-j,h)
                assert {key:c for key,c in f.items() if c} == orig, (
                    "Laurent exponent",m,order)
                # Coefficients of the finite shear u2 -> u2+t*u1, y1 -> y1-t*y2.
                d = order+1
                orig = {(i+h,p-i-h,k-d+h,b-k+d-h):
                        comb(p-i,h)*comb(k,d-h)*(-1)**(d-h)
                        for h in range(d+1) if h<=p-i and d-h<=k}
                n += 1
    return n


def unbiased(phases):
    # Distinct phase bases B_s, B_t have all squared overlaps 1/3 (coordinate-vs-phase is trivial).
    checks = 0
    for i,j,r,s in product(range(3), repeat=4):
        terms = [(v*v*(phases[i]-phases[j])+v*(r-s))%3 for v in range(3)]
        a,b,c = [terms.count(x) for x in range(3)]
        norm = a*a+b*b+c*c-a*b-b*c-a*c
        assert norm == (3 if i != j else 9*int(r == s)), "duplicate bases"
        checks += 1
    return checks


def jet_matrix(a, nodes):
    h1 = 3*a//20
    rows = [[comb(m,j)*pow(t,m-j) if m>=j else 0 for m in range(a+1)]
            for t in nodes for j in range(h1)]
    assert len(rows) <= a+1
    # Independent test over a prime field. Nonzero minors lift to Z.
    p = 1009
    for i in range(len(rows)):
        q = next((j for j in range(i,len(rows)) if rows[j][i]%p), None)
        assert q is not None, "dependent jets"
        rows[i], rows[q] = rows[q], rows[i]
        inv = pow(rows[i][i],-1,p)
        for j in range(i+1,len(rows)):
            c = inv*rows[j][i]%p
            rows[j] = [(v-c*u)%p for u,v in zip(rows[i],rows[j])]
    return len(rows)


def weight_ranges():
    # Test exact endpoint roundings, including the first possible high vectors.
    pairs = admissible = 0
    for a in [*range(1,501),1001,10000,10**12+7]:
        lo = (a+19)//20
        h = 3*a//20-1
        assert 6*(h+1) <= a+1 and 36*a*a < 50*a*a
        for b in (range(a+1) if a<=501 else [0,1,39,40,41,a//20,17*a//20,a-1,a]):
            pairs += 1
            # RHS of (6) is largest at A=lo.
            num = 2*(a+1)*(b+1)*(a+b+2)
            den = 32000*(lo+1)*(lo+2)
            assert 20*num <= (b+1)*den
            t = (b+1)//20-2
            if t >= 0:
                admissible += 1
                assert 2*(b-t)>b and 20*(t+1)<b
                assert 2*(lo-1)+t <= h
                if 20*(a-b)<3*a:
                    assert 20*(a-b+t)<4*a
            if 20*(a-b)>=3*a:
                assert 3*(lo-1)<a-b
    assert admissible > 0
    return pairs,admissible


def arithmetic():
    # Section 8: ln(32000) < 83/8 and 24*max{1, ln(32000) + 31999/32000} < 273.
    assert sum(Q(83,8)**j/factorial(j) for j in range(31)) > 32000
    assert 24 < 273 and 24*(Q(83,8)+Q(31999,32000)) < 273
    # Section 5, (6): 2*delta*20*40 = 1600*delta = 1/20 with delta = 1/32000.
    assert 2*Q(1,32000)*20*40 == Q(1600,32000) == Q(1,20)
    for a in range(1,100001):
        # Both ratios (a+1)/(A+1) and (a+b+2)/(A+2) <= (2a+2)/(A+2) decrease in A,
        # so the smallest high value A = ceil(a/20) is the worst case.
        A = (a+19)//20
        assert 20*(A+1) >= a+1 and 40*(A+2) >= 2*a+2
        # Section 6: 6*floor(3a/20) <= 9a/10 <= a+1.
        assert 10*6*(3*a//20) <= 9*a <= 10*(a+1)
    # Section 7: 12*(4/20)^2 = 12/25 < 2/3.
    assert Q(12*4**2,20**2) == Q(12,25) < Q(2,3)


def reject(f, message):
    try:
        f()
    except AssertionError as e:
        assert message in str(e)
        return
    raise AssertionError("mutant survived")


if __name__ == "__main__":
    controls()
    arithmetic()
    reject(lambda: laurent(True), "Laurent exponent")
    reject(lambda: unbiased([0,1,1]), "duplicate bases")
    reject(lambda: jet_matrix(31,[0,1,2,3,4,4]), "dependent jets")
    jets = sum(jet_matrix(a,range(6)) for a in [1,6,7,8,13,14,19,20,31,40,61,99,103])
    pairs, admissible = weight_ranges()
    print("all assertions held:", unbiased([0,1,2]), "overlaps,", jets, "jet rows,",
          pairs, "degree pairs,", admissible, "with an admissible high vector,",
          laurent(), "Laurent expansions; 5 mutations rejected, 3 optimization refusals")
