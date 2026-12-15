"""Change a truncated-polynomial decomposition to the group basis and check every product."""
from fractions import Fraction
from itertools import product
from math import comb, prod
from pathlib import Path
import json


DATA = Path(__file__).resolve().parents[3] / "results/E1-tensor-rank/zuiddam-w-state-ranks/data"
FILES = [(2,"a32_gf3_R21_p1_EXACT_PURE_Q.json",21),
         (3,"A33_gf3_R102_p1_EXACT_PURE_Q.json",102)]


def mod_three(x):
    f = Fraction(x)
    return f.numerator * pow(f.denominator, -1, 3) % 3


def transformed_case(d, filename, rank):
    terms = json.loads((DATA/filename).read_text())["terms"]
    assert len(terms) == rank
    digits = list(product(range(3),repeat=d))
    # Order least significant variable first, matching the stored monomial indexing.
    digits.sort(key=lambda e: sum(x*3**i for i,x in enumerate(e)))
    positive = [[prod(comb(a,b) if a >= b else 0 for a,b in zip(i,j)) % 3
                 for j in digits] for i in digits]
    negative = [[((-1)**abs(sum(i)-sum(j))) * u % 3 for j,u in zip(digits,row)]
                for i,row in zip(digits,positive)]
    n = 3**d
    group = []
    for term in terms:
        a = list(map(mod_three,term["a"]))
        b = list(map(mod_three,term["b"]))
        w = list(map(mod_three,term["c"]))
        left = [sum(x*y for x,y in zip(a,row)) % 3 for row in positive]
        right = [sum(x*y for x,y in zip(b,row)) % 3 for row in positive]
        out = [sum(w[j]*negative[j][i] for j in range(n)) % 3 for i in range(n)]
        group.append((left,right,out))
    assert all(any(a) and any(b) and any(c) for a,b,c in group)
    for i,u in enumerate(digits):
        for j,v in enumerate(digits):
            target = tuple((a+b) % 3 for a,b in zip(u,v))
            coeff = [a[i]*b[j] % 3 for a,b,_ in group]
            got = [sum(term[2][h]*s for term,s in zip(group,coeff)) % 3 for h in range(n)]
            assert got == [int(e==target) for e in digits]
    print(f"F3[C3^{d}]: rank <= {rank}, all {n*n} basis pairs checked")


if __name__ == '__main__':
    for case in FILES:
        transformed_case(*case)
