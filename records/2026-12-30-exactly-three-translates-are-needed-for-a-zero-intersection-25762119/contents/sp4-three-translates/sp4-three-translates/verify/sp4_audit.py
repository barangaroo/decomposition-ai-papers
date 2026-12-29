"""Exact computation for the two simple parabolics of Sp4 and the grade bound."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sys

if not __debug__:
    sys.exit("Run without -O.")


def rr(rows):
    a = [list(map(Q,row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[r],a[i] = a[i],a[r]
        a[r] = [v/a[r][j] for v in a[r]]
        for i in range(len(a)):
            if i != r:
                a[i] = [x-u*a[i][j] for x,u in zip(a[i],a[r])]
        r += 1
    return r


def mat(*terms):
    u = [0]*16
    for i,j,s in terms:
        u[4*i+j] = s
    return tuple(u)


def mul(a,b):
    return tuple(sum(a[4*i+k]*b[4*k+j] for k in range(4))
                 for i,j in product(range(4),repeat=2))


def transpose(a):
    return tuple(a[4*j+i] for i,j in product(range(4),repeat=2))


def bracket(a,b):
    return tuple(x-y for x,y in zip(mul(a,b),mul(b,a)))


def algebras(mutate):
    J = mat((0,2,1),(1,3,1),(2,0,-1),(3,1,-1))
    d = mat((0,0,1),(2,2,-1))
    e = mat((1,1,1),(3,3,-1))
    x = mat((1,0,1),(2,3,-1))
    y = mat((3,0,1),(2,1,1))
    z = mat((2,0,1))
    f = mat((3,1,1))
    neg = [x,y,z,f]
    all_lie = [d,e]+neg+list(map(transpose,neg))
    assert rr(all_lie)==10
    for a in all_lie:
        assert all(s+t==0 for s,t in zip(mul(transpose(a),J),mul(J,a)))
    assert bracket(x,y)==tuple(-2*t for t in z)
    assert all(not any(bracket(a,b)) for a,b in product([y,z,f],repeat=2))
    # For node one the covector pairs with X and Z. Allow separate
    # nonzero dilations of the horizontal and central covectors.
    # For node two it pairs with Y (a nondegenerate split form).
    for radical,lev,slots,test,row,col in [
            ([x,y,z],[d,e,f,transpose(f)],[4,8],[1],1,3),
            ([f,y,z],[d,e,x,transpose(x)],[12],[0,2],1,0)]:
        def pairing(a):
            return sum(a[j] for j in slots)
        rows = [[pairing(bracket(a,b)) for a in lev] for b in radical]
        assert 4-rr(rows)==1
        projective = [rows[i] for i in test]
        assert 4-rr(projective)==(3 if len(test)==1 else 2)
        # The forbidden matrix entry vanishes on the stabilizer but
        # does not vanish on the unrestricted Levi action.
        entry = [a[4*row+col] for a in lev]
        assert any(entry)
        fitted = [[0]*4] if mutate else projective
        assert rr(fitted+[entry])==rr(fitted), "line lost on unrestricted Levi"
        print("connected stabilizer dimensions",4-rr(rows),4-rr(projective),
              "invariant coordinate",col)


def count(weights,t):
    table = [1]+[0]*t
    for j in weights:
        for i in range(j,t+1):
            table[i] += table[i-j]
    return sum(table)


def dimension(a,b):
    return (a+1)*(b+1)*(a+b+2)*(a+2*b+3)//6


def check_thresholds():
    assert dimension(1,0)==4 and dimension(0,1)==5
    roots = [(1,0),(0,1),(1,1),(2,1)]
    trials = 0
    for small in [2,4,8,16,32,64,128,256]:
        big = small**2
        for a,b in [(big,small),(small,big)]:
            n = dimension(a,b)
            scores = [Q(1,2*n)]
            for cut in [(0,),(1,),(0,1)]:
                degrees = [sum(root[j] for j in cut) for root in roots]
                degrees = [d for d in degrees if d]
                t = min((a,b)[j] for j in cut)//2
                k = count(degrees,t)
                if degrees==[1,1,2]:
                    assert k==sum(comb(t-2*i+2,2) for i in range(1+t//2))
                if degrees==[1,1,1]:
                    assert k==comb(t+3,3)
                if t <= 6:
                    assert k==sum(sum(i*d for i,d in zip(v,degrees))<=t
                                  for v in product(range(t+1),repeat=len(degrees)))
                scores.append(Q(k,2*n))
                trials += 1
            if small>=16:
                assert scores.index(max(scores))==(1 if a>b else 2)
                assert Q(1,40) < small*max(scores) < Q(1,30)
            if small in (16,256):
                print("coefficients",a,b,"largest grade threshold",max(scores))
    print("nonempty grade choices",trials)


if __name__=="__main__":
    algebras("--mutate" in sys.argv)
    check_thresholds()
