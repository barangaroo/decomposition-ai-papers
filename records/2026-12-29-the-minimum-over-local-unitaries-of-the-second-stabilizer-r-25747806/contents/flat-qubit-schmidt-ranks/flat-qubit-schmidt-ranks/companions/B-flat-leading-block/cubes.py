"""Compare scalar recurrences against direct counts of weighted cubes, including degeneracies."""
from itertools import product
from functools import lru_cache
import sys

if not __debug__:
    raise SystemExit("Run without -O.")


def plane(w):
    return sum(w[i]*w[j]*w[k]*w[i^j^k] for i, j, k in product(range(len(w)), repeat=3))


def cube(w):
    v = range(len(w))
    ans = 0
    for i, j, k, h in product(v, repeat=4):
        ans += w[i]*w[i^j]*w[i^k]*w[i^j^k]*w[i^h]*w[i^j^h]*w[i^k^h]*w[i^j^k^h]
    return ans


def direct():
    tests = 0
    for a in (1, 2, 4, 8, 16):
        tails = [[1]*a, [0]*a, list(range(a, 0, -1)), [2]+[0]*(a-1)]
        if a >= 4:
            tails.append([3, 2, 2, 1]+[0]*(a-4))
        for w in tails:
            v = max(1, 16*sum(w)//a+1)
            prefix = [v]*a+w
            assert plane(prefix) == v**4*a**3+6*v*v*a*sum(w)**2+plane(w)
            assert cube(prefix) == v**8*a**4+14*v**4*a*plane(w)+cube(w)
            tests += 1
    print("Direct affine counts agree with both weighted recurrences", tests)


@lru_cache(maxsize=None)
def terms(n):
    if not n:
        return 0, 0
    a = 1 << (n.bit_length()-1)
    k = n-a
    g, f = terms(k)
    return a**3+6*a*k*k+g, a**4+14*a*g+f


def second(n):
    # A cube in the prefix is two parallel squares, chosen independently at fixed directions.
    d = 1 << (n-1).bit_length()
    t = (1 << n)-1
    B = [sum(1 << i for i in range(n) if i^h < n) for h in range(d)]
    g = sum(b.bit_count()**2 for b in B)
    # Intersect all four translates of the prefix in the square.
    f = 0
    for h in range(d):
        for j in range(d):
            f += (t & B[h] & B[j] & B[j^h]).bit_count()**2
    return g, f


def flat():
    assert terms(17) == (4193, 65760 if '--mutate' in sys.argv else 65761), 'rank seventeen'
    for n in list(range(1, 65))+[129, 257, 529]:
        assert terms(n) == second(n)
    assert (2**9+2**4+1) == 529 and 16*17 <= 512 and 16*1 <= 16
    # Terminal list made of dyadic drops and one upper block.
    assert 16*sum([3, 2, 1, 1]) <= 32*4
    print("Independent square counts through 64 and at ranks 129, 257 and 529")


if __name__ == '__main__':
    direct()
    flat()
