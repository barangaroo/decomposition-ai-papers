# exact brute force for tiny n (n=3): t = N^-6 sum_{x2..x7} prod_{i<j} q(x_i^x_j), x1=0, both colours
import itertools, random, sys
from fractions import Fraction
sys.path.insert(0, '.')
from v2_eval import exact_value
def brute(n, D, A):
    N = 1 << n; tot = 0
    for a in (A, [D - x for x in A]):
        for xs in itertools.product(range(N), repeat=6):
            x = (0,) + xs; p = 1
            for i in range(7):
                for j in range(i + 1, 7):
                    p *= a[x[i] ^ x[j]]
                    if p == 0: break
                if p == 0: break
            tot += p
    return Fraction(tot, N ** 6 * D ** 21)
random.seed(5)
for trial in range(4):
    n = 3; D = 7; N = 8
    A = [random.choice([0, D, D, 0, 3, 5, 1]) for _ in range(N)]
    if trial % 2 == 0: A[0] = D
    b = brute(n, D, A); v, _ = exact_value(n, D, A, 1)
    print(trial, A, b == v, float(b), float(v))
