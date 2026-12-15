"""Exact model-matrix rank for two-level experimental designs from Gold functions.

Batch (h) has two freely varying field labels (u,v), with factor x assigned
the sign (-1)^Tr(u*x+v*x^3+h*x^5). The trace pairing is nondegenerate.
"""
from collections import defaultdict
from itertools import combinations
from math import comb


class Field:
    def __init__(self, m, modulus):
        self.m = m
        self.q = 1 << m
        self.modulus = modulus
        self.product = [[self.multiply(x, y) for y in range(self.q)] for x in range(self.q)]
        self.cube = [self.product[self.product[x][x]][x] for x in range(self.q)]
        self.fifth = [self.product[self.product[x][x]][self.cube[x]] for x in range(self.q)]
        self.trace = [self.absolute_trace(x) for x in range(self.q)]

    def multiply(self, a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            b >>= 1
            if a & self.q:
                a ^= self.modulus
        return result

    def absolute_trace(self, x):
        value = 0
        for _ in range(self.m):
            value ^= x
            x = self.product[x][x]
        assert value in (0, 1)
        return value


def det(matrix):
    """Fraction-free elimination; matrices given here are positive definite if nonsingular."""
    a = [list(row) for row in matrix]
    previous, sign = 1, 1
    for i in range(len(a)-1):
        if not a[i][i]:
            swap = next((j for j in range(i+1, len(a)) if a[j][i]), None)
            if swap is None:
                return 0
            a[i], a[swap] = a[swap], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                value = a[j][k]*pivot - a[j][i]*a[i][k]
                assert value % previous == 0
                a[j][k] = value // previous
        previous = pivot
    return sign*a[-1][-1]


def certify(m, modulus, shifts, bit_pairing=False):
    field = Field(m, modulus)
    q = field.q
    # A pair is encoded by the triple containing zero. Every degree 2 or 3
    # interaction occurs exactly once. Singles and the constant are separate.
    buckets = defaultdict(list)
    for x,y,z in combinations(range(q), 3):
        key = x ^ y ^ z, field.cube[x] ^ field.cube[y] ^ field.cube[z]
        buckets[key].append(field.fifth[x] ^ field.fifth[y] ^ field.fifth[z])
    e = (q-2)//6
    assert len(buckets) == q*(q-1)
    assert all(len(v) == len(set(v)) == e for v in buckets.values())
    assert all((a, field.cube[a]) not in buckets for a in range(q))

    # For a=x+y+z translate all three labels by a. Their cube sum becomes
    # c=b+a^3 and their fifth sum becomes w+a^5. Scale to c=1.
    inverse_cube = {field.cube[x]: x for x in range(q)}
    base = buckets[0, 1]
    scaled = {c: frozenset(field.product[field.fifth[inverse_cube[c]]][w] for w in base)
              for c in range(1,q)}
    for (a,b), values in buckets.items():
        assert frozenset(w ^ field.fifth[a] for w in values) == scaled[b ^ field.cube[a]]
    def parity(h,x):
        if bit_pairing:
            return bin(h & x).count("1") % 2
        return field.trace[field.product[h][x]]
    signs = [[1-2*parity(h,x) for x in range(q)] for h in shifts]
    determinants = []
    for values in scaled.values():
        columns = [[row[w] for row in signs] for w in sorted(values)]
        gram = [[sum(x*y for x,y in zip(u,v)) for v in columns] for u in columns]
        value = det(gram)
        assert value > 0
        determinants.append(value)

    model = sum(comb(q-1,i) for i in range(4))
    assert model == q + len(buckets)*e
    print(f"{q-1} factors, {len(buckets)} size-{e} blocks, {len(shifts)} batches,"
          f" {len(shifts)*q*q} runs, exact rank {model}")
    print(f"{q-1} reductions checked, minimum positive Gram determinant {min(determinants)}")
    if q==32:
        # The translate family needs at least 6 batches: every nonzero difference
        # between fifth labels occurs in some bucket, so five shifts leave a
        # nonzero annihilator of their affine span and an identical signed pair.
        differences = {x^y for v in scaled.values() for x,y in combinations(v,2)}
        assert differences == set(range(1,q))


if __name__ == "__main__":
    certify(5, 37, [0,1,2,4,8,16], bit_pairing=True)
    certify(7, 131, [0,8,36,62,64,74,96,120,10,42,54,68,92,112,126,27,51,57,67,95,101,105])
