"""Finite exact checks for Theorem 7 (prescribed excess): leading-shift independence (Lemma 24) and the constants."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from argparse import ArgumentParser
from itertools import product
from math import isqrt



def rank2(rows):
    piv = {}
    for bits in rows:
        while bits:
            col = bits.bit_length()-1
            if col not in piv:
                piv[col] = bits
                break
            bits ^= piv[col]
    return len(piv)


def action(matrix, vector):
    p, q = matrix & 3, matrix >> 2
    return (p*int(bool(vector & 1))) ^ (q*int(bool(vector & 2)))


def direct_rows(shifts, cols, L):
    # Two inner coordinates. At a given difference we can choose either
    # permutation. A row at tag u uses input tag u - delta.
    for u in range(3, L-3):
        for j in range(2):
            for col in cols:
                row = 0
                for delta, flip, matrix in shifts:
                    index = 2*(u-delta)+(j ^ flip)
                    row ^= action(matrix, col) << (2*index)
                yield row


def lead(matrix_list):
    nonzero = [1, 2, 3]
    for v in (3, 2, 1, 0):
        cols = []
        images = []
        for x in nonzero:
            image = action(matrix_list[v], x)
            if rank2(images+[image]) > len(images):
                cols.append(x)
                images.append(image)
        if cols:
            yield v, cols
        nonzero = [x for x in nonzero if not action(matrix_list[v], x)]


def tiny(mutant):
    L, count = 9, 0
    identity = 9  # columns 01 and 10
    for a, b, c in product(range(16), repeat=3):
        matrices = (identity, a, b, c)
        strata = list(lead(matrices))
        assert sum(len(cols) for v, cols in strata) == 2
        # Use a different lower part at each instance.
        shifts = [(d, int(abs(d) in (1, 3)), x)
                  for d, x in enumerate((c, a, b, *matrices), -3)]
        if mutant:
            # A second term of zero shift can cancel the identity.
            shifts.append((0, 0, identity))
        for degree, cols in strata:
            assert all(action(matrices[j], x) == 0
                       for j in range(degree+1, 4) for x in cols)
            rows = list(direct_rows(shifts, cols, L))
            assert rank2(rows) == len(rows) == (L-6)*2*len(cols), (a,b,c,degree)
        count += 1
    assert count == 4096
    return count


def ceildiv(a, b):
    return -(-a//b)


def constants(t, e):
    B = 1 << t
    assert t >= 8 and e >= B**24
    M, copies = B**10, 2*B
    # Ceiling of the rational square root in the proof.
    a = isqrt(((B+64)*e-1)//(B*M*M))+1
    n, L = a*M, a*a
    N = n*n
    assert (B+64)*e <= B*N <= (B+66)*e
    assert L >= B**4
    p, h = 8*n*B**3, 2*n*B
    s = copies*(copies-1)
    assert p >= (s+1)*h
    q = e+p
    radius = (8*B*B*(copies-1)+(copies-1)**2)
    assert radius < 16*B**3
    deficit = h*(L-2*radius)*M*M - (s+1)*p*h - q*(2*n+h)
    assert deficit >= s+1
    assert B*B*B > s and s*N//B**3 + N-e <= 73*e//B
    assert 11*n*s*p+N <= 600*B**5*e
    return deficit


def numbers():
    # Binary ball, sum of binomial terms bounded by geometric weighting.
    assert (2**10*3**3*7**7)**8 > 2**9*10**80
    for t in (8, 9, 12, 16, 22, 47):
        B = 2**t
        for e in (B**24, B**24+1, (2*B)**24-1, B**33+715):
            constants(t, e)
        if t <= 9:
            z = [8*B*B*i+i*i for i in range(2*B)]
            positive = {x-y for x in z for y in z if x>y}
            assert len(positive) == B*(2*B-1)
    print("24 size checks and the difference sets at two endpoints agree.")


if __name__ == "__main__":
    par = ArgumentParser()
    mode = par.add_mutually_exclusive_group()
    mode.add_argument("--base", action="store_true")
    mode.add_argument("--mutate", action="store_true")
    args = par.parse_args()
    if True:
        # One identity, two independent output coordinates and no corrections.
        assert rank2(direct_rows([(0, 0, 9)], [1, 2], 9)) == 12
        assert list(lead((9,0,0,0))) == [(0,[1,2])]
        assert rank2(direct_rows([(0, 0, 9), (0, 0, 9)], [1, 2], 9)) == 0
        print("Identity and cancellation controls agree.")
    if not args.base:
        print("Binary leading-block cases", tiny(args.mutate))
        numbers()
