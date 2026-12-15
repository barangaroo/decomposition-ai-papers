#!/usr/bin/env python3
"""Gate check of the sphere-packing arithmetic behind 'two Frobenius orbits cannot suffice for prime n>=79'."""
from math import comb
def isprime(n): return n > 1 and all(n % p for p in range(2, int(n**0.5) + 1))
J = lambda n: (n - 3) // 4
single = [n for n in range(5, 601, 2) if comb(2*n, J(n)) > 2**n]
vol = [n for n in range(5, 601, 2) if sum(comb(2*n, i) for i in range(J(n) + 1)) > 2**n]
assert all(n in single for n in range(79, 601, 2)), 'single-binomial test fails somewhere >=79'
print('odd n<79 passing single-binomial test:', [n for n in single if n < 79])
print('primes <79 ruled out by full sphere-volume test:', [n for n in vol if n < 79 and isprime(n)])
print('odd n >= 79 up to 600: binom(2n, floor((n-3)/4)) > 2^n for all')
