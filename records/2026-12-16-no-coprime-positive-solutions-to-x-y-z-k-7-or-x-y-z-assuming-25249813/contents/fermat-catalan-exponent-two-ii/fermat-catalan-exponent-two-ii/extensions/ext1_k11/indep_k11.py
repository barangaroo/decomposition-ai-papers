#!/usr/bin/env python3
"""Independent cross-check of k11_sieve at single z, including z in the range where k11_sieve uses
its modulus-29 CRT level (z >= 1820). Builds indep_k11.c, runs it, checks every candidate exactly
(x^2 = z^k - y^3, gcd(y, z) = 1), and asserts the solution sets:
  positive controls  k=7: z=65 -> y=1414, z=113 -> y=9262;  k=9: z=2 -> y=7
  k=11: no solution for each tested z.
The program has a different structure from k11_sieve (residue bitmap, then direct tests). Its moduli are
5, 7, 11, 13, 37, 41 and the primes 43..97; it never uses 2, 3, 29 or 31, so a fault confined to the
k11_sieve CRT classes modulo 2^6, 3^3, 29 or 31 cannot repeat here. (k11_sieve also uses 5..23 in its CRT
levels and 37..149 in its secondary filters, so those moduli are shared.)
Usage: python3 indep_k11.py [z ...]   (default z: 700 1821 2000). Refuses python -O."""
import sys
if not __debug__:
    raise SystemExit("REFUSED: indep_k11.py must not run under python -O")
import math, os, subprocess, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__))
NT = os.cpu_count() or 8

def icbrt(n):
    r = int(round(n ** (1 / 3)))
    while r ** 3 > n: r -= 1
    while (r + 1) ** 3 <= n: r += 1
    return r

def run(binp, k, z):
    zk = z ** k
    yhi = icbrt(zk - 1)
    t = time.time()
    out = subprocess.run([binp, str(k), str(z), str(yhi), str(NT)], capture_output=True, text=True, check=True).stdout.split()
    sols = []
    for s in out:
        y = int(s)
        assert 1 <= y <= yhi
        d = zk - y ** 3
        x = math.isqrt(d)
        if x > 0 and x * x == d and math.gcd(y, z) == 1:
            sols.append((x, y))
    print(f"[indep] k={k} z={z} y_hi={yhi} candidates={len(out)} solutions={sols} ({time.time() - t:.1f}s)", flush=True)
    return sorted(y for _, y in sols)

def main():
    zs = [int(a) for a in sys.argv[1:]] or [700, 1821, 2000]
    d = tempfile.mkdtemp()
    binp = os.path.join(d, "indep_k11")
    subprocess.run(["cc", "-std=c99", "-O3", "-Wall", "-Wextra", "-Werror", "-pthread", os.path.join(HERE, "indep_k11.c"), "-o", binp], check=True)
    assert run(binp, 7, 65) == [1414]
    assert run(binp, 7, 113) == [9262]
    assert run(binp, 9, 2) == [7]
    for z in zs:
        assert run(binp, 11, z) == [], z
    print(f"[indep] controls found; no solution of x^2 + y^3 = z^11 for z in {zs}")

main()
