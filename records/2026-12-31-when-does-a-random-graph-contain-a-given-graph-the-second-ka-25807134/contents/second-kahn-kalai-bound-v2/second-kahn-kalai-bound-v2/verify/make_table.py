"""Construct the checkpoint bounds from the chosen caps, losses, times and tilts."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from math import comb, ceil
from pathlib import Path
import argparse

if not __debug__:
    raise SystemExit("Refusing -O. Assertions are required.")

# The search chose only these parameters. See WORKSHEET.md.
CHECKS = [(23,1),(24,1),(25,2),(26,2),(27,2),(28,2),(29,3),(30,3),
          (31,3),(32,3),(34,4),(36,4),(38,4),(40,4),(42,5),(44,5),
          (48,5),(52,6),(56,6),(59,6),(63,7),(69,7),(74,7),(80,8),
          (84,8),(94,8)]
SIZE = [0,3,7,16,32,64,128,256]
LOSS = [F(x,10000) for x in (0,0,2100,870,550,90,140,5)]


def bisect(bound, admits):
    """First admissible positive numerator, by monotonicity."""
    lo, hi = 0, bound
    assert admits(hi)
    while hi-lo > 1:
        m = (lo+hi)//2
        if admits(m):
            hi = m
        else:
            lo = m
    return hi


def poly(x):
    out = F(1)
    for d in range(30, 0, -1):
        out = 1 + out*x/d
    return out


def generate(i, b, a):
    t = F(i,4)
    v = [None]*8 + [(F(25,6)/t)**r for r in (256,512)]
    for j in range(7,1,-1):
        m = SIZE[j]
        tail = a[j]*sum(comb(m,r)/t**r for r in range(SIZE[j-1]+1,m+1))
        cost = (1+a[j]*((1+1/t)**m-1))*v[j+2]
        def fits(p):
            z = p*LOSS[j]
            return p >= v[j+1] and z*(z-tail) >= cost
        # Tighten the decimal scale before rounding the positive root upward.
        den = 1000
        while fits(F(100,den)):
            den *= 10
        v[j] = F(bisect(1000, lambda u: fits(F(u,den))),den)

    K = a[1]*((1+1/t)**3-1)
    numerator = 1-1/poly(F(b))-F(1,2000)
    def full_hit(u):
        p = F(u,1000)
        z = (numerator-b*v[3]/p)/K
        return p >= v[2] and z > 0 and p*poly(z) >= 1
    v[1] = F(bisect(1000,full_hit),1000)
    return [F(i), F(b)] + v[1:8]


def entry(x):
    # Each chosen bound terminates, with at most three significant digits.
    with localcontext() as ctx:
        ctx.prec = 12
        value = Decimal(x.numerator)/Decimal(x.denominator)
        assert F(value) == x
        if value.adjusted() >= -4:
            return format(value, "f")
        exponent = value.adjusted()
        return f"{value.scaleb(-exponent):f}e{exponent:03d}"


def run():
    args = argparse.ArgumentParser()
    modes = args.add_mutually_exclusive_group()
    modes.add_argument("--mutate", action="store_true")
    modes.add_argument("--emit", action="store_true", help="print the table without reading any file")
    opts = args.parse_args()
    a = [None]*7 + [F(5001,5000)]
    for j in range(6,0,-1):
        a[j] = F(ceil(a[j+1]*10000/(1-LOSS[j+1])),10000)
    out = [generate(i,b,a) for i,b in CHECKS]
    if opts.emit:
        for row in out:
            print(*(entry(x) for x in row))
        return
    print("Prefactors x 10000:", [int(x*10000) for x in a[1:]])
    path = Path(__file__).with_name("checkpoints.txt")
    table = [list(map(F,s.split())) for s in path.read_text().splitlines()]
    if opts.mutate:
        table[0][2] -= F(1,1000)
    assert len(out) == len(table)
    diffs = [(i,j,got,want) for i,(row,ref) in enumerate(zip(out,table))
             for j,(got,want) in enumerate(zip(row,ref)) if got != want]
    assert out == table, diffs[:4]
    print("Reconstructed all 26 rows without floating point.")


if __name__ == "__main__":
    run()
