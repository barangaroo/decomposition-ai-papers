"""Exact replay of the checkpoint certificate and the renewal calculation."""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import argparse

if not __debug__:
    raise SystemExit("Refusing -O. Assertions are required.")

HERE = Path(__file__).resolve().parent
SIZE = [0, 3, 7, 16, 32, 64, 128, 256]
A = [Q(n, 10000) for n in [0, 15032, 11875, 10841, 10244, 10151, 10008, 10002]]
E = [Q(n, 10000) for n in [0, 0, 2100, 870, 550, 90, 140, 5]]


def polynomial(x):
    return sum(x**i / factorial(i) for i in range(31))


def parameters():
    # M_0 = 1 for assigning an initial index to a size >= 2.
    for j, m in enumerate([1] + SIZE[1:] + [512, 1024]):
        if j >= 2:
            assert m <= 4 * (1 + ([1] + SIZE[1:])[j-2])
        if 2 <= j <= 7:
            assert A[j] <= A[j-1] * (1 - E[j])
    assert SIZE[-1] == 256 and A[7] == 1 + 2*Q(1, 10000)
    # Power bounds for m=512, raised to m/512 in the proof.
    assert Q(24, 25)**256 <= Q(1, 10000)
    assert (Q(27, 23)*Q(50, 69))**512 <= Q(1, 4*10**8)
    # Cantelli at s >= 100 and the increasing derivative of its margin.
    for s in [100]:
        gap = Q(3, 10)*s-Q(81, 100)
        assert gap**2 > Q(31, 4)*s + Q(57, 10)
        assert 2*Q(3, 10)*gap > Q(31, 4)
    # The weaker "+1" version needs only these moments for every s.
    c = Q(15, 2) - Q(81, 100)
    assert (2*Q(3, 10)*c-Q(31, 4))**2 < 4*Q(3, 10)**2*(c*c-Q(57, 10))


def checkpoint(data):
    i, b, *v = data
    t = i/4
    assert t >= Q(23, 4) and b > 0 and len(v) == 7
    v = [Q(1)] + v + [(Q(25, 6)/t)**r for r in (256, 512)]
    assert all(1 >= a >= c > 0 for a, c in zip(v, v[1:]))
    for j in range(1, 8):
        m, k = SIZE[j], SIZE[j-1]
        K = A[j] * ((1+1/t)**m-1)
        if j == 1:
            theta = (1-1/polynomial(b)-b*v[3]/v[1])/K
            assert theta > 0 and v[1]*polynomial(theta) >= 1, (i, j)
        else:
            tail = A[j]*sum(comb(m, r)/t**r for r in range(k+1, m+1))
            u = E[j]*v[j]
            assert u*u >= u*tail+(1+K)*v[j+2], (i, j)


def moments(rows, column):
    previous, mean, square = Q(1), Q(0), Q(0)
    for row in rows:
        r, p = row[0]/4, row[column]
        assert previous >= p > 0
        mean += (previous-p)*r
        square += (previous-p)*r*r
        previous = p
    mean = (mean+p*r)/(1-p)
    square = (square+p*r*(r+2*mean))/(1-p)
    return mean, square-mean*mean


def short_sums(rows):
    # Evaluate a rigorous lower bound for the CDF at every sample count l <= 2970.
    # Every division rounds down. All coefficients are nonnegative.
    unit = 10**8
    base = 10**6
    last = int(rows[-1][0])
    n = 30*99
    old = [unit]*(n+1)
    minimum = unit
    for s in range(1, 100):
        col = 2 if s % 2 else 3
        weights = []
        prev = base
        for row in rows:
            p = row[col]*base
            assert p.denominator == 1 and p <= prev
            weights.append((int(row[0]), prev-int(p)))
            prev = int(p)
        new = [0]*(n+1)
        for r, weight in weights:
            for a in range(r, n+1):
                new[a] += weight*old[a-r]
        for a in range(n+1):
            if a >= last:
                new[a] += prev*new[a-last]
            new[a] //= base
        assert 2*new[30*s] > unit, s
        minimum = min(minimum, new[30*s])
        old = new
    return Q(minimum, unit)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--file", type=Path, default=HERE/"checkpoints.txt")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    rows = [[Q(x) for x in line.split()] for line in args.file.read_text().splitlines()]
    assert len(rows) == 26 and len(rows[-1]) == 9 and rows[-1][0] == 94
    assert all(row[0].denominator == 1 for row in rows)
    assert all(a[0] < b[0] for a, b in zip(rows, rows[1:]))
    if args.mutate:
        rows[0][3] = Q(1, 3)
    parameters()
    for row in rows:
        checkpoint(row)
    for col, u, v in [(2, Q(8), Q(1341,100)), (3, Q(639,100), Q(205,100))]:
        m, variance = moments(rows, col)
        assert m < u and 0 <= variance < v
        print(f"law {col-1}: mean {m}, variance {variance}")
    worst = short_sums(rows)
    print(f"{len(rows)} checkpoints, analytic tail, 99 finite CDFs >= {worst}, Cantelli beyond")


if __name__ == "__main__":
    main()
