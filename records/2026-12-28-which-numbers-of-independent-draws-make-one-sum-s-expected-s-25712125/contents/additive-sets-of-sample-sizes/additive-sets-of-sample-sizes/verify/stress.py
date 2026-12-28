"""Boundary cases, adaptive thresholds, and a dyadic model of the look-ahead argument."""
from fractions import Fraction as Q
from itertools import product as tuples
from math import ceil, isqrt
from pathlib import Path
import sys
import subprocess

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

from check import compare, product, value


def powers(a, n):
    r = {0: 1}
    for _ in range(n):
        r = product(r, a)
    return r


def controls():
    for name in ("check.py", "verify.py", "stress.py", "products.py", "vertices.py"):
        r = subprocess.run([sys.executable, "-B", "-O", str(Path(__file__).with_name(name))],
                           text=True, capture_output=True)
        assert r.returncode and "Assertions required" in r.stderr
    r = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("check.py")), "--mutate"],
                       text=True, capture_output=True)
    assert r.returncode and "AssertionError" in r.stderr and "1, 'sum'" in r.stderr
    r = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("products.py")), "--mutate"],
                       text=True, capture_output=True)
    assert r.returncode and "AssertionError" in r.stderr and "separation lost" in r.stderr
    # Corrupt the programs themselves: a moved mass must break the literal bound (2),
    # and a zero quotient must be rejected as a zero multiple.
    for name, flag, marker in (("check.py", "--mutate-tail", "left tail (2)"),
                               ("verify.py", "--mutate-tail", "<= (h+2)**n*t**(n+1)"),
                               ("products.py", "--mutate-zero", "zero multiple")):
        r = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name(name)), flag],
                           text=True, capture_output=True)
        assert r.returncode and "AssertionError" in r.stderr and marker in r.stderr, (name, r.stderr[-300:])
    x, y = {0: 5, 2: 45}, {1: 18, 3: 32}
    assert not compare(x, y, 0)
    z = {j: x.get(j, 0)+y.get(j, 0) for j in x.keys() | y.keys()}
    a, b = product(x, z), product(y, z)
    assert compare(a, b, 0)
    for j in range(7):
        assert a.get(j, 0)-b.get(j, 0) == powers(x, 2).get(j, 0)-powers(y, 2).get(j, 0)
    # Raising the probability of Y=1 destroys the exact quadratic contact at 9/4.
    assert 5*81+45 == 18*25 and 5*81+45 < 19*25
    # A coefficient comparison at one threshold alone is insufficient.
    assert value(x, 3, 1) > value(y, 3, 1) and value(x, 2, 1) < value(y, 2, 1)
    print("Optimization refusal, mutated location, adaptive test and coefficient controls confirmed.")


def three_scales():
    # G={2}, gaps 1,3,1,3,..., b(r)=r^2. A common independent noise is 0 or 1.
    def delta(i):
        return Q(1, 2**(14*i))
    def n_at(i):
        return 1 if i % 2 else 3
    factors = []
    for i in range(1, 4):
        n = n_at(i)
        w = 3*max(2, n)+1
        q = Q(1, 2**n)
        t = q * (delta(i+2)/4)**2 / (2**i * 4**n)
        assert delta(i)*w*n < (Q(1) if i == 1 else delta(i-1)/n_at(i-1))/16
        assert 0 < t < Q(1, 8) and t.numerator == 1
        T = t.denominator
        x = {0: 1, 1: T**7, 3: T**9, w: 1}
        y = {0: 1, 2: T**8, w: 1+T**9+T**7-T**8}
        assert compare(powers(x, 2), powers(y, 2), 0)
        factors.append((x, y))
    unit = delta(3)/4
    assert all((delta(j)/(4*unit)).denominator == 1 for j in range(1, 4))
    for i in range(1, 4):
        n = n_at(i)
        upper = int((2*n+Q(1, 2))*delta(i)/unit)
        inner = int((2*n+Q(1, 4))*delta(i)/unit)
        assert upper*unit < 1
        values = []
        for side in (0, 1):
            tables = [powers(block[side], n) for block in factors]
            small = {}
            # Noise terms other than the all-zero word exceed the cutoff.
            for word in tuples(*(law.items() for law in tables)):
                d = sum(int(delta(j)/unit)*a for j, (a, _) in enumerate(word, 1))
                if d > upper:
                    continue
                m = 1
                for _, val in word:
                    m *= val
                small[d] = small.get(d, 0) + m
            values.append(small)
        a, b = values
        ratio = Q(value(a, upper, 0), value(b, inner, 0))
        assert 0 < ratio <= (delta(i+2)/4)**2/2**i
        for p in (0, 1, 2, 3, 8):
            assert value(a, upper, p) < value(b, upper, p)
    print("Dyadic gaps 1, 3, 1 survive all three levels and common discrete noise.")


def separated_components():
    # Finite model of the mixture proof at the two generators, with spatial unit 1/3.
    low_x, low_y = {0: 5, 2: 45}, {1: 18, 3: 32}
    for sides in (1, 2):
        x = dict(low_x)
        y = dict(low_y)
        x[6] = y[174] = (40-sides)*50
        if sides == 2:
            x.update({180-z: p for z, p in low_y.items()})
            y.update({180-z: p for z, p in low_x.items()})
        for n in (1, 2, 3, 5):
            a, b = powers(x, n), powers(y, n)
            assert compare(a, b, 0) == (n in (2, 5))
            if n in (1, 3):
                cut = 1 if n == 1 else 5
                gap = value(a, cut, 0)-value(b, cut, 0)
                assert gap == (-13 if n == 1 else -3061)
                if sides == 2:
                    other = 180*n-1-cut
                    assert value(a, other, 0)-value(b, other, 0) == gap
    print("Low failures and reflected high failures survive finite component mixing.")


def thermal():
    # Work under the central tilt. At r=log 2 both outer tilts have rational weights.
    def mean(counts, direction):
        weighted = [n*Q(2)**(direction*x) for x, n in enumerate(counts)]
        return sum(i*w for i, w in enumerate(weighted))/sum(weighted)
    tested = zeros = equal = 0
    for counts in tuples(range(4), repeat=6):
        total = sum(counts)
        live = [i for i, v in enumerate(counts) if v]
        if len(live) < 2:
            continue
        change = mean(counts, 1)-mean(counts, -1)
        assert change > 0
        balanced = len(live) == 2 and counts[live[0]] == counts[live[1]]
        var = Q(sum(x*x*n for x, n in enumerate(counts)), total)-mean(counts, 0)**2
        w = isqrt(int(4*var))
        if 4*var == w*w:
            rhs = Q(w*(2**w-1), 2**w+1)
            assert change >= rhs and (change == rhs) == balanced
            tested += 1
            equal += int(change == rhs)
        # Equal opposite residues suffice for an exact zero at i*pi/d.
        for d in range(1, 6):
            if all(sum(counts[j::2*d]) == sum(counts[j+d::2*d]) for j in range(d)):
                rhs = Q(d*(2**d-1), 2**d+1)
                assert change >= rhs and (change == rhs) == (balanced and live[1]-live[0] == d)
                zeros += 1
    assert equal == 45 and tested > equal and zeros > equal
    print(f"Tilt checks at log 2 cover {tested} exact half-integer spreads and {zeros} zero conditions.")


def grid():
    # For arbitrary noise the choice of sampling offset matters, including at atoms.
    f = {0: 1, 1: -2, 2: 3}
    for m in range(51):
        width = Q(m, 7)
        alpha = (1+width-int(width))/2
        for z in (0, alpha if alpha <= width else 0, width/2, width):
            j = ceil(z-alpha)
            assert 0 <= j <= int(width)
            for k in range(-1, int(width)+5):
                val = sum(c for l, c in f.items() if l <= k+alpha-z < l+1)
                assert val == f.get(k-j, 0)
    print("Exact rounding into integer bins works at fractional and integral boundaries.")


if __name__ == "__main__":
    controls()
    three_scales()
    separated_components()
    thermal()
    grid()
