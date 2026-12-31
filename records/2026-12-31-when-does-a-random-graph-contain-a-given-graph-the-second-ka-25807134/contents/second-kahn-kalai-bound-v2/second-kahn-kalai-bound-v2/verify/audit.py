"""Independent arithmetic audit. Only the displayed data are shared with verify.py."""
from decimal import Decimal
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Refusing -O. Assertions are required.")


def log_upper(number):
    # log(number) after binary range reduction. Bound the tail geometrically.
    def partial(y):
        z = (y-1)/(y+1)
        assert 0 <= z <= F(1, 3)
        answer = 0
        for k in range(1, 20, 2):
            answer += z**k / k
        return 2*(answer + z**21/(21*(1-z*z)))

    power = 0
    while number > 2:
        power += 1
        number /= 2
    return power*partial(F(2)) + partial(number)


def audit_checks(table):
    levels = {
        3:   ("1.5032", None),
        7:   ("1.1875", ".21"),
        16:  ("1.0841", ".087"),
        32:  ("1.0244", ".055"),
        64:  ("1.0151", ".009"),
        128: ("1.0008", ".014"),
        256: ("1.0002", ".0005"),
    }
    assert 2*24**256*10**4 < 2*25**256
    assert 4*10**8*1350**512 < 1587**512
    # e >= sum_{i=0}^6 1/i!, so e^(-1) < .368.
    assert F(1957, 720)*F(46, 125) > 1
    assert len(table) == 26 and [row[0] for row in table] == sorted(set(row[0] for row in table))
    assert table[0][0] == 23 and table[-1][0] == 94

    for line in table:
        ticks, exponent, *bounds = line
        assert ticks.denominator == exponent.denominator == 1 and exponent >= 1
        ticks, exponent = int(ticks), int(exponent)
        assert len(bounds) == 7
        v = dict(zip(levels, bounds))
        # At m=512, (25/(6t))^(m/2) is the square of the m=256 expression.
        v[512] = F(50, 3*ticks)**256
        v[1024] = v[512]*v[512]
        assert F(1) > bounds[0] and v[1024] > 0
        assert list(v.values()) == sorted(v.values(), reverse=True)
        sizes = list(v)
        for j, (m, (a, e)) in enumerate(levels.items()):
            a = F(a)
            # Calculate the polynomial via repeated multiplication of 1+4z/i.
            poly = [1]
            for _ in range(m):
                left = [ticks*p for p in poly]+[0]
                right = [0]+[4*p for p in poly]
                poly = [x+y for x, y in zip(left, right)]
            scale = poly[0]
            assert sum(poly) == (ticks+4)**m
            increment = a*sum(poly[1:])/scale
            child = v[sizes[j+2]]
            if e is None:
                cost = increment*log_upper(1/v[m]) + exponent*child/v[m]
                assert cost + F(46, 125)**exponent < 1, (ticks, m)
            else:
                previous = sizes[j-1]
                retained = 1-F(e)
                assert a/retained <= F(levels[previous][0])
                threshold = F(e)*v[m]
                tail = a*sum(poly[previous+1:])/scale
                assert (threshold-tail)*threshold/(1+increment) >= child, (ticks, m)
    for m, next_m in [(2, 9), (4, 17), (8, 33), (17, 69), (33, 133)]:
        rank = lambda z: next(i for i, c in enumerate(sizes) if c >= z)
        assert next_m == 4*m+1 and rank(next_m) >= rank(m)+2


def law(table, col):
    survival = []
    prob = {}
    tail = F(1)
    for row in table:
        duration = int(row[0])
        survival.extend([tail]*(duration-len(survival)))
        prob[duration] = tail-row[col]
        tail = row[col]
    assert sum(prob.values())+tail == 1 and min(prob.values()) >= 0 and 0 < tail < 1
    raw = sum(survival)/(1-tail)
    second = (sum((2*i+1)*p for i,p in enumerate(survival)) + 2*len(survival)*tail*raw)/(1-tail)
    assert raw/4 < [F(8), F("6.39")][col-2]
    assert (second-raw*raw)/16 < [F("13.41"), F("2.05")][col-2]
    return prob, tail


def exact_renewals(laws):
    # Factor the generating functions into one successful block per stage
    # and any number of failed full blocks. Count the latter by stars and bars.
    unit = 10**6
    def scaled(x):
        y = x*unit
        assert y.denominator == 1
        return int(y)
    def arrangements(stages, failures):
        return comb(stages+failures-1, failures) if failures else 1

    (pa, a), (pb, b) = laws
    R = max(pa)
    assert min(pa) == min(pb) == 23 and R == max(pb) == 94
    a, b = map(scaled, (a, b))
    coeff = {0: 1}
    peak = 7*99
    worst = F(1)
    for s in range(1, 100):
        new = {}
        for length, p in (pa if s % 2 else pb).items():
            weight = scaled(p)
            for j, f in coeff.items():
                pos = length-23+j
                if pos <= peak:
                    new[pos] = new.get(pos, 0) + weight*f
        coeff = new
        covered = F(0)
        for z in range(7*s//R+1):
            paths = sum(arrangements((s+1)//2, k)*a**k *
                        arrangements(s//2, z-k)*b**(z-k) for k in range(z+1))
            admissible = sum(f for j,f in coeff.items() if j <= 7*s-R*z)
            covered += F(paths*admissible, unit**(s+z))
        assert F(33, 50) < covered <= 1, s
        worst = min(worst, covered)
    return worst


def main():
    path = Path(__file__).with_name("checkpoints.txt")
    if "--file" in sys.argv:
        path = Path(sys.argv[sys.argv.index("--file")+1])
    table = [[F(Decimal(x)) for x in row.split()] for row in path.read_text().splitlines()]
    if "--mutate" in sys.argv:
        table[-1][-1] /= 2
    audit_checks(table)
    p = exact_renewals([law(table, 2), law(table, 3)])
    # For s >= 100 the mean gap exceeds .29s and the variance is below 7.81s.
    assert F(".3") - F(".81")/100 > F(".29")
    assert F(".29")**2*100 > F("7.81") > F("7.75")+F("5.7")/100
    assert (F("8")+F("6.39"))/2 < F("7.2") and (8-F("6.39"))/2 < F(".81")
    assert (F("13.41")+F("2.05"))/2 < F("7.75") and (F("13.41")-F("2.05"))/2 < F("5.7")
    print("26 rows via polynomial products and logarithm bounds. Tail and moments checked.")
    print(f"99 exact distribution sums. Minimum CDF, rounded down: {p*10**8 // 1}/10^8")


if __name__ == "__main__":
    main()
