"""Assemble exact t(K7,W)+t(K7,1-W) from gate_count outputs (red, blue).
usage: python3 gate_assemble.py red.txt blue.txt [label]
Prints the exact rational density, the exact ratio to 2^-20 and a decimal."""
import sys
from fractions import Fraction


def load(path):
    terms = []
    with open(path) as f:
        head = f.readline().split()
        n, D = int(head[3]), int(head[5])
        classes = [int(x) for x in f.readline().split()[1:]]
        for line in f:
            p = line.split()
            assert p[0] == "term"
            m = int(p[1]); e = [int(x) for x in p[2:2 + len(classes)]]; c = int(p[2 + len(classes)])
            terms.append((m, e, c))
    return n, D, classes, terms


def colour_density(path):
    n, D, classes, terms = load(path)
    N = 2 ** n
    total = Fraction(0)
    for m, e, c in terms:
        num = 1
        den = 1
        for v, k in zip(classes, e):
            num *= v ** k
            den *= D ** k
        total += Fraction(N, m) * c * Fraction(num, den)
    return n, total / Fraction(N) ** 7


def main():
    n1, tr = colour_density(sys.argv[1])
    n2, tb = colour_density(sys.argv[2])
    assert n1 == n2
    t = tr + tb
    r = t * 2 ** 20
    lab = sys.argv[3] if len(sys.argv) > 3 else ""
    print("label", lab)
    print("t_red =", tr.numerator, "/", tr.denominator)
    print("t_blue =", tb.numerator, "/", tb.denominator)
    print("t =", t.numerator, "/", t.denominator)
    print("ratio =", r.numerator, "/", r.denominator)
    # 40-digit truncated decimal
    q = r.numerator * 10 ** 40 // r.denominator
    s = str(q).rjust(41, "0")
    print("ratio_trunc40 = %s.%s" % (s[:-40], s[-40:]))


if __name__ == "__main__":
    main()
