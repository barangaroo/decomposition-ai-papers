"""Exact degree certificates from rational recurrences. No optimizer is used."""
from argparse import ArgumentParser
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


# Each row is cos(angle)*2, expected degree and an optional extra (1+x).
shapes = {
    "a": (F(1, 2), 3, False), "b": (F(1), 3, False),
    "c": (F(4, 3), 4, False), "d": (F(3, 2), 5, True),
    "e": (F(5, 3), 6, False),
}


def times(p, q):
    r = [0]*(len(p)+len(q)-1)
    for j, a in enumerate(p):
        for k, b in enumerate(q):
            r[j+k] += a*b
    return r


def single(label):
    a, n, cubic = shapes[label]
    p = [1, -a, 1]
    if cubic:
        p = times(p, [1, 1])
        q = [1, F(1, 2), 1]
    else:
        # Truncate the inverse series before the first nonpositive entry.
        q = [F(1)]
        while len(q) <= n:
            z = a*q[-1]-(q[-2] if len(q) > 1 else 0)
            if z <= 0:
                break
            q.append(z)
    assert len(p)+len(q)-2 == n and min(q) > 0 and min(times(p, q)) >= 0
    # A homogeneous recurrence killing every shift of p, scaled to be 1 at both ends.
    u = [F(0), F(1)]
    while len(u) < n:
        u.append(a*u[-1]-u[-2])
    second = (1+u[-2])/u[-1]
    def v(k):
        w, z = F(1), second
        if k < 0:
            z = a-z
        for _ in range(abs(k)):
            w, z = z, a*z-w
        return w
    assert v(n-1) == 1 and min(v(k) for k in range(n)) == 1
    return p, q, v, n


def certificate(labels, step, zero_quotient=False):
    rows = [single(k) for k in labels]
    degree = sum(r[-1] for r in rows)
    f = q = [1]
    dual = [0]*degree
    start, weight = 0, F(1)
    for i, (factor, multiplier, v, n) in enumerate(rows):
        scale = F(step)**(2*i)
        if i:
            weight *= F(step)**(1-2*start)
        def substitute(p):
            return [a/scale**j for j, a in enumerate(p)]
        f, q = times(f, substitute(factor)), times(q, substitute(multiplier))
        for j in range(degree):
            dual[j] += weight*scale**j*v(j-start)
        start += n
    if zero_quotient:
        q = [0*c for c in q]
    result = times(f, q)
    assert len(result) == degree+1 and min(result) >= 0 and min(q) >= 0
    # The multiple must be nonzero of exact degree: positive leading coefficients.
    assert q[-1] > 0 and result[-1] > 0 and any(result), (labels, "zero multiple")
    # No nonzero nonnegative vector can be orthogonal to a strictly positive one.
    assert min(dual) > 0, (labels, "separation lost")
    for k in range(degree-len(f)+1):
        assert sum(c*dual[j+k] for j, c in enumerate(f)) == 0
    return degree


def main():
    parser = ArgumentParser()
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    parser.add_argument("--mutate-zero", action="store_true")
    args = parser.parse_args()
    if args.base:
        assert [certificate(s, 1) for s in shapes] == [3, 3, 4, 5, 6]
        print("Individual factors have least degrees 3, 3, 4, 5, 6.")
        return
    a = [1, F(-1, 2), 1]
    square = times(a, a)
    assert min(square) < 0 and min(times(square, [1, 1])) >= 0
    tests = {"aa": 6, "ac": 7, "da": 8, "cba": 10,
             "aaaa": 12, "ea": 9, "cc": 8, "bd": 8}
    step = 1 if args.mutate else 32
    for labels, expected in tests.items():
        assert certificate(labels, step, args.mutate_zero) == expected
    print("Eight separated products meet matching positive dual certificates.")
    print("The coincident square needs degree 5 instead of 6.")


if __name__ == "__main__":
    main()
