"""Independently decide the small degree problems by enumerating vertices."""
from itertools import combinations, permutations
from math import prod

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


forms = {"a": [2, -1, 2], "b": [1, -1, 1], "c": [3, -4, 3],
         "d": [2, -1, -1, 2], "e": [3, -5, 3]}


def coefficients(word, ratio):
    f = [1]
    r = 1
    for letter in word:
        v = forms[letter]
        g = [c*r**(len(v)-1-j) for j, c in enumerate(v)]
        padded = [0]*len(g)+f+[0]*len(g)
        f = [sum(a*b for a, b in zip(reversed(g), padded[j+1:j+1+len(g)]))
             for j in range(len(g)+len(f)-1)]
        r *= ratio
    return f


def det(rows):
    n = len(rows)
    return sum((-1)**sum(i > j for k, i in enumerate(p) for j in p[k+1:]) *
               prod(row[i] for row, i in zip(rows, p))
               for p in permutations(range(n)))


def feasible(f, bound, positive_quotient=False):
    # Remove any initial zero coefficients of the quotient, then set q[0]=1.
    k = bound+1-len(f)
    if k < 0:
        return False
    rows = [[f[j-i] if 0 <= j-i < len(f) else 0 for i in range(k+1)]
            for j in range(1, bound+1)]
    if positive_quotient:
        rows.extend([[int(i == j) for j in range(k+1)] for i in range(1, k+1)])
    # Injectivity of multiplication means no line lies in this polyhedron.
    # A nonempty such polyhedron has a vertex. Its active constraints span R^k.
    for active in combinations(rows, k):
        v = [(-1)**i*det([r[:i]+r[i+1:] for r in active]) for i in range(k+1)]
        if not v[0]:
            continue
        if all(v[0]*sum(x*y for x, y in zip(v, row)) >= 0 for row in rows):
            return True
    return False


def main():
    cases = [("a", 3), ("b", 3), ("c", 4), ("d", 5), ("e", 6),
             ("aa", 6), ("ac", 7), ("da", 8), ("cba", 10),
             ("aaaa", 12), ("ea", 9), ("cc", 8), ("bd", 8)]
    for word, degree in cases:
        f = coefficients(word, 1024)
        assert f[0] > 0 and f[-1] > 0
        assert not feasible(f, degree-1), word
        assert feasible(f, degree, positive_quotient=True), word
    f = coefficients("aa", 1)
    assert not feasible(f, 4) and feasible(f, 5, positive_quotient=True)
    print("Integer vertex enumeration confirms five factors, eight products and the square.")


if __name__ == "__main__":
    main()
