"""Computational result 8, second implementation: the same witnesses, rank modulo 101.

Independent of binary_primal.py: the integer vectors are assembled by explicit
Kronecker products of byte strings (factor 0 most significant), the second-order
vectors are formed as sums over ordered pairs of distinct factors, the prime is
101 instead of 3, and elimination pivots on the lowest nonzero coordinate.
A full rank modulo any prime gives a nonzero integral minor, hence the same rank
over the rational and real numbers.  Standard library only.
"""
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

P = 101
TABLES = [bytes((k * x) % P for x in range(256)) for k in range(P)]
# digit -> (point vector, tangent vector), as integers
FACTORS = {"0": ((1, 0), (0, 1)), "1": ((1, 1), (0, 1)),
           "2": ((1, P - 1), (0, 1)), "3": ((0, 1), (1, 0))}


def kron(vectors):
    """Kronecker product of short integer vectors, as bytes modulo P."""
    out = bytes([1])
    for vec in vectors:
        out = b"".join(out.translate(TABLES[c % P]) for c in vec)
    return out


def lane_add(row, k, pivot):
    """row + k * pivot modulo P, lane by lane (each lane sum is at most 200)."""
    total = int.from_bytes(row, "big") + int.from_bytes(pivot.translate(TABLES[k]), "big")
    return total.to_bytes(len(row), "big").translate(TABLES[1])


def vectors(velocity, points):
    d = len(velocity)
    for pt in points:
        w = [FACTORS[t][0] for t in pt]
        dw = [FACTORS[t][1] for t in pt]
        yield kron(w)
        for j in range(d):
            yield kron(w[:j] + [dw[j]] + w[j + 1:])
    w = [FACTORS[t][0] for t in points[0]]
    dw = [FACTORS[t][1] for t in points[0]]
    sign = [1 if s == "+" else P - 1 for s in velocity]
    for j in range(d):
        acc = bytes(1 << d)
        for k in range(d):
            if k != j:
                f = list(w)
                f[j], f[k] = dw[j], dw[k]
                acc = lane_add(acc, sign[k], kron(f))
        yield acc


def rank(rows, width):
    basis = {}
    for row in rows:
        assert len(row) == width
        while True:
            j = len(row) - len(row.lstrip(b"\0"))
            if j == width:
                break
            if j not in basis:
                basis[j] = row.translate(TABLES[pow(row[j], -1, P)])
                break
            row = lane_add(row, P - row[j], basis[j])
    return len(basis)


def check(line, expected_d):
    tag, velocity, *points = line.split()
    d = int(tag)
    assert d == expected_d
    r = (1 << d) // (d + 1)
    assert len(points) == r - 1 and len(velocity) == d and set(velocity) <= set("+-")
    assert all(len(p) == d and set(p) <= set(FACTORS) for p in points)
    observed = rank(vectors(velocity, points), 1 << d)
    assert observed == r * (d + 1) - 1, (d, r, observed)
    return d, r, observed


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("binary_witnesses.txt")
    lines = path.read_text().splitlines()
    assert len(lines) == 10
    for d in range(3, 13):
        print("order %d rank %d boundary rank %d" % check(lines[d - 3], d), flush=True)
    print("binary boundary ranks r(d+1)-1 attained for d = 3..12 (rank modulo 101)")


if __name__ == "__main__":
    main()
