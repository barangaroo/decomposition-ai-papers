"""Exact finite examples. Cubical chain ranks over the two-element field."""
if not __debug__:
    raise SystemExit("Verification requires assertions")
import itertools
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
V = json.loads((ROOT / 'values.json').read_text())
G = json.loads((ROOT / 'verify' / 'boxes.json').read_text())


def parity(n):
    return bin(n).count('1') % 2


def mask_test(n):
    even = [s for s in range(1 << n) if not parity(s)]
    odd = [s for s in range(1 << n) if parity(s)]
    all_bits = (1 << n) - 1
    assert len(even) == len(odd) == 1 << (n-1)
    for subset in range(all_bits):
        a = Counter(s & subset for s in even)
        b = Counter(s & subset for s in odd)
        assert a == b
        assert sum(a.values()) == len(even)
        assert len(a) == 1 << bin(subset).count('1')
        assert len(set(a.values())) == 1
    assert set(even).isdisjoint(odd)
    misses = sum(not (s & all_bits) for s in even) - sum(not (s & all_bits) for s in odd)
    assert misses == 1
    return all_bits


def make_cells(rectangles, planes):
    """Closed rectangles, then optional vertical extrusion with full end sheets."""
    cells = [set() for _ in range(4)]

    def fill(b):
        # Encode a point i by 2i, unit open interval (i,i+1) by 2i+1.
        for c in itertools.product(*(range(2*a, 2*b+1) for a, b in b)):
            cells[sum(i % 2 for i in c)].add(c)

    for a, b, c, d in rectangles:
        fill([(a, c), (b, d), (0, max(0, planes-1))])
    if planes:
        x1, y1 = (min(a[i] for a in rectangles) for i in (0, 1))
        x2, y2 = (max(a[i] for a in rectangles) for i in (2, 3))
        for z in range(planes):
            fill([(x1, x2), (y1, y2), (z, z)])
    return cells


def rank(rows, cols):
    indices = {x: i for i, x in enumerate(sorted(rows))}
    basis = {}
    for cell in sorted(cols):
        bits = 0
        for i, a in enumerate(cell):
            if a % 2:
                for delta in (-1, 1):
                    idx = indices[cell[:i]+(a+delta,)+cell[i+1:]]
                    bits ^= 1 << idx
        while bits:
            pivot = bits.bit_length()-1
            if pivot not in basis:
                basis[pivot] = bits
                break
            bits ^= basis[pivot]
    return len(basis)


def betti(rectangles, planes=0):
    cells = make_cells(rectangles, planes)
    boundary = [0]+[rank(rows, cols) for rows, cols in zip(cells, cells[1:])]+[0]
    result = tuple(len(c)-boundary[i]-boundary[i+1] for i, c in enumerate(cells))
    assert all(v >= 0 for v in result)
    assert result[-1] == 0
    return result[:3]


def records():
    for probes in range(8):
        for mask in range(4):
            rect = [G['base']]
            rect += [G[key] for i, key in enumerate(['left', 'right']) if (mask >> i) & 1]
            rect += [a for i, a in enumerate(G['probes']) if (probes >> i) & 1]
            b = betti(rect)
            assert b[2] == 0 and b[0] >= 1
            lifted = []
            for m in range(1, int(V['PLANES'])+1):
                b_new = betti(rect, m)
                assert b_new == (1, (m-1)*(b[0]-1), (m-1)*b[1])
                lifted.append(b_new)
            yield probes, mask, b, lifted


def main():
    total = sum(mask_test(n) for n in range(2, int(V['MAXBITS'])+1))
    print('proper subsets with equal projections', total)
    data = list(records())
    assert len(data) == int(V['CATEGORIES'])
    assert G['right'][0]-G['left'][2] > int(V['RANGE'])
    print('rectangle cases', len(data), 'and lifts', len(data)*int(V['PLANES']))
    for p in range(8):
        change = tuple(sum((-1)**parity(s)*b[i] for t, s, b, _ in data if t == p) for i in range(2))
        assert change == ((1, 1) if p == 7 else (0, 0))
    for i in range(2):
        a, b = (Fraction(sum(b[i] for _, s, b, _ in data if parity(s) == bit), len(data)//2) for bit in range(2))
        assert a-b == Fraction(V['GAP'])
        print('degree', i, 'even', a, 'odd', b, 'gap', a-b)
    assert [b for t, s, b, _ in data if t == 7] == [(2,0,0),(1,0,0),(1,0,0),(1,1,0)]
    print('all-probe profiles', [b[:2] for t, s, b, _ in data if t == 7])


if __name__ == '__main__':
    main()
