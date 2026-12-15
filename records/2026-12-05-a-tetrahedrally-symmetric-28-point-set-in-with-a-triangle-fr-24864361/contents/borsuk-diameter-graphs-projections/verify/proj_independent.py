"""Independent rational checks for rows.json, using elimination and concavity."""

from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


def inverse(matrix):
    size = len(matrix)
    rows = [[Fraction(x) for x in row] + [int(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    for col in range(size):
        pivot = next((i for i in range(col, size) if rows[i][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        rows[col] = [v / rows[col][col] for v in rows[col]]
        for i in range(size):
            if i != col:
                multiplier = rows[i][col]
                rows[i] = [a - multiplier*b for a, b in zip(rows[i], rows[col])]
    return [row[size:] for row in rows]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def compare_roots(x, y, c):
    """Compare sqrt(x)+sqrt(y) to nonnegative c without approximations."""
    delta = c*c - x - y
    if delta < 0:
        return 1
    diff = 4*x*y - delta*delta
    return (diff > 0) - (diff < 0)


def verify_polar(raw_rows, split, denominator, scales):
    rows = [tuple(Fraction(n, denominator) for n in row) for row in raw_rows]
    assert len(rows) == 9
    for p in rows:
        assert dot(p[:split], p[:split]) <= 1 and dot(p[split:], p[split:]) <= 1
    vertices = set()
    for basis in combinations(rows, 4):
        change = inverse(basis)
        if change is None:
            continue
        # By central symmetry one can force the first active inequality to +1.
        for pattern in product([-1, 1], repeat=3):
            signs = (1,) + pattern
            point = tuple(dot(coeff, signs) for coeff in change)
            if all(abs(dot(p, point)) <= 1 for p in rows):
                vertices.add(point)
                vertices.add(tuple(-x for x in point))
    assert vertices
    for point in vertices:
        u, v = point[:split], point[split:]
        for alpha, beta, bound in scales:
            assert compare_roots(alpha**2 * dot(u, u), beta**2 * dot(v, v), bound) <= 0
    return len(vertices)


def verify_strip(scales):
    # The geometric mean is jointly concave. A weight that strictly separates
    # the three corners of a triangle separates its entirety. The two strip
    # boundaries follow grid diagonals when the mesh size is divisible by 3.
    for mesh in (12, 24, 48, 96, 192, 384):
        margin = mesh//3
        permitted = {}
        for i in range(mesh+1):
            for j in range(max(0, i-margin), min(mesh, i+margin)+1):
                permitted[i,j] = {k for k, (alpha, beta, bound) in enumerate(scales)
                                  if compare_roots(2*alpha**2*i*j,
                                                   2*beta**2*(mesh-i)*(mesh-j),
                                                   mesh*bound) > 0}
        covered = 0
        total = 0
        for i, j in product(range(mesh), repeat=2):
            for middle in ((i, j+1), (i+1, j)):
                corners = ((i, j), middle, (i+1, j+1))
                if all(corner in permitted for corner in corners):
                    total += 1
                    if set.intersection(*(permitted[c] for c in corners)):
                        covered += 1
        assert total == 2*(mesh**2-(mesh-margin)**2)
        if covered == total:
            return mesh, total
    raise AssertionError('no certified triangulation')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    data = json.loads(Path(__file__).with_name('rows.json').read_text())
    scales = [(a, b, Fraction(c, data['bound_denominator']))
              for a,b,c in data['planar_bounds']]
    for name, split, weights in [('planar', 2, scales), ('spatial', 3, [(1,1,Fraction(7,5))])]:
        count = verify_polar(data[name], split, data['denominator'], weights)
        print(name, count, 'different polar vertices')
    mesh, triangles = verify_strip(scales)
    print('strip', triangles, 'triangles with mesh', mesh)
    assert Fraction(15, 16) > Fraction(24, 25)**2
