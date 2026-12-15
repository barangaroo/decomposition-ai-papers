"""Independent finite-difference and complementary-wedge check for the cubic witness."""

from itertools import combinations, combinations_with_replacement, product


def polynomial(v):
    x, y, z, u, w, a, b, c = v
    return x*u*u+y*u*w+z*w*w+a**3+b**3+c**3+u*a*b+w*b*c


def mixed(i, j, k):
    value = 0
    for selected in product((0, 1), repeat=3):
        v = [0]*8
        for index, use in zip((i, j, k), selected):
            v[index] += use
        value += (-1)**(3-sum(selected))*polynomial(v)
    return value


def pivots(rows, prime=101):
    basis = []
    row_ids = []
    minor = 1
    for row_id, row in enumerate(rows):
        v = [c % prime for c in row]
        for col, pivot in basis:
            if v[col]:
                m = v[col]
                v = [(a-m*b) % prime for a,b in zip(v,pivot)]
        col = next((i for i, c in enumerate(v) if c), None)
        if col is None:
            continue
        m = v[col]
        basis.append((col, [x*pow(m,-1,prime) % prime for x in v]))
        row_ids.append(row_id)
        minor = minor*m % prime
    return row_ids, [col for col,_ in basis], minor


def main():
    tensor = {(i,j,k): mixed(i,j,k) for i,j,k in product(range(8), repeat=3)}
    # Pair the output exterior cube with its complementary exterior square.
    pairs = list(combinations(range(3,8), 2))
    labels = list(product(range(8), pairs))
    rows = []
    for i, pair in labels:
        row = []
        for j, other in labels:
            order = pair + other
            omitted = set(range(3,8)).difference(order)
            if len(omitted) != 1:
                row.append(0)
                continue
            k, = omitted
            order += (k,)
            inversions = sum(x>y for x,y in combinations(order,2))
            row.append((-1)**inversions*tensor[i,j,k])
        rows.append(row)
    row_ids, col_ids, det = pivots(rows)
    assert len(row_ids) == 58 and len(col_ids) == 58 and det != 0
    print('Projected Koszul minor of size 58, determinant mod 101:', det)
    print('Rows:', row_ids)
    print('Columns:', col_ids)

    # Compare the space of gradients of F with every cubic gradient over F_101.
    # A cubic G gives eight quadratic rows; requiring each row to lie in
    # span(gradient F) imposes the pairings with its right nullspace.
    quad = list(combinations_with_replacement(range(8),2))
    cubic = list(combinations_with_replacement(range(8),3))
    grad = [[tensor[i,j,k] for j,k in quad] for i in range(8)]
    row_ids, cols, _ = pivots(grad)
    assert len(row_ids) == 8
    # Solve the annihilator equations by RREF on the pivot-column basis.
    for index, pivot_col in enumerate(cols):
        swap = next(i for i in range(index,8) if grad[i][pivot_col] % 101)
        grad[index], grad[swap] = grad[swap], grad[index]
        inv = pow(grad[index][pivot_col] % 101,-1,101)
        grad[index] = [x*inv % 101 for x in grad[index]]
        for i in range(8):
            if i == index:
                continue
            m = grad[i][pivot_col]
            grad[i] = [(a-m*b) % 101 for a,b in zip(grad[i], grad[index])]
    equations = []
    for free in sorted(set(range(len(quad)))-set(cols)):
        relation = [0]*len(quad)
        relation[free] = 1
        for i,col in enumerate(cols):
            relation[col] = -grad[i][free]
        for idx in range(8):
            row = [0]*len(cubic)
            for coeff, pair in zip(relation,quad):
                row[cubic.index(tuple(sorted((idx,)+pair)))] += coeff
            equations.append(row)
    assert len(pivots(equations)[0]) == 115
    assert len(cubic)-115 == 5
    print('First flattening rank 8, dimension of cubic gradient space 5 mod 101')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    main()
