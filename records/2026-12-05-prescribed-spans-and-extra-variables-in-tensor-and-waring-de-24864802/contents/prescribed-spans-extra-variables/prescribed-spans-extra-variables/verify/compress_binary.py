"""Compress a binary tensor expression to its intrinsic factor spaces by matroid union.

Input is a JSON array of terms. Each term is an array of binary factor vectors
encoded as positive integer bit masks. Output includes the disjoint bases,
the compressed terms, and both mode dimensions. Uses only the standard library.
"""
import argparse
import json
from collections import defaultdict, deque
from itertools import product
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def remainder(x, basis):
    for pivot in sorted(basis, reverse=True):
        if x & (1 << pivot):
            x ^= basis[pivot]
    return x


def echelon(vectors):
    basis = {}
    for x in vectors:
        residue = remainder(x, basis)
        if residue:
            basis[residue.bit_length() - 1] = residue
    return basis


def coefficients(terms):
    support = set()
    for term in terms:
        support.symmetric_difference_update(product(*(bits(x) for x in term)))
    return support


def intrinsic_basis(support, mode):
    columns = defaultdict(int)
    for coord in support:
        columns[coord[:mode] + coord[mode + 1:]] |= 1 << coord[mode]
    return echelon(columns.values())


def disjoint_bases(columns):
    """Shortest augmenting paths for the union of the binary column matroids."""
    count = len(columns[0])
    owner = {}
    goal = sum(len(echelon(mode)) for mode in columns)
    while len(owner) < goal:
        groups = [[j for j in owner if owner[j] == i] for i in range(len(columns))]
        bases = [echelon(mode[j] for j in group) for group, mode in zip(groups, columns)]
        smaller = [{k: echelon(mode[j] for j in group if j != k) for k in group}
                   for group, mode in zip(groups, columns)]
        free = [j for j in range(count) if j not in owner]
        parents = dict.fromkeys(free)
        queue = deque(free)
        end = None
        while queue and end is None:
            j = queue.popleft()
            for i, mode in enumerate(columns):
                if i == owner.get(j):
                    continue
                if remainder(mode[j], bases[i]):
                    end = j, i
                    break
                for k in groups[i]:
                    if k not in parents and remainder(mode[j], smaller[i][k]):
                        parents[k] = j, i
                        queue.append(k)
        if end is None:
            raise ValueError("No disjoint quotient bases exist for this expression.")
        while end is not None:
            j, i = end
            owner[j] = i
            end = parents[j]
        for i, mode in enumerate(columns):
            assigned = [mode[j] for j in owner if owner[j] == i]
            assert len(echelon(assigned)) == len(assigned)
    return [[j for j in sorted(owner) if owner[j] == i] for i in range(len(columns))]


def retract(vectors, intrinsic, killed):
    # Track the output of a linear map while constructing its domain basis.
    images, basis = {}, {}
    for x, value in [(x, x) for x in intrinsic.values()] + [(x, 0) for x in killed]:
        for pivot in sorted(basis, reverse=True):
            if x & (1 << pivot):
                x ^= basis[pivot]
                value ^= images[pivot]
        assert x
        pivot = x.bit_length() - 1
        basis[pivot], images[pivot] = x, value

    def project(x):
        value = 0
        for pivot in sorted(basis, reverse=True):
            if x & (1 << pivot):
                x ^= basis[pivot]
                value ^= images[pivot]
        assert x == 0
        return value

    assert all(project(x) == x for x in intrinsic.values())
    assert all(project(x) == 0 for x in killed)
    return [project(x) for x in vectors]


def compress(terms):
    if not terms or not terms[0] or any(len(t) != len(terms[0]) for t in terms):
        raise ValueError("Expected a nonempty list of terms of the same positive order.")
    if any(type(x) is not int or x <= 0 for t in terms for x in t):
        raise ValueError("Each factor must be a positive integer bit mask.")
    support = coefficients(terms)
    if not support:
        raise ValueError("Expected a nonzero tensor.")
    modes = list(zip(*terms))
    intrinsic = [intrinsic_basis(support, i) for i in range(len(modes))]
    columns = [[remainder(x, basis) for x in mode] for mode, basis in zip(modes, intrinsic)]
    assigned = disjoint_bases(columns)
    projected = [retract(mode, basis, [mode[j] for j in group])
                 for mode, basis, group in zip(modes, intrinsic, assigned)]
    compressed = [list(t) for t in zip(*projected) if all(t)]
    assert coefficients(compressed) == support
    assert len(compressed) + sum(map(len, assigned)) <= len(terms)
    return {"dimension_before": [len(echelon(mode)) for mode in modes],
            "intrinsic_dimension": list(map(len, intrinsic)),
            "killed_indices_by_mode": assigned, "terms": compressed}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("expression", type=Path)
    args = parser.parse_args()
    print(json.dumps(compress(json.loads(args.expression.read_text())), indent=2))
