"""Independent finite checks for the binary compressor. Run with python3."""
from itertools import combinations, product
from random import Random

from compress_binary import compress, disjoint_bases


def span(vectors):
    result = {0}
    for x in vectors:
        result |= {x ^ y for y in result}
    return result


def brute_bases(columns):
    options = []
    for mode in columns:
        full = span(mode)
        rank = len(full).bit_length() - 1
        options.append([set(chosen) for chosen in combinations(range(len(mode)), rank)
                        if span(mode[j] for j in chosen) == full])
    return any(sum(map(len, groups)) == len(set().union(*groups))
               for groups in product(*options))


def check_pack(columns):
    possible = brute_bases(columns)
    try:
        groups = disjoint_bases(columns)
    except ValueError:
        assert not possible, columns
        return False
    assert possible and len(groups) == len(columns)
    assert len(set().union(*map(set, groups))) == sum(map(len, groups))
    for mode, group in zip(columns, groups):
        assert 2 ** len(group) == len(span(mode))
        assert span(mode[j] for j in group) == span(mode)
    return True


def tensor(terms, dims):
    return {coord for coord in product(*(range(d) for d in dims))
            if sum(all((x >> j) & 1 for x, j in zip(term, coord)) for term in terms) % 2}


def check_tensor(terms):
    dims = [max(mode).bit_length() for mode in zip(*terms)]
    target = tensor(terms, dims)
    intrinsic = []
    for i, d in enumerate(dims):
        fibers = {}
        for coord in target:
            idx = coord[:i] + coord[i+1:]
            fibers[idx] = fibers.get(idx, 0) + 2 ** coord[i]
        intrinsic.append(span(fibers.values()))
    result = compress(terms)
    assert tensor(result["terms"], dims) == target
    killed = set()
    images = []
    for i, group in enumerate(result["killed_indices_by_mode"]):
        ambient = span(term[i] for term in terms)
        inner = intrinsic[i]
        kernel = span(terms[j][i] for j in group)
        assert not killed.intersection(group)
        killed.update(group)
        assert len(kernel) == 2 ** len(group) and kernel & inner == {0}
        assert len(kernel) * len(inner) == len(ambient)
        images.append({x ^ y: x for x in inner for y in kernel})
        assert len(ambient) == 2 ** result["dimension_before"][i]
        assert len(inner) == 2 ** result["intrinsic_dimension"][i]
        assert all(term[i] in inner for term in result["terms"])
    projected = [[images[i][x] for i, x in enumerate(term)] for term in terms]
    assert [t for t in projected if all(t)] == result["terms"]
    assert len(result["terms"]) + len(killed) <= len(terms)
    return len(killed)


def main():
    rng = Random(6148)
    exhaustive = [0, 0]
    for flat in product(range(4), repeat=6):
        exhaustive[check_pack((flat[:3], flat[3:]))] += 1
    sampled = [0, 0]
    for _ in range(3000):
        m, n = rng.randint(1, 4), rng.randint(1, 8)
        cols = [[rng.randrange(2 ** d) for _ in range(n)]
                for d in [rng.randint(0, 3) for _ in range(m)]]
        sampled[check_pack(cols)] += 1
    # Greedy chooses index i for mode i until the final index (usable only
    # in mode 0). The unique solution then relocates every earlier index.
    for n in range(3, 11):
        columns = [[int((j < n-1 and i in (j, j+1)) or (j == n-1 and i == 0))
                    for j in range(n)] for i in range(n)]
        assert disjoint_bases(columns) == [[n-1]] + [[i] for i in range(n-1)]
    killed = 0
    for _ in range(250):
        m = rng.randint(2, 4)
        terms = [list(t) for t in rng.sample(list(product((1, 2), repeat=m)), rng.randint(1, 5 if m>2 else 4))]
        dims = [2] * m
        for _ in range(rng.randint(1, 6)):
            i, j = rng.randrange(m), rng.randrange(len(terms))
            extra = (1 << dims[i]) | rng.randrange(1 << dims[i])
            dims[i] += 1
            added = terms[j].copy()
            added[i] = extra
            terms[j][i] ^= extra
            terms.append(added)
        # Obscure obvious coordinate subspaces by elementary GF(2) shears.
        for i, d in enumerate(dims):
            for _ in range(2*d):
                a, b = rng.sample(range(d), 2)
                for t in terms:
                    if t[i] & (1 << a):
                        t[i] ^= 1 << b
        rng.shuffle(terms)
        killed += check_tensor(terms)
    print("4096 exhaustive packings [infeasible, feasible]", exhaustive)
    print("3000 seeded packings [infeasible, feasible]", sampled)
    print("8 forced exchange chains, 250 decompositions, assigned eliminations", killed)


if __name__ == "__main__":
    main()
