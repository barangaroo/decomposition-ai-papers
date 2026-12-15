"""Choose explicit query sets, verify their span and character coverage."""
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
DISC = HERE.parents[2]
MANIFEST = DISC / "campaigns/x35-code-matroid-conjectures/data/code_classifications_manifest.json"


def field(q):
    if q == 4:
        add = [[x ^ y for y in range(4)] for x in range(4)]
        mul = [[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]]
    else:
        add = [[(x+y)%q for y in range(q)] for x in range(q)]
        mul = [[(x*y)%q for y in range(q)] for x in range(q)]
    return np.array(add, dtype=np.uint8), np.array(mul, dtype=np.uint8)


def words(coefs, matrix, add, mul):
    out = np.zeros((len(coefs), len(matrix[0])), dtype=np.uint8)
    for j, row in enumerate(matrix):
        out = add[out, mul[coefs[:,j,None], row]]
    return out


def greedy(checks, add, mul, q):
    basis = {}
    chosen = []
    for index, row in enumerate(checks):
        v = row.copy()
        for p in sorted(basis):
            if v[p]:
                negative = int(np.where(add[v[p]]==0)[0][0])
                v = add[v, mul[negative, basis[p]]]
        if np.any(v):
            p = int(np.flatnonzero(v)[0])
            inv = np.where(mul[v[p]] == 1)[0][0]
            basis[p] = mul[inv, v]
            chosen.append(index)
    return chosen


def books(item, q):
    G, H = np.array(item["G"]), np.array(item["H"])
    k,n = G.shape
    coefs = np.array(list(product(range(q), repeat=k)), dtype=np.uint8)
    add, mul = field(q)
    primal, dual = (words(coefs, x, add, mul) for x in (G,H))
    assert np.min(np.count_nonzero(primal[1:], axis=1)) == k
    assert np.min(np.count_nonzero(dual[1:], axis=1)) == k
    lines = {}
    for row in dual[np.count_nonzero(dual,axis=1)==k]:
        supp = tuple(np.flatnonzero(row))
        lines.setdefault(supp, row)
    keys = sorted(lines)
    assert len(greedy([lines[key] for key in keys], add, mul, q)) == k
    prefix = []
    if q == 3:
        # The four hexads containing a chosen tetrad have normals on one pencil.
        for tetrad in combinations(range(n), 4):
            candidates = [S for S in keys if set(tetrad).issubset(S)]
            if len(candidates) != 4:
                continue
            if len(greedy([lines[S] for S in candidates], add, mul, q)) != 4:
                continue
            normals = [coefs[np.flatnonzero(np.all(primal[:,S] == 0, axis=1))[1]]
                       for S in candidates]
            if len(greedy(normals, add, mul, q)) == 2:
                prefix = candidates
                break
        assert len(prefix) == 4
    keys = prefix + [S for S in keys if S not in prefix]
    checks = [lines[S] for S in keys]
    queries = [keys[i] for i in greedy(checks, add, mul, q)]
    assert len(queries) == k
    if not prefix:
        # G is systematic for these supports. Independently test its information set.
        assert len(np.unique(primal[:,:k], axis=0)) == q**k
        queries.append(tuple(range(k)))
    union = np.zeros(len(coefs), dtype=bool)
    for S in queries:
        chars = words(coefs, G[:,S].T, add, mul)
        indices = chars @ (q**np.arange(k-1,-1,-1))
        union[indices] = True
    assert union.all()
    return [[int(i)+1 for i in S] for S in queries]


if __name__ == "__main__":
    datasets = json.loads(MANIFEST.read_text())["datasets"]
    results = {}
    for dataset in datasets:
        name = dataset["dataset_id"]
        if name not in {"12_6_6_q5", "12_6_6_q3", "10_5_5_q4", "12_6_6_q4"}:
            continue
        results[name] = {c["name"]: books(c, dataset["q"]) for c in dataset["classes"]}
        print(name, len(results[name]), sorted({len(v) for v in results[name].values()}))
    (HERE/"queries.json").write_text(json.dumps(results, indent=1)+"\n")
