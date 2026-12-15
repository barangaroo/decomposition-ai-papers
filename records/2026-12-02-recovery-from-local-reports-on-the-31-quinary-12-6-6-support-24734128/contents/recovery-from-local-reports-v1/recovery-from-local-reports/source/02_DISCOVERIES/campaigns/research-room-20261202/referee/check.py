"""Independent finite-field tests for half-system tomography and stability."""
from itertools import combinations_with_replacement, product
from pathlib import Path
import json

import numpy as np

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[3]
CODES = LAB / "02_DISCOVERIES/results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"
PHASES = LAB / "02_DISCOVERIES/campaigns/discovery-web-20261201/formal/quadratic_phases.json"
QUERIES = LAB / "02_DISCOVERIES/campaigns/concept-links-20261202/crosslab/queries.json"


def rank(rows, width=12):
    a = np.array(rows, dtype=int).reshape(-1, width).copy() % 5
    i = 0
    for j in range(width):
        valid = np.flatnonzero(a[i:, j])
        if not len(valid):
            continue
        p = i + valid[0]
        a[[i,p]] = a[[p,i]]
        a[i] = a[i] * pow(int(a[i,j]), -1, 5) % 5
        a[i+1:] = (a[i+1:] - a[i+1:,j,None]*a[i]) % 5
        i += 1
    return i


def calculate(item, phase, menu, messages):
    name = item["name"]
    G = np.array(item["G"])
    words = messages @ G % 5
    patterns = (words != 0) @ (2**np.arange(12))
    W = np.count_nonzero(words,axis=1)
    shifts = {}
    for j in np.flatnonzero(W == 6):
        shifts.setdefault(patterns[j], []).append(j)
    assert len(shifts) == item["num_S6"]

    # Direct dimensions of the local conditional sums on each displacement.
    rows = 5**6
    no_coherence = True
    B = np.zeros((6,6),dtype=int)
    for (i,j),v in zip(combinations_with_replacement(range(6),2),phase):
        B[i,j] += v
        B[j,i] += v
    for supp, offsets in shifts.items():
        A = [i for i in range(12) if supp>>i&1]
        images = words[:,A]
        null_idx = np.flatnonzero(~np.any(images,axis=1))
        assert len(null_idx) == 5**(6-rank(G[:,A],6))
        rows += len(offsets)*len(messages)//len(null_idx)
        for j in offsets:
            exps = messages[null_idx] @ B @ messages[j] % 5
            if len(set(exps)) != 5:
                no_coherence = False
    r,s = item["num_S6"],item["num_S6_cap_S6c"]
    assert rows == 5**6+4*((r-s)*5**6+s*5**5)

    # On the fixed seven-query menu, find a hidden Fourier coordinate and
    # verify the dimensions of all seven intersections with its coset space.
    subsets = [sorted(i-1 for i in A) for A in menu]
    info = [A for A in subsets if rank(G[:,A],6) == 6]
    others = [A for A in subsets if A not in info]
    assert len(info) == 1 and len(others) == 6 and np.array_equal(G[:,info[0]],np.eye(6,dtype=int))
    normals = []
    for A in others:
        ids = np.flatnonzero(~np.any(words[:,A],axis=1))
        normals.append(messages[ids[-1]])
    valid = np.all(messages @ np.array(normals).T % 5 != 0, axis=1)
    w = messages[np.flatnonzero(valid)[0]]
    h = np.zeros(12,dtype=int)
    h[info[0]] = w
    B7 = [*item["H"],h]
    assert rank(B7)==7
    for A in subsets:
        selectors = np.eye(12,dtype=int)[A]
        assert 7+6-rank([*B7,*selectors])==1
    return rows, 5**12-rows, no_coherence


if __name__ == "__main__":
    menus = json.loads(QUERIES.read_text())["12_6_6_q5"]
    phases = json.loads(PHASES.read_text())
    messages = np.array(list(product(range(5), repeat=6)), dtype=int)
    classical = []
    print("class,observable_operator_dimension,fiber_dimension,stored_phase_all_diagonal")
    for item in json.loads(CODES.read_text())["classes"]:
        name = item["name"]
        rank_,dim,diagonal = calculate(item,phases[name],menus[name],messages)
        print(f"{name},{rank_},{dim},{int(diagonal)}")
        if diagonal:
            classical.append(name)
        if name == "M_16":
            assert (rank_,dim,diagonal)==(1215625,242925000,True)
    assert classical == ["M_16", "M_25", "M_30"]
