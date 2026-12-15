"""Finite-field graph cut ranks. Standard library only. Prints CSV."""
import itertools
import json
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parents[4]
SOURCE = ROOT / "02_DISCOVERIES/results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"
PHASES = Path(__file__).with_name("quadratic_phases.json")
SITES = list(range(12))


def graph_matrix(generator, phase):
    size = len(generator)
    result = [[0]*12 for _ in SITES]
    for i, row in enumerate(generator):
        assert row[:size] == [int(i == j) for j in range(size)]
        for j, value in enumerate(row[size:], size):
            result[i][j] = result[j][i] = value
    for weight, (i, j) in zip(phase, itertools.combinations_with_replacement(range(size), 2)):
        if i != j:
            result[i][j] = result[j][i] = weight
    return result


def cut_rank(matrix, left):
    right = sorted(set(SITES).difference(left))
    rows = [[matrix[i][j] for j in right] for i in left]
    rank = 0
    for j in range(len(right)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][j], -1, 5)
        for i in range(rank + 1, len(rows)):
            ratio = rows[i][j] * inv
            rows[i] = [(x - ratio*y) % 5 for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def summarize(name, matrix, rational_twist=False):
    fives = itertools.combinations(SITES, 5)
    assert all(cut_rank(matrix, cut) == 5 for cut in fives)
    cuts = list(itertools.combinations(SITES, 6))
    ranks = {cut: cut_rank(matrix, cut) for cut in cuts}
    if rational_twist:
        # On these balanced [12,6,6] cuts, exponent 4 is equivalent to both
        # shortened codes having dimension one. The rational-phase lemma
        # fills every five-by-five block there; see rational_phase_replay.py.
        ranks = {cut: max(5, r) for cut,r in ranks.items()}
    counts = Counter(ranks.values())
    assert not (set(counts) - {4, 5, 6})
    total = tuple(counts[k] for k in (4, 5, 6))
    pair_profiles = []
    for a, b in itertools.combinations(SITES, 2):
        hist = Counter(rank for cut, rank in ranks.items() if a in cut and b in cut)
        pair_profiles.append(tuple(hist[k] for k in (4, 5, 6)))
    print(name + "," + ",".join(map(str, total)))
    return total, tuple(sorted(pair_profiles))


def main():
    codes = json.loads(SOURCE.read_text())["classes"]
    profiles = []
    print("state,rank625,rank3125,rank15625")
    for item in codes:
        profiles.append(summarize(item["name"], graph_matrix(item["G"], [])))
    assert len({p[0] for p in profiles}) == 27
    assert len(set(profiles)) == len(codes) == 31
    phases = json.loads(PHASES.read_text())
    improved = []
    for item in codes:
        profile = summarize(item["name"] + "_phased",
                            graph_matrix(item["G"], phases[item["name"]]))
        assert profile[0][0] == (2 if item["name"] == "M_28" else 0)
        improved.append(profile)
    assert improved[16][0] == (0, 96, 828)
    rational = summarize("M_28_rational", graph_matrix(codes[28]["G"], []), True)
    assert len(set(profiles + improved + [rational])) == 63
    return 63


if __name__ == "__main__":
    import sys
    print("distinct permutation-invariant fingerprints:", main(), file=sys.stderr)
