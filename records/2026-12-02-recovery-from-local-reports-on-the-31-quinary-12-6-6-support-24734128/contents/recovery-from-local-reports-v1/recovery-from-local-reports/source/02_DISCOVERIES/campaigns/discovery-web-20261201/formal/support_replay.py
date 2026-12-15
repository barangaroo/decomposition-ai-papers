"""Independent check by enumerating codeword supports. Standard library only."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path

BASE = Path(__file__).resolve().parents[4]
MANIFEST = BASE / "02_DISCOVERIES/campaigns/x35-code-matroid-conjectures/data/code_classifications_manifest.json"
PHASES = Path(__file__).with_name("quadratic_phases.json")
cuts = sorted(sum(1 << i for i in c) for c in combinations(range(12), 6))
pairs = sorted((1 << i) + (1 << j) for i, j in combinations(range(12), 2))


def word_supports(rows):
    """Build every word and its message one generator at a time."""
    zero = (0,)*12
    words = [((), zero)]
    for row in rows:
        words = [(u + (digit,), tuple((x + digit*y) % 5 for x, y in zip(w, row)))
                 for u, w in words for digit in range(5)]
    assert len({w for u, w in words}) == 15625
    result = {}
    for message, word in words:
        supp = sum(1 << i for i in range(12) if word[i])
        weight = sum(1 for x in word if x)
        assert not (0 < weight < 6)
        if weight == 6:
            result.setdefault(supp, []).append(message)
    assert all(len(line) == 4 for line in result.values())
    return result


def check_one(item, coefficients):
    lines = word_supports(item["G"])
    dual = word_supports(item["H"])
    # Verify supplied H really spans the perpendicular code.
    assert all(sum(x*y for x, y in zip(g, h)) % 5 == 0 for g in item["G"] for h in item["H"])
    assert len(lines) == len(dual)
    exp = {cut: 6 - int(cut in lines) - int((4095 ^ cut) in lines) for cut in cuts}
    baseline = tuple(list(exp.values()).count(k) for k in (4, 5, 6))
    pairsig = []
    for pair in pairs:
        h = Counter(v for cut, v in exp.items() if (pair & cut) == pair)
        pairsig.append((h[4], h[5], h[6]))
    adjusted = exp.copy()
    for cut in lines:
        other = 4095 ^ cut
        if other in lines:
            a, b = lines[cut][0], lines[other][0]
            hessian = sum(w*(a[i]*b[j]+b[i]*a[j]) for w,(i,j) in
                          zip(coefficients, combinations_with_replacement(range(6), 2)))
            if hessian % 5:
                adjusted[cut] += 1
    phased = tuple(list(adjusted.values()).count(k) for k in (4, 5, 6))
    assert phased[0] == (2 if item["name"]=="M_28" else 0)
    refined = []
    for pair in pairs:
        h = Counter(v for cut, v in adjusted.items() if (pair & cut) == pair)
        refined.append((h[4],h[5],h[6]))
    saturated = {cut: max(5, value) for cut,value in exp.items()}
    full_counts = tuple(list(saturated.values()).count(k) for k in (4,5,6))
    full_pairs = []
    for pair in pairs:
        h = Counter(v for cut,v in saturated.items() if (pair & cut) == pair)
        full_pairs.append((h[4],h[5],h[6]))
    return (baseline, tuple(sorted(pairsig))), (phased, tuple(sorted(refined))), (full_counts,tuple(sorted(full_pairs)))


def main():
    dataset = next(d for d in json.loads(MANIFEST.read_text())["datasets"] if d["dataset_id"] == "12_6_6_q5")
    phases = json.loads(PHASES.read_text())
    signatures = [check_one(c, phases[c["name"]]) for c in dataset["classes"]]
    print("state,rank625,rank3125,rank15625")
    for index in range(2):
        for item, prof in zip(dataset["classes"],signatures):
            name = item["name"] + ("_phased" if index else "")
            print(name + "," + ",".join(map(str, prof[index][0])))
    assert len({sig[0][0] for sig in signatures}) == 27
    assert len({sig[0] for sig in signatures}) == 31
    original = {sig for paired in signatures for sig in paired[:2]}
    rational = signatures[28][2]
    print("M_28_rational," + ",".join(map(str, rational[0])))
    assert len(original | {rational}) == 63
    return 63


if __name__ == "__main__":
    import sys
    print("distinct permutation-invariant fingerprints:", main(), file=sys.stderr)
