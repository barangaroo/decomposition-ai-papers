"""Second route on a sample: equation (1) of the earlier paper (Littlewood-Richardson coefficients from
LR tableaux, Kronecker coefficients from small character tables, a trace of a matrix product), evaluated
literally by lr_route.M_formula1 and compared with the shipped exact values (values/*.val.gz), which
check.py recomputes with ref_classsum. For every j: the two targets of smallest multiplicity, plus
random targets (seed 7). Standard-library Python."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import gzip
import hashlib
import random
from pathlib import Path

import lr_route

HERE = Path(__file__).resolve().parent
# name, alpha, beta, random targets per j (the reviewing AI model's choice for D29a and PD30a)
SAMPLES = [
    ("D29a", (6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1), 2),
    ("PD30a", (5, 4, 2, 2, 1), (6, 4, 2, 2, 1, 1), 3),
    ("D29b", (5, 4, 2, 2, 1), (5, 4, 3, 2, 1), 1),
    ("PD30b", (5, 4, 2, 2, 1), (5, 5, 2, 2, 2), 2),
    ("PD30c", (6, 3, 2, 1, 1, 1), (6, 4, 2, 2, 1, 1), 2),
]


# number of targets per value file (= number of irreducible characters; check.py asserts the same) and max j
EXPECTED = {"D29": (219595, 14), "PD30": (151753, 7)}
EXPECTED_COMPARISONS = 209


def load(name, values_dir=None):
    """Read one value file; refuse it unless it matches values.sha256 and has every target and every j."""
    d = Path(values_dir) if values_dir else HERE / "values"
    sums = dict(reversed(l.split()) for l in (d / "values.sha256").read_text().splitlines())
    data = gzip.decompress((d / f"{name}.val.gz").read_bytes())
    assert hashlib.sha256(data).hexdigest() == sums[f"{name}.val"], f"{name}.val.gz does not match values.sha256"
    vals = {}
    for line in data.decode().splitlines():
        assert line.startswith("VAL "), line[:40]
        lhs, v = line[4:].split("=")
        j, rest = lhs.split(None, 1)
        g, dd = rest.split("|")
        vals.setdefault(int(j), []).append((tuple(map(int, g.split())), tuple(map(int, dd.split())), int(v)))
    rows, max_j = EXPECTED[name[:-1]]
    assert sum(len(x) for x in vals.values()) == rows, f"{name}: wrong number of targets"
    assert sorted(vals) == list(range(max_j + 1)), f"{name}: missing j"
    return vals


def sample(name, al, be, per_j, seed=7, seen=None):
    vals = load(name)
    rnd = random.Random(seed)
    n = ones = 0
    for j in sorted(vals):
        lst = vals[j]
        pick = sorted(lst, key=lambda t: t[2])[:2] + rnd.sample(lst, min(per_j, len(lst)))
        for ga, de, v in pick:
            m = lr_route.M_formula1(al, be, ga, de)
            assert m == v, (name, j, ga, de, v, m)
            n += 1
            if seen is not None:
                seen.add((j, ga, de))
            ones += (v == 1)
    return n, ones


if __name__ == "__main__":
    total = 0
    distinct = {}
    for name, al, be, per_j in SAMPLES:
        n, ones = sample(name, al, be, per_j, seen=distinct.setdefault(name[:-1], set()))
        total += n
        print(f"{name}: equation (1) equals the exact value on {n} sampled targets ({ones} of multiplicity 1)", flush=True)
    nd = sum(len(s) for s in distinct.values())
    assert total == EXPECTED_COMPARISONS, total
    print(f"formula (1) sample passed: {total} comparisons, {nd} targets, 0 mismatches")
