#!/usr/bin/env python3
"""Second replay. No imports from check.py or fourier/, phase recurrence, floating point, or plane table."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent


def global_replay(d, n):
    """Direct characters and cubic-field bounds as in ../planar/replay_planar_global.py."""
    D = d["denominator"]
    assert d["power"] == n and d["format"] == "C9-rooted-plane-1"
    assert type(D) is int and D > 0
    assert len(d["plane"]) == 13 and len(d["empty"]) == len(d["occupied"]) == 231
    assert all(type(t) is int and abs(t) <= 10**15 for k in ("plane", "empty", "occupied") for t in d[k])

    points = np.indices((9,) * n, dtype=np.int16).reshape(n, -1)
    ranks = np.sort(np.minimum(points, 9-points), axis=0)
    names = list(combinations_with_replacement(range(5), n))
    key = 5 ** np.arange(n, dtype=np.int32)
    lookup = np.full(5**n, -1, dtype=np.int16)
    for i, p in enumerate(names):
        lookup[key @ p] = i
    ids = lookup[key @ ranks]
    assert ids.min() == 0
    counts = np.bincount(ids)
    assert all(counts) and sum(counts) == 9**n
    # Twice the cosine in the basis 1, t, t^2 where t = 2 cos(2 pi/9).
    basis = ((2, 0, 0), (0, 1, 0), (-2, 0, 1), (-1, 0, 0), (2, -1, -1))
    coeff = [[0, 0, 0] for _ in names]
    weight = 0
    for *q, w in d["fourier"]:
        assert len(q) == n and all(type(x) is int and 0 <= x <= 4 for x in q)
        assert type(w) is int and w > 0
        weight += w
        residue = (np.asarray(q, dtype=np.int16) @ points) % 9
        hist = np.bincount(5*ids + np.minimum(residue, 9-residue),
                           minlength=5*len(names)).reshape(-1, 5)
        for i, row in enumerate(hist):
            for multiplicity, v in zip(row.tolist(), basis):
                for j, scalar in enumerate(v):
                    coeff[i][j] -= w * multiplicity * scalar

    # Enumerate every planar displacement and every binary support of the side difference.
    table = dict(zip([p for p in combinations_with_replacement(range(5), 2) if max(p) >= 2],
                     d["plane"][1:]))
    cost = Counter()
    for x, y in product(range(-4, 5), repeat=2):
        p = tuple(sorted((abs(x), abs(y))))
        if p in table:
            for bits in product((0, 1), repeat=n-2):
                cost[tuple(sorted(p + bits))] += table[p]
    den = 1 << 80
    a, b = 3 * den // 2, 8 * den // 5

    def cubic(x):
        return x**3 - 3*x*den**2 + den**3

    assert cubic(a) < 0 < cubic(b)
    while b-a > 1:
        mid = (a+b) // 2
        if cubic(mid) <= 0:
            a = mid
        else:
            b = mid
    for i, p in enumerate(names):
        if p[-1] < 2:
            continue
        c0, c1, c2 = coeff[i]
        c0 -= cost[p] + 2 * int(counts[i]) * D
        assert c0*den**2 + min(c1*a, c1*b)*den + min(c2*a*a, c2*b*b) >= 0, p
    bound = 1 + Fraction(weight + d["plane"][0], D)
    assert int(bound) == {5: 1545, 6: 6773}[n]
    if n == 6:
        assert all(type(d[k]) is int for k in ("threshold", "square_credit", "point_debit"))
        assert d["threshold"] == 6774
        assert 0 <= Fraction(9**6 * d["square_credit"], 16 * 6774) <= d["point_debit"]
    else:
        assert not any(k in d for k in ("threshold", "square_credit", "point_debit"))
    return {"power": n, "displacements": int(counts.sum()), "upper": str(bound), "floor": int(bound)}


def replay(folder):
    cases = []
    lines = []
    for n in (5, 6):
        raw = (folder / f"dual-{n}.json").read_bytes()
        d = json.loads(raw)
        cases.append(global_replay(d, n) | {"sha256": sha256(raw).hexdigest()})
        for k in ("plane", "empty", "occupied"):
            lines.append(" ".join(map(str, d[k])))
        lines.append(f"{81*d.get('square_credit', 0)} {d.get('point_debit', 0)}")
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "direct"
        subprocess.run(["c++", "-std=c++17", "-O3", str(HERE / "direct.cpp"), "-o", str(exe)], check=True)
        result = subprocess.run([str(exe)], check=True, text=True, stdout=subprocess.PIPE,
                                input="\n".join(lines) + "\n")
    labeled, count, evaluated, m5, m6, e5, e6 = map(int, result.stdout.split())
    assert (labeled, count) == (22909432780, 411346408)
    assert 0 < evaluated <= count and min(m5, m6, e5, e6) >= 0
    return {"exact": cases, "labeled": labeled, "representatives": count,
            "empty": [e5, e6],
            "evaluated_without_pruning": evaluated, "minimum_nonempty": [m5, m6]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=HERE)
    print(json.dumps(replay(parser.parse_args().dir), indent=2))
