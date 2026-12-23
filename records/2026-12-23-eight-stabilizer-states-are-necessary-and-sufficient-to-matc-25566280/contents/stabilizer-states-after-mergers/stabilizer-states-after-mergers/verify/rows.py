"""Independent check of flattening ranks using the actual cosets, Python 3.9+.

Inputs in data/source_masks.json are from Diao, Hexagon 2612.01834v1.
The keys article, sig and c record Table 1, the memberships in Section 6,
and the cocycle masks of Section 5. Witness masks are from Table 4 of the note.
The comparison with check.py runs after all ranks are computed.
"""

if not __debug__:
    raise SystemExit("Verification requires assertions. Remove -O.")
from array import array
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
DATA = json.loads((ROOT / "data" / "source_masks.json").read_text(encoding="utf-8"))
J = "x1 x2 x3 x4 y1 y2 y3 y4 a q12 q34 q13 q24 q23 c d".split()
SUBSETS = 65536
# Separate transcription of the forms in Table 4.
WITNESSES = {
    1: (6, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    2: (2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    6: (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2),
    16: (18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    30: (2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    32: (18, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0),
    34: (0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0),
    38: (6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0),
}


def parity(x):
    return bin(x).count("1") % 2


def twist(u, v):
    digits = iter(DATA["c"])
    out = 2 * ((u & v) >> 3 & 1)
    for a in range(6):
        for b in range(a + 1, 6):
            x = next(digits)
            if (u >> b & 1) and (v >> a & 1):
                out ^= x
    return out


BETA = [[twist(u, v) for v in range(64)] for u in range(64)]


def columns(state):
    """The code consists of all 2048 rows in the table of simultaneous left cosets."""
    letters = []
    for i, name in enumerate(J):
        lam, basis = DATA["article"][name]
        U = set()
        for bits in product((0, 1), repeat=len(basis)):
            u = 0
            for yes, mask in zip(bits, basis):
                if yes:
                    u ^= mask
            U.add(u)
        subgroup = []
        for u in U:
            target = parity(WITNESSES[state][i] & u) if state else (i == 0 and u in (42, 58))
            subgroup.extend(u * 32 + z for z in range(32) if parity(lam & z) == target)
        assert len(subgroup) == 16 * 2 ** len(basis)
        col = [-1] * 2048
        letter = 0
        for g in range(2048):
            if col[g] >= 0:
                continue
            for n in subgroup:
                gn = g ^ n
                if not state:
                    gn ^= BETA[g // 32][n // 32]
                assert col[gn] < 0
                col[gn] = letter
            letter += 1
        assert set(col) == set(range(letter))
        assert letter == (16 if len(basis) == 3 else 32)
        letters.append(col)
    assert len(set(zip(*letters))) == 2048
    return letters


def direct_rank(x, y):
    """If distinct nonzero rows have disjoint supports, they are independent in C."""
    assert len(x) == len(y) and len(x) > 0
    rows = defaultdict(int)
    for r, c in zip(x, y):
        col_bit = 1 << c
        assert not (rows[r] & col_bit)
        rows[r] |= col_bit
    blocks = set(rows.values())
    support = 0
    for bits in blocks:
        assert bits and not (bits & support)
        support |= bits
    assert support == (1 << len(set(y))) - 1
    return len(blocks)


def profile(state):
    cols = columns(state)
    # Canonical IDs for the equality partitions of rows induced by selected columns.
    # Memoization uses entire row partitions. No mask is omitted.
    index = {}
    partitions = []

    def intern(a):
        key = a.tobytes()
        if key not in index:
            index[key] = len(partitions)
            partitions.append(a)
        return index[key]

    @lru_cache(None)
    def add_column(code, column):
        ids = {}
        return intern(
            array(
                "H",
                (
                    ids.setdefault((r, c), len(ids))
                    for r, c in zip(partitions[code], cols[column])
                ),
            )
        )

    @lru_cache(None)
    def bits(a, b):
        n = direct_rank(partitions[a], partitions[b])
        assert n and n & (n - 1) == 0
        return n.bit_length() - 1

    p = [intern(array("H", [0]) * 2048)]
    for i in range(16):
        p.extend([add_column(k, i) for k in p])
    assert len(p) == SUBSETS and len(set(partitions[p[-1]])) == 2048
    h = bytes(bits(a, b) for a, b in zip(p, reversed(p)))
    assert h == h[::-1] and h[0] == 0
    return h


def main():
    # Boundary and mutation tests on the rectangular block check.
    assert direct_rank((0, 0, 1, 1), (0, 1, 0, 1)) == 1
    assert direct_rank((0, 1), (1, 0)) == 2
    for x, y in [((0, 0), (0, 0)), ((0, 0, 1), (0, 1, 1))]:
        try:
            direct_rank(x, y)
        except AssertionError:
            continue
        raise AssertionError("corrupt test case escaped")
    assert set(DATA) == {"article", "sig", "c"}
    assert set(DATA["article"]) == set(DATA["sig"]) == set(J)
    assert len(DATA["c"]) == 15 and all(0 <= x < 32 for x in DATA["c"])
    assert len(WITNESSES) == 8 and all(len(v) == 16 for v in WITNESSES.values())
    assert all(0 <= n < 64 for v in WITNESSES.values() for n in v)
    for lam, basis in DATA["article"].values():
        assert 0 < lam < 32 and len(basis) in (2, 3) and all(0 < u < 64 for u in basis)
    for word in DATA["sig"].values():
        assert word == sorted(set(word)) and set(word) <= set(WITNESSES)
    assert BETA[8][8] == 2 and BETA[2][1] == 8 and BETA[1][2] == 0
    h = profile(0)
    assert (
        sha256(h).hexdigest()
        == "5da583bb3ba18e658c6716bc78180324ce02e7c3695355e4708f444303c560fc"
    )
    results = {0: h}
    covers = set()
    for w in WITNESSES:
        f = profile(w)
        results[w] = f
        split = sum(2**i for i, name in enumerate(J) if w in DATA["sig"][name])
        assert bin(split).count("1") == 3
        defects = [i for i, x in enumerate(f) if x != h[i]]
        assert set(defects) == {split, 65535 ^ split} and all(f[i] == h[i] + 1 for i in defects)
        for s, t in combinations(range(16), 2):
            if all((i >> s ^ i >> t) & 1 for i in defects):
                covers.add((s, t))
    assert covers == set(combinations(range(16), 2))
    # Independently calculated. Now compare inputs and all rank entries exactly.
    orig = run_path(str(ROOT / "verify" / "check.py"))
    assert J == orig["LABELS"] and tuple(DATA["c"]) == orig["COMM"]
    for i, name in enumerate(J):
        lam, basis = orig["ROWS"][i]
        assert DATA["article"][name] == [lam, list(basis)]
        assert DATA["sig"][name] == [w for w in WITNESSES if w in orig["span"](basis)]
    assert {w: {i: n for i, n in zip(J, coeff) if n} for w, coeff in WITNESSES.items()} == orig[
        "FORMS"
    ]
    count = 0
    for w, values in results.items():
        original = orig["profile"](orig["projection_sizes"](orig["FORMS"].get(w)))
        assert values == bytes(original)
        count += len(values)
    assert count == 589824
    print("Direct row supports agree on all 589824 log ranks and 120 pair mergers")


if __name__ == "__main__":
    main()
