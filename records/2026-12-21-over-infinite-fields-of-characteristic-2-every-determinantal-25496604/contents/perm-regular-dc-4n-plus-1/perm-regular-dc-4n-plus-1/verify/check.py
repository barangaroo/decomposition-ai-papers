#!/usr/bin/env python3
"""Main verifier for Theorem 1: runs the three component scripts and asserts the case table.

1. Runs small_n567.py, blocks_67.py and certs_char35.py with the same interpreter and asserts that
   each exits with code 0 and prints its final line "<name>: all assertions held".
2. Asserts the case table of Section 4 (Figure 1): for n = 5..8 and every possible size s of the set
   of leading cells under the assumption h = 4n - 1, each argument listed for that s closes it:
     ("H", k)  a Hessian witness of size k:  n^2 - s + (n-3) k / 2 >= 4n   (Lemma 10)
     ("C", c0) a lemma giving c >= c0:        c0 > s - (n^2 - 4n + 1)      (Lemma 9(1))
   and the range of s is exactly n^2 - 4n + 1 <= s <= n^2 - 2n (Lemmas 9(1) and 14(1)).
   This checks the arithmetic of every case; the combinatorial statements that a set of cells
   contains the named configuration are checked in the component scripts.
3. Prints the data drawn in Figure 1 (FIGDATA line).
Run: python3 check.py   (needs SymPy and Singular; do not pass -O)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

# (n, s) -> list of arguments used in Section 4.  Each argument: ("H", k, name) or ("C", c0, name).
CASES = {
    5: {
        6: [("C", 3, "Lemma 14(3)")], 7: [("C", 3, "Lemma 14(3)")], 8: [("C", 3, "Lemma 14(3)")],
        9: [("H", 4, "Lemma 14(2)"), ("C", 4, "Cor. 21, m=4")],
        10: [("C", 5, "Cor. 21, m=5"), ("C", 5, "Lemma 25"), ("C", 6, "Lemma 23"), ("H", 6, "P_5, X_a..X_i")],
        11: [("C", 6, "Lemma 23"), ("H", 6, "P_5, Q_4"), ("H", 8, "Q_3")],
        12: [("C", 7, "Lemma 24"), ("H", 8, "R_5, Q_3")],
        13: [("H", 8, "Q_2, Q_3")], 14: [("H", 10, "Q_1")], 15: [("H", 10, "Q_1")],
    },
    6: {
        13: [("C", 3, "Lemma 14(3)")], 14: [("C", 3, "Lemma 14(3)")], 15: [("C", 3, "Lemma 14(3)")],
        16: [("H", 4, "Lemma 14(2)"), ("C", 4, "Cor. 21, m=4")],
        17: [("H", 4, "Lemma 14(2)"), ("C", 5, "Cor. 21, m=5")],
        18: [("H", 4, "Lemma 14(2)"), ("C", 6, "Cor. 21, m=6")],
        19: [("H", 6, "P_6"), ("C", 7, "Lemma 24"), ("H", 8, "R_5+I_1")],
        20: [("H", 6, "P_6"), ("C", 8, "Lemma 26"), ("H", 8, "R_5+I_1")],
        21: [("H", 6, "P_6")], 22: [("H", 8, "W_6")], 23: [("H", 8, "Q_5")], 24: [("H", 8, "Q_5")],
    },
    7: {
        22: [("C", 3, "Lemma 14(3)")], 23: [("C", 3, "Lemma 14(3)")], 24: [("C", 3, "Lemma 14(3)")],
        25: [("H", 4, "Lemma 14(2)"), ("C", 4, "Cor. 21, m=4")],
        26: [("H", 4, "Lemma 14(2)"), ("C", 5, "Cor. 21, m=5")],
        27: [("H", 4, "Lemma 14(2)"), ("C", 6, "Cor. 21, m=6")],
        28: [("H", 4, "Lemma 14(2)"), ("C", 7, "Cor. 21, m=7")],
        29: [("H", 4, "Lemma 14(2)")],
        30: [("H", 6, "P_7"), ("C", 9, "Lemma 27")],
        31: [("H", 6, "P_7")], 32: [("H", 6, "P_7")], 33: [("H", 6, "P_7")],
        34: [("H", 8, "W_7")], 35: [("H", 8, "R_7")],
    },
    8: {
        33: [("C", 3, "Lemma 14(3)")], 34: [("C", 3, "Lemma 14(3)")], 35: [("C", 3, "Lemma 14(3)")],
        36: [("H", 4, "Lemma 14(2)"), ("C", 4, "Cor. 21, m=4")],
        37: [("H", 4, "Lemma 14(2)"), ("C", 5, "Cor. 21, m=5")],
        38: [("H", 4, "Lemma 14(2)"), ("C", 6, "Cor. 21, m=6")],
        39: [("H", 4, "Lemma 14(2)"), ("C", 7, "Cor. 21, m=7")],
        40: [("H", 4, "Lemma 14(2)"), ("C", 8, "Cor. 21, m=8")],
        41: [("H", 4, "Lemma 14(2)")], 42: [("H", 4, "Lemma 14(2)")],
        43: [("H", 6, "P_8")], 44: [("H", 6, "P_8")], 45: [("H", 6, "P_8")], 46: [("H", 6, "P_8")],
        47: [("H", 6, "P_8")], 48: [("H", 8, "R_7+I_1")],
    },
}


NAMES = {"Lemma 14(3)", "Lemma 14(2)", "Cor. 21, m=4", "Cor. 21, m=5", "Cor. 21, m=6", "Cor. 21, m=7",
         "Cor. 21, m=8", "Lemma 23", "Lemma 24", "Lemma 25", "Lemma 26", "Lemma 27", "P_5, X_a..X_i",
         "P_5, Q_4", "Q_3", "R_5, Q_3", "Q_2, Q_3", "Q_1", "P_6", "R_5+I_1", "W_6", "Q_5", "P_7", "W_7", "R_7",
         "P_8", "R_7+I_1"}


# each argument name has one kind and value (Section 4, Lemma 10 for "H" and the c-lemmas for "C")
VALUE = {"Lemma 14(3)": ("C", 3), "Lemma 14(2)": ("H", 4), "Cor. 21, m=4": ("C", 4), "Cor. 21, m=5": ("C", 5),
         "Cor. 21, m=6": ("C", 6), "Cor. 21, m=7": ("C", 7), "Cor. 21, m=8": ("C", 8), "Lemma 23": ("C", 6),
         "Lemma 24": ("C", 7), "Lemma 25": ("C", 5), "Lemma 26": ("C", 8), "Lemma 27": ("C", 9),
         "P_5, X_a..X_i": ("H", 6), "P_5, Q_4": ("H", 6), "Q_3": ("H", 8), "R_5, Q_3": ("H", 8), "Q_2, Q_3": ("H", 8),
         "Q_1": ("H", 10), "P_6": ("H", 6), "R_5+I_1": ("H", 8), "W_6": ("H", 8), "Q_5": ("H", 8), "P_7": ("H", 6),
         "W_7": ("H", 8), "R_7": ("H", 8), "P_8": ("H", 6), "R_7+I_1": ("H", 8)}
assert set(VALUE) == NAMES
# witness-based arguments belong to one n (Table 2)
WIT_N = {"P_5, X_a..X_i": 5, "P_5, Q_4": 5, "Q_3": 5, "R_5, Q_3": 5, "Q_2, Q_3": 5, "Q_1": 5, "P_6": 6, "R_5+I_1": 6,
         "W_6": 6, "Q_5": 6, "P_7": 7, "W_7": 7, "R_7": 7, "P_8": 8, "R_7+I_1": 8, "Lemma 23": 5,
         "Lemma 25": 5, "Lemma 26": 6, "Lemma 27": 7}


def check_cases():
    fig = {}
    ncases = 0
    for n, table in CASES.items():
        h = 4 * n - 1
        lo, hi = n * n - h, n * n - 2 * n
        assert sorted(table) == list(range(lo, hi + 1)), (n, sorted(table))
        row = []
        for s, args in sorted(table.items()):
            assert args, (n, s)  # every size needs at least one argument
            names = [nm for _, _, nm in args]
            assert len(set(names)) == len(names) and set(names) <= NAMES, (n, s, names)
            for kind, val, nm in args:
                assert VALUE[nm] == (kind, val), (n, s, nm, kind, val)
                if nm.startswith("P_") and len(nm) == 3:
                    assert nm == f"P_{n}", (n, s, nm)
            for _, _, nm in args:
                assert WIT_N.get(nm, n) == n, (n, s, nm)
            cmax = s - (n * n - h)
            kinds = set()
            for kind, val, _name in args:
                if kind == "H":
                    assert n * n - s + Fraction((n - 3) * val, 2) >= 4 * n, (n, s, val)
                else:
                    assert val > cmax, (n, s, val, cmax)
                kinds.add(kind)
                ncases += 1
            cat = "H" if kinds == {"H"} else ("C" if kinds == {"C"} else "B")
            row.append([s, cat])
        fig[str(n)] = row
    return fig, ncases


# tamper check: the component scripts must be the archived versions
PART_SHA256 = {'small_n567.py': 'ec6c8a6b94858950b1f11f3394c5213627851237e354d653528c1b5a3c48097f', 'blocks_67.py': '2ea63be45203fafe8e15da18b8f1454fede9978fcd0990dbb0849a8cc5f9563d', 'certs_char35.py': 'aee8e11169cdcae843b873ad1f131fb44bf1c31bcc1d1eae921c48b9b4a1828d'}


def run_part(name):
    import hashlib
    h = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
    assert h == PART_SHA256[name], (name, h)
    r = subprocess.run([sys.executable, "-B", name], cwd=HERE, capture_output=True, text=True)
    assert r.returncode == 0, f"{name} failed:\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}"
    last = r.stdout.strip().splitlines()[-1]
    assert last == f"{name[:-3]}: all assertions held", last
    print(f"{name}: exit 0, {len(r.stdout.splitlines())} lines of output, last line: {last}")


def main():
    for part in ("small_n567.py", "blocks_67.py", "certs_char35.py"):
        run_part(part)
    # tamper check: the case table must equal the one printed in Section 4 (sha256 of its JSON form)
    import hashlib
    h = hashlib.sha256(json.dumps(CASES, sort_keys=True).encode()).hexdigest()
    assert h == "ff01c3e94909dd948994e441d7c98082402fbc7d6444cf685d5faa2f54f73f25", h
    fig, ncases = check_cases()
    assert sum(len(v) for v in CASES.values()) == 52 and ncases == 76, ncases
    assert {nm for t in CASES.values() for a in t.values() for _, _, nm in a} == NAMES
    print(f"case table: {sum(len(v) for v in CASES.values())} sizes s, {ncases} arguments, all inequalities hold")
    print("FIGDATA " + json.dumps(fig, separators=(",", ":")))
    print("check.py: all assertions held: three component scripts and the case table of Section 4")


if __name__ == "__main__":
    main()
