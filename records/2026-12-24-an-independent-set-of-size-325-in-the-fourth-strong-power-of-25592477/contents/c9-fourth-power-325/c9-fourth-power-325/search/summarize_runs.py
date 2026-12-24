#!/usr/bin/env python3
"""Summarise the archived local-search runs (Section 5 of the paper).

The runs in runs/ were made with ls_mis.cpp before this archive was assembled.  They use
wall-clock budgets and random seeds, so rerunning the program does not reproduce them step by
step; this script only reads the saved logs and the saved best sets and checks what Section 5
says about them:
  - 24 runs from random starts on the fourth power (8 of 30 s, 16 of 240 s): 4 reached 325, none more;
  - the four saved 325-word sets are independent, pairwise different, and have 2, 4, 8 and 10
    private neighbours; one of them is the certificate in verify/;
  - 6 runs of 60 s started from a 324-word product code stayed at 324;
  - 10 runs on the fifth power and 4 on the sixth (900 s each) stayed below 1458 and 6561.
Usage: python3 summarize_runs.py.  Do not run with -O.
"""
import glob
import itertools
import json
import os

if not __debug__:
    raise SystemExit("AssertionError: this check relies on assertions; run without -O")

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "runs")
M = 9


def result(path):
    last = open(path, encoding="utf-8").read().strip().splitlines()[-1].split()
    assert last[0] == "RESULT", path
    d = dict(x.split("=") for x in last[1:])
    return int(d["k"]), int(d["best"]), int(d["iters"]) / float(d["iters_per_s"])


def words(path, k):
    out = []
    for line in open(path, encoding="utf-8"):
        if line.strip():
            w = tuple(int(x) for x in line.split())
            assert len(w) == k and all(0 <= x < M for x in w)
            out.append(w)
    return out


def independent(ws):
    if len(set(ws)) != len(ws):
        return False
    return not any(all((a - b) % M in (0, 1, M - 1) for a, b in zip(u, v)) for u, v in itertools.combinations(ws, 2))


def private_count(ws):
    s = set(ws)
    offs = [o for o in itertools.product((-1, 0, 1), repeat=4) if any(o)]
    n = 0
    for v in itertools.product(range(M), repeat=4):
        if v not in s and sum(1 for o in offs if tuple((a + b) % M for a, b in zip(v, o)) in s) == 1:
            n += 1
    return n


def main():
    rand = sorted(glob.glob(os.path.join(RUNS, "k4_random_*s_run*.log")))
    assert len(rand) == 24
    res = [result(p) for p in rand]
    assert all(k == 4 for k, _, _ in res)
    durations = sorted(round(t) for _, _, t in res)
    assert durations.count(30) == 8 and durations.count(240) == 16, durations
    bests = [b for _, b, _ in res]
    assert bests.count(325) == 4 and max(bests) == 325
    print("random starts, 4th power: %d runs (8 x 30 s, 16 x 240 s); best sizes %s; 4 reached 325, none more"
          % (len(res), sorted(bests)))

    sets = [words(p, 4) for p in sorted(glob.glob(os.path.join(RUNS, "k4_random_*_best325.txt")))]
    assert len(sets) == 4 and all(len(s) == 325 and independent(s) for s in sets)
    assert len({frozenset(s) for s in sets}) == 4
    priv = sorted(private_count(s) for s in sets)
    assert priv == [2, 4, 8, 10], priv
    with open(os.path.join(HERE, "..", "verify", "c9_power4_325.json"), encoding="utf-8") as f:
        cert = frozenset(tuple(w) for w in json.load(f)["words"])
    assert sum(1 for s in sets if frozenset(s) == cert) == 1
    print("the four 325-word sets are independent, pairwise different, private neighbours %s; one is the certificate" % priv)

    seed = words(os.path.join(RUNS, "k4_product_seed.txt"), 4)
    assert len(seed) == 324 and independent(seed)
    seeded = [result(p) for p in sorted(glob.glob(os.path.join(RUNS, "k4_from_product_60s_run*.log")))]
    assert len(seeded) == 6 and all(k == 4 and b == 324 and round(t) == 60 for k, b, t in seeded)
    for p in glob.glob(os.path.join(RUNS, "k4_from_product_60s_run*.log")):
        assert open(p, encoding="utf-8").readline().rstrip().endswith("start=324")
    print("6 runs of 60 s from the 324-word product code: all ended at 324")

    k5 = [result(p) for p in sorted(glob.glob(os.path.join(RUNS, "k5_random_900s_run*.log")))]
    k6 = [result(p) for p in sorted(glob.glob(os.path.join(RUNS, "k6_random_900s_run*.log")))]
    assert len(k5) == 10 and all(k == 5 and round(t) == 900 for k, _, t in k5)
    assert len(k6) == 4 and all(k == 6 and round(t) == 900 for k, _, t in k6)
    b5, b6 = max(b for _, b, _ in k5), max(b for _, b, _ in k6)
    assert b5 == 1373 < 1458 and b6 == 5623 < 6561
    print("random starts, 5th power: best %d of 10 runs (product 1458); 6th power: best %d of 4 runs (product 6561)" % (b5, b6))
    print("search logs summarised: 4 of 24 runs reached 325; private neighbours 2, 4, 8, 10; product-seeded runs stayed at 324")


if __name__ == "__main__":
    main()
