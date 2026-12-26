#!/usr/bin/env python3
"""Lemma D6 (g8-e, PROOF5.md): is the case list of runW.py complete and right?   ref_d6.py COL4 [PATTERNS.txt]
Own brute force: all 8! renamings of the lines; every line as root, every labelling of its four points with degrees 3..5 (points on other size-4 lines by the lines they carry, the free points as a multiset), degree >= number of size-4 lines, 5 <= score <= 6.
Score = sum over the points of 2(degree - 3) + number of further size-4 lines.  Each such labelling must be equivalent to exactly one listed case, and no listed case may be anything else."""
import itertools, os, sys
sys.path.insert(0, os.path.abspath(sys.argv[1])); F = sys.argv[2] if len(sys.argv) > 2 else sys.argv[1] + "/slow_patterns.txt"; sys.argv = ["x"]; import runW as X
PM = list(itertools.permutations(range(8))); bad = tot = 0; key = lambda S, r, lab, free: (r, tuple(sorted(lab)), tuple(sorted(free)))
for line in (l.strip() for l in open(F) if l.strip()):
    P = tuple(tuple(map(int, w)) for w in line.split()); PS = {frozenset(s) for s in P}; A = [p for p in PM if {frozenset(p[l] for l in s) for s in P} == PS]; mine = set()
    canon = lambda r, lab, free: min((p[r], tuple(sorted((tuple(sorted(p[l] for l in s)), d) for s, d in lab)), free) for p in A)
    for r in range(8):
        at = [s for s in P if r in s]; assert len(at) <= 4
        for a in itertools.product((3, 4, 5), repeat=len(at)):
            for b in itertools.combinations_with_replacement((3, 4, 5), 4 - len(at)):
                sc = sum(2 * (d - 3) for d in a + b) + sum(len(s) - 1 for s in at)
                if all(d >= len(s) for d, s in zip(a, at)) and 5 <= sc <= 6: mine.add(canon(r, list(zip(at, a)), b))
    L = X.cases(next(q for q in X.confU.meets(8, 5, 6) if " ".join("".join(map(str, s)) for s in q) == line)); th = [canon(r, list(zip([s for s in S if r in s], rd)), tuple(sorted(rd[len([s for s in S if r in s]):]))) for S, r, rd in L]
    ok = set(th) == mine and len(set(th)) == len(th); bad += not ok; tot += len(L); print(line, "| renamings", len(A), "| mine", len(mine), "theirs", len(L), "ok" if ok else "DIFFERENT", flush=True)
print("cases", tot, "FAILURES", bad)
