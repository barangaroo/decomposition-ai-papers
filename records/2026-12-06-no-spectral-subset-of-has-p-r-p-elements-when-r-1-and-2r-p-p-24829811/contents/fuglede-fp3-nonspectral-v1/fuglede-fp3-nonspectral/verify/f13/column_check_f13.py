"""Driver for column_search_f13.c: second, separately written check of Lemma 10(1) and
Lemma 10(2) (paper, Section 4).  Written from the statements only.

For every PGL(2,13)-orbit of k-subsets U of PG(1,13) (k = 8, 9; orbits recomputed here
from the 2184 Mobius maps, with a representative containing the vertical slope 13 =
infinity) it runs the C search for f : F_13^2 -> {0,1,2} with line sums 2 in the
directions of U and at most 12 in the others, and asserts:

  Lemma 10(1): k = 9  -> no solution (all 3 orbits)
  Lemma 10(2): k = 8  -> solutions only for the orbit of O_8rad; for
               U = O_8rad = {0,1,2,3,5,6,9,inf} every solution has one point of weight
               2, 24 of weight 1, and offsets c*{1,5,8,12} on each bad line through it

Larger uniform sets contain a k-set of some orbit, so "no solution for every 9-orbit"
covers |U| >= 9.  The same C program can be run on the cases of Lemma 10(3)-(5) and
Theorem 9 (fewer uniform directions, or m = 3), but on our machine these searches did
not finish within an hour per case, so they are not part of this check.

Usage: python3 column_check_f13.py [jobs]   (runs jobs in parallel; needs clang).
About 4 to 13 minutes per search on one core of a loaded machine.
Integer arithmetic only; every verdict comes from an assert.
"""
import concurrent.futures as cf
import itertools
import os
import re
import subprocess
import sys
import tempfile
import time

P = 13
INF = 13
INV = [0] + [pow(a, P - 2, P) for a in range(1, P)]


def mobius_group():
    maps = set()
    for a, b, c, d in itertools.product(range(P), repeat=4):
        if (a * d - b * c) % P:
            img = []
            for t in range(P + 1):
                num, den = (a, c) if t == INF else ((a * t + b) % P, (c * t + d) % P)
                img.append(INF if den == 0 else num * INV[den] % P)
            maps.add(tuple(img))
    assert len(maps) == 2184
    return sorted(maps)


G = mobius_group()


def canon(s):
    return min(tuple(sorted(g[t] for t in s)) for g in G)


def reps_with_inf(k):
    reps = {}
    for sub in itertools.combinations(range(P + 1), k):
        if INF in sub:
            reps.setdefault(canon(sub), sub)
    return reps


def run(binary, m, fmax, B, flag, U):
    env = dict(os.environ, PRINT_ALL="1")
    t0 = time.time()
    out = subprocess.run([binary, str(m), str(fmax), str(B), flag] + [str(s) for s in U],
                         capture_output=True, text=True, env=env, check=True).stdout
    res = re.search(r"RESULT .* solutions=(\d+) nodes=(\d+)", out)
    assert res, out[-500:]
    sols = []
    for line in out.splitlines():
        if line.startswith("solution"):
            pts = re.findall(r"\((\d+),(\d+)\)x(\d+)", line)
            sols.append({(int(x), int(y)): int(w) for x, y, w in pts})
    return dict(m=m, fmax=fmax, B=B, flag=flag, U=tuple(U), n=int(res.group(1)),
                nodes=int(res.group(2)), sols=sols, secs=time.time() - t0)


def check_structure(f, U):
    assert sum(f.values()) == 26
    twos = [q for q, w in f.items() if w == 2]
    ones = [q for q, w in f.items() if w == 1]
    assert len(twos) == 1 and len(ones) == 24
    x0, y0 = twos[0]
    for s in range(P):
        if s in U:
            continue
        on = [q for q in ones if (q[1] - y0 - s * (q[0] - x0)) % P == 0]
        dx = sorted((q[0] - x0) % P for q in on)
        assert len(dx) == 4 and 0 not in dx
        assert sorted(d * INV[dx[0]] % P for d in dx) == [1, 5, 8, 12]


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else (os.cpu_count() or 1)
    here = os.path.dirname(os.path.abspath(__file__))
    tmp = tempfile.mkdtemp()
    binary = os.path.join(tmp, "column_search_f13")
    subprocess.run(["clang", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
                    os.path.join(here, "column_search_f13.c"), "-o", binary], check=True)
    R = {k: reps_with_inf(k) for k in (8, 9)}
    assert [len(R[k]) for k in (8, 9)] == [5, 3]
    O8rad = (0, 1, 2, 3, 5, 6, 9, INF)
    assert canon(O8rad) in R[8] and canon((0, 1, 2, 3, 4, 5, 6, INF)) != canon(O8rad)
    jobs = []
    for U in R[9].values():
        jobs.append(("10(1)", 2, 2, 12, "-", U))
    for c, U in R[8].items():
        jobs.append(("10(2)", 2, 2, 12, "-", O8rad if c == canon(O8rad) else U))
    t0 = time.time()
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(run, binary, *j[1:]): j for j in jobs}
        results = []
        for fu in cf.as_completed(futs):
            j = futs[fu]
            r = fu.result()
            results.append((j[0], r))
            print(f"[{j[0]}] m={r['m']} B={r['B']} U={r['U']}: {r['n']} solutions"
                  f" ({r['nodes']} nodes, {r['secs']:.0f} s)", flush=True)
    for lab, r in results:
        if lab == "10(2)" and r["U"] == O8rad:
            assert r["n"] > 0 and len(r["sols"]) == r["n"]
            for f in r["sols"]:
                check_structure(f, set(O8rad))
            print(f"[10(2)] all {r['n']} solutions for O_8rad (with f(0,0) >= 1) have the stated structure")
        else:
            assert r["n"] == 0, (lab, r["U"], r["n"])
    assert sorted(lab for lab, _ in results) == ["10(1)"] * 3 + ["10(2)"] * 5
    print(f"ALL COLUMN-SEARCH CHECKS PASSED ({len(jobs)} searches, {time.time() - t0:.0f} s wall)")


if __name__ == "__main__":
    main()
