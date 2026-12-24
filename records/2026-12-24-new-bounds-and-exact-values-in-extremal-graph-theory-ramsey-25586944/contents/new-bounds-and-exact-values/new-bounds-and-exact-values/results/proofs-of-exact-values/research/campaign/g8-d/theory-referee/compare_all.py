#!/usr/bin/env python3
"""compare_all.py THEORY_DIR [LINE ...]: for each line of implications.jsonl, my own profile list (my_profiles.py), computed from the RECORDED bounds
only, against the profiles stored in the line.  'uncovered' = profiles I list that the line has neither whole nor split by outside-row degrees;
for split profiles, every outside-row multiset compatible with my own degree sequences must be present."""
import json, sys, time
from concurrent.futures import ProcessPoolExecutor
import my_profiles as P
L = [json.loads(l) for l in open(sys.argv[1] + "/implications.jsonl")]
N1 = lambda p: tuple(sorted((tuple(sorted(t, reverse=True)) for t in p), reverse=True))
def f(i):
    t0 = time.time(); r = L[i - 1]; A = {(a, b): v for a, b, v in r["assumes"]}; m, n, K = r["m"], r["n"], r["ub"] + 1
    miss = set()
    def U(a, b):
        if min(a, b) <= 0: return 0
        k = min(a, b), max(a, b)
        if k not in A: miss.add(k); return 10 ** 6          # unrecorded: no bound at all, so it can only lengthen my list
        return A[k]
    x, y = K - U(m - 1, n), K - U(m, n - 1); z = (n, m, K, y, x) if r["side"] == "c" else (m, n, K, x, y); mine = {N1(p) for p in P.profiles(*z, U, r["mode"])}
    whole = {N1(q["profile"]) for q in r["profiles"] if "rows" not in q}; split = {}
    for q in r["profiles"]:
        if "rows" in q: split.setdefault(N1(q["profile"]), set()).add(tuple(sorted(q["rows"])))
    unc = []; ns = 0; DS = P.degree_sequences(*z, U, r["mode"])[0] if split else []
    for p in mine - whole:
        if p not in split: unc.append(p); continue
        D = len(p); tree = sorted([D] + [d for t in p for d in t]); w = D + sum(d - 1 for t in p for d in t)
        for W, d in DS:
            if W > w or (r["mode"] == "d" and d[-1] != D): continue
            q = list(d)
            try: [q.remove(v) for v in tree]
            except ValueError: continue
            ns += 1
            if tuple(q) not in split[p]: unc.append((p, tuple(q)))
    return i, m, n, r["ub"], r["side"] + r["mode"], len(mine), len(whole) + len(split), len(r["profiles"]), ns, unc, len((whole | set(split)) - mine), len(miss), time.time() - t0
import resource; resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))
if __name__ == "__main__":
    T = list(map(int, sys.argv[2:])) or range(1, len(L) + 1); bad = 0
    with ProcessPoolExecutor(1) as e:
        for i, m, n, u, s, a, b, c, ns, unc, ex, ms, t in e.map(f, T):
            bad += bool(unc); print("line %2d (%d,%d)<=%d %s: mine %d stored %d (%d CNFs, %d splits needed)  uncovered %d  stored but not mine %d  unrecorded lookups %d  %.0fs" % (i, m, n, u, s, a, b, c, ns, len(unc), ex, ms, t), *unc[:3], flush=True)
    print("lines with uncovered profiles:", bad)
