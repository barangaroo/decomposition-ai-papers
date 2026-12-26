#!/usr/bin/env python3
"""Bipartite graphs with 63 and 64 vertices: E_8(63) = 112, E_8(64) = 115 (girth at least 8) and E_10(63) = 90, E_10(64) = 92 (girth at least 10).
usage: order63.py PROOFS_DIR [--logic] [--jobs N]
1. The four graphs, and one graph for each pair of part sizes that attains the value (own reading of the edge lists, own search for short cycles).
2. Girth 8: every line of g8-chain/derivation.csv uses only bounds of earlier lines; the lines made by deletion or by the star bound are computed
   again; the 31 splits of 63 are then at most 112.  The certificates behind the other lines are checked by replay/chain_pinned.py.
3. Girth 10: own computation of the 31 splits of 63 from the certified ledger, the star bound, deletion and the proved cells.
4. Without --logic: the certificates of the girth-10 splits, and every formula regenerated and compared with its hash (check.py, check31.py), and the
   recorded verdict of every refutation of (31,32).  The second runs are counted by order63_second_runs.py.
Needs networkx and a GNU C++ compiler called g++ for part 4.  Last line: ORDER 63 AND 64 CHECKED"""
import sys
if not __debug__: sys.exit("This checker relies on assert statements; run it without python -O.")
import csv, glob, json, os, re, shutil, subprocess, tempfile
from collections import deque
from concurrent.futures import ThreadPoolExecutor
F4 = [0, 0, 1, 2, 3, 5, 6, 8, 10, 12, 15, 16, 18, 21, 23, 26, 28, 31, 34, 38, 41, 44, 47, 50, 54]          # OEIS A006856, orders 0 to 24
def girth_sides(edges):
    A = {}
    for a, b in edges: assert a != b and b not in A.get(a, ()); A.setdefault(a, set()).add(b); A.setdefault(b, set()).add(a)
    g = 10 ** 9; col = {}
    for r in A:
        d = {r: 0}; p = {r: None}; q = deque([r])
        if r not in col:
            col[r] = 0; s = [r]
            while s:
                x = s.pop()
                for y in A[x]:
                    if y not in col: col[y] = 1 - col[x]; s.append(y)
                    assert col[y] != col[x], "odd cycle"
        while q:
            x = q.popleft()
            for y in A[x]:
                if y not in d: d[y] = d[x] + 1; p[y] = x; q.append(y)
                elif p[x] != y: g = min(g, d[x] + d[y] + 1)
    return g, sorted((sum(1 for v in col if col[v] == c) for c in (0, 1))), len(A)
def lift(v, s):                                                      # largest e with e - floor(e/s) <= v
    e = v
    while e + 1 - (e + 1) // s <= v: e += 1
    return e
def graphs(D):
    T8 = glob.glob(D + "/version3/girth8/pinned/exact-g8-theory@*/research/campaign/g8-theory/order63")[0]; T10 = D + "/version3/girth10/research/campaign/g10-theory/order63"
    for f, N, M, G in ((T8 + "/graph_31_32_112.txt", 63, 112, 8), (T8 + "/graph_32_32_115.txt", 64, 115, 8), (T10 + "/witness_63_90.txt", 63, 90, 10), (T10 + "/witness_64_92.txt", 64, 92, 10)):
        E = [tuple(map(int, l.split()[:2])) for l in open(f) if re.match(r"\s*\d+\s+\d+\s*$", l)]
        if G == 8:                                                   # the girth-8 files number the two sides separately
            E = [(("r", a), ("c", b)) for a, b in E]
        assert len(E) == M, (f, len(E)); g, s, n = girth_sides(E); assert n == N and g == G, (f, g, s, n)
        print("graph with %d vertices, %d edges: bipartite, sides %d and %d, girth %d" % (N, M, s[0], s[1], g))
    L = json.load(open(D + "/version3/order63_graphs/graphs.json")); S = {}
    for x in L:                                                      # one graph for every pair of part sizes that attains the value
        g, s, n = girth_sides(x["edge_list"]); assert n == x["vertices"] and len(x["edge_list"]) == x["edges"] and s == x["parts"] and g >= x["girth_at_least"], x["parts"]
        S.setdefault((x["girth_at_least"], n, x["edges"]), []).append(tuple(s))
    assert S == {(8, 63, 112): [(25, 38), (28, 35), (29, 34), (30, 33), (31, 32)], (8, 64, 115): [(30, 34), (31, 33), (32, 32)], (10, 63, 90): [(28, 35), (29, 34), (30, 33), (31, 32)], (10, 64, 92): [(30, 34), (31, 33), (32, 32)]}
    print("15 further graphs, one for each pair of part sizes that attains the value: checked")
def girth8(D):
    P = {}; get = lambda a, b: 0 if min(a, b) <= 0 else P.get((min(a, b), max(a, b)), max(a, b) + min(a, b) ** 2 // 4); own = other = 0
    for r in csv.DictReader(open(D + "/version3/girth8/research/campaign/g8-chain/derivation.csv")):
        if r["mode"] != "strict": continue
        m, n, v = int(r["m"]), int(r["n"]), int(r["bound"])
        for a, b, x in re.findall(r"\((\d+);(\d+)\)<=(\d+)", r["uses"]): assert get(int(a), int(b)) <= int(x), (m, n, "uses", a, b, x)
        if r["rule"] == "S": assert v >= n + m * m // 4; own += 1
        elif r["rule"] == "D": assert v >= min(lift(get(m - 1, n), m), lift(get(m, n - 1), n)), (m, n, v); own += 1
        else: other += 1
        P[m, n] = min(v, get(m, n))
    while True:                                                      # small sides are not all in the file
        ch = False
        for m in range(1, 32):
            for n in range(m, 64 - m):
                v = min(get(m, n), lift(get(m - 1, n), m) if m > 1 else n, lift(get(m, n - 1), n) if n > m else 10 ** 9)
                if v < get(m, n): P[m, n] = v; ch = True
        if not ch: break
    s = [get(m, 63 - m) for m in range(1, 32)]; print("girth 8: %d lines computed again, %d lines with certificates; splits of 63:" % (own, other), s)
    assert max(s) == 112 and 116 - 2 * 116 // 64 == 113; print("girth 8: every split of 63 has at most 112 edges; 116 edges on 64 vertices would leave at least 113 on 63")
def girth10(D):
    B = D + "/version3/girth10/research"; T = B + "/campaign/g10-theory"; K = {}
    def put(a, b, v): K[a, b] = min(v, K.get((a, b), 999))
    for f in ("certified_upper.csv", "certify/aux_certified.csv"):
        for r in csv.DictReader(open(B + "/results/bipartite-girth10-rect/" + f)): assert r["cake_lpr_verdict"] == "s VERIFIED UNSAT"; put(int(r["m"]), int(r["n"]), int(r["ex"]))
    for f in glob.glob(T + "/cells/*.json"):
        q = json.load(open(f)); assert q.get("complete", True) and q.get("by") != "assumed", f; put(q["m"], q["n"], q["ex"])
    put(23, 32, 75); put(27, 31, 81)                                  # the two cells with records of another form (g10-a/combo_23_32, g10-e/scan)
    def table():
        U = {}
        for s in range(2, 64):
            for a in range(1, s // 2 + 1):
                b = s - a; o = [a * b, K.get((a, b), 10 ** 9)]
                if a <= 24: o.append(b + F4[a])
                if b <= 24: o.append(a + F4[b])
                if a > 1: o.append(lift(U[a - 1, b], a))
                if a < b: o.append(lift(U[a, b - 1], b))
                U[a, b] = min(o)
        return U
    left = [json.load(open(f)) for f in sorted(glob.glob(T + "/order63/out/*_e*.json"))]; assert len(left) == 9; U = table()
    for j in left[0]["assumed"]: assert U[j[0], j[1]] <= j[2], j      # the bounds that the files call assumed are proved cells or follow from them
    while left:
        U = table(); z = next((z for z in left if all(U[a, b] <= v for a, b, v in z["inputs"])), None); assert z, "no usable order"; left.remove(z); assert z["complete"] and z["e"] == z["ex"] + 1; put(z["m"], z["n"], z["ex"])
        print("   (%d,%d) at %d edges: %d refutations; inputs available" % (z["m"], z["n"], z["e"], len(z["sat"]) + len(z.get("sat2", []))))
    U = table(); s = [U[m, 63 - m] for m in range(1, 32)]; print("girth 10: splits of 63:", s); assert max(s) == 90 and 93 - 2 * 93 // 64 == 91
    print("girth 10: every split of 63 has at most 90 edges; 93 edges on 64 vertices would leave at least 91 on 63")
def seconds(D):
    C = D + "/version3/girth10/research/campaign"; j = json.load(open(C + "/g10-theory/order63/out/31_32_e91.json")); assert len(j["sat"]) == 720 and len(j["sat2"]) == 4
    for x in j["sat"] + j["sat2"]: assert x["verdict"] == "s VERIFIED UNSAT"
    s = json.load(open(C + "/g10-b/order63/split_208147.json")); L = s["leaves"]; assert len(L) == 1018 and all("s VERIFIED UNSAT" in json.dumps(x) for x in L)
    print("(31,32): 724 verdicts and 1018 verdicts of the case split of the last root")
def certificates(D, jobs):
    W = tempfile.mkdtemp(); shutil.copytree(D + "/version3/girth10/research", W + "/research"); T = W + "/research/campaign/g10-theory"; env = dict(os.environ, REFWORK=W + "/ref"); os.mkdir(W + "/ref"); env.pop("PYTHONOPTIMIZE", None)
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", "enc", "enc.cpp"], cwd=T, check=True); subprocess.run([sys.executable, "-c", "import referee_check as r; r.enum_bin()"], cwd=T, env=env, check=True)
    def go(c):
        r = subprocess.run([sys.executable] + c, cwd=T, env=env, capture_output=True, text=True); l = r.stdout.strip().splitlines(); return c, r.returncode, l, r.stderr[-800:]
    eight = ["order63/out/" + os.path.basename(f) for f in sorted(glob.glob(T + "/order63/out/*_e*.json")) if "31_32" not in f]; assert len(eight) == 8
    todo = [["order63/check31.py", "order63/out/31_32_e91.json"]] + [["order63/check.py", m, f] for f in eight[::-1] for m in ("cell", "sha")]; bad = 0
    try:
        with ThreadPoolExecutor(max(1, jobs)) as X:
            for c, rc, l, e in X.map(go, todo):
                last = l[-1].strip() if l else ""; ok = rc == 0 and (last.startswith("OK") if "sha" not in c else "CNF hashes reproduced" in last and "mismatch" not in last.lower()); bad += not ok
                print("==", " ".join(c), "PASS" if ok else "FAIL"); print("\n".join("   " + x for x in l + ([e] if rc else [])), flush=True)
    finally: shutil.rmtree(W, ignore_errors=True)
    assert not bad, "%d checks failed" % bad
def main():
    a = sys.argv[1:]; jobs = 3
    if "--jobs" in a: i = a.index("--jobs"); jobs = int(a[i + 1]); del a[i:i + 2]
    logic = "--logic" in a; a = [x for x in a if x != "--logic"]; D = os.path.abspath(a[0]); assert len(a) == 1
    graphs(D); girth8(D); girth10(D); seconds(D)
    if not logic: certificates(D, jobs)
    print("ORDER 63 AND 64 CHECKED" + (" (logic and graphs only)" if logic else ""))
if __name__ == "__main__": main()
