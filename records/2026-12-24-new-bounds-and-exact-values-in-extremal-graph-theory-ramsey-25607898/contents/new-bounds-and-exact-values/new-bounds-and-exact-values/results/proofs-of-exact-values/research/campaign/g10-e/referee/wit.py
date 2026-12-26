"""wit.py SEED SECONDS NMAX [low]: as reftest rand, but on perturbed witness graphs from certs/ (rlo, clo = 2, 3 regime).
low=1 (mutation check): graph-specific bounds lowered by 1, i.e. FALSE bounds; failures are then EXPECTED."""
import csv, collections, os, random, sys, time
import reftest as T
from reftest import enc2
R10 = os.path.join(T.os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "results", "bipartite-girth10-rect")
def g6(s):
    b = [(ord(c) - 63 >> i) & 1 for c in s.strip()[1:] for i in range(5, -1, -1)]; n = ord(s[0]) - 63; it = iter(b)
    return n, [(i, j) for j in range(n) for i in range(j) if next(it)]
def split(N, ed, m):
    adj = collections.defaultdict(set)
    for a, b in ed: adj[a].add(b); adj[b].add(a)
    comps, seen = [], set()
    for v in range(N):
        if v in seen: continue
        lay = [[v], []]; seen.add(v); q = [(v, 0)]
        for u, p in q:
            for t in adj[u]:
                if t not in seen: seen.add(t); lay[1 - p].append(t); q.append((t, 1 - p))
        comps.append(lay)
    def go(i, A, B):
        if len(A) > m: return None
        if i == len(comps): return (A, B) if len(A) == m else None
        x, y = comps[i]; return go(i + 1, A + x, B + y) or go(i + 1, A + y, B + x)
    A, B = go(0, [], []); return [{B.index(t) for t in adj[a]} for a in A], len(B)
def main():
    seed, secs, nmax = map(int, sys.argv[1:4]); low = len(sys.argv) > 4
    rng = random.Random(seed); t0 = time.time(); cnt = collections.Counter(); bad = 0
    rows = [r for r in csv.DictReader(open(R10 + "/exact_table.csv")) if int(r["m"]) + int(r["n"]) <= nmax and int(r["m"]) >= (5 if nmax < 40 else 20)]
    while time.time() - t0 < secs:
        r = rng.choice(rows); N, ed = g6(open(R10 + "/" + r["cert"]).read()); R, n = split(N, ed, int(r["m"])); m = len(R)
        C = [{a for a in range(m) if j in R[a]} for j in range(n)]
        for _ in range(rng.choice([0, 0, 1, 2, 4])):
            a = rng.choice([a for a in range(m) if R[a]]); j = rng.choice(sorted(R[a])); R[a].remove(j); C[j].remove(a)
        if rng.random() < .6:
            e = [(a, j) for a in range(m) for j in range(n)]; rng.shuffle(e)
            for a, j in e:
                if j not in R[a] and T.far_enough(R, C, a, j): R[a].add(j); C[j].add(a)
        if rng.random() < .5: R, C, m, n = C, R, n, m
        E = sum(map(len, R)); U0 = T.UG(R, C); U = (lambda a, b: U0(a, b) - 1) if low else U0
        prof = dict(sorted(collections.Counter(map(len, C)).items()))
        for p in ([None, prof] if E > m else [None]):
            try:
                if p and p not in enc2.profiles(m, n, E, max(0, E - U(min(m, n-1), max(m, n-1)))): ok = False; M = None
                else: M = enc2.build(m, n, E, U, profile=p); ok = not M.trivial and T.solve(M, T.label(R, C, M.root))
            except (IndexError, ValueError, AssertionError) as x: cnt["crash " + type(x).__name__] += 1; continue
            cnt["ok" if ok else "BAD"] += 1; bad += not ok
            if M: cnt["rlo%d clo%d" % (M.rlo, M.clo)] += 1; cnt["prof"] += p is not None; cnt["maxsize"] = max(cnt["maxsize"], m + n)
            if not ok and not low: print("FAIL", m, n, E, p, R, flush=True)
    print("wit", sys.argv[1:], dict(cnt), "bad", bad)
main()
