"""Second, independent check of words/word_n*.json (shares no code with common.py or doubling.py).
Crossing order on each wire from crossing times; 3-cycles found through the characterisation {la, lb, ab}
with all three pairs cyclically consecutive (Lemma 1(a)); edges on no 3-cycle collected and tested to form
one 5-cycle; then the bound of Lemma 2.  Usage: python3 recount.py [files...] (default: all shipped words)."""
import sys, os, json, glob
if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O.")

def check(path):
    D = json.load(open(path)); m, word = D["m"], D["word"]; n = m + 1
    perm = list(range(m)); when = {}
    for t, r in enumerate(word):
        assert 1 <= r < m, "letter out of range"
        a, b = perm[r - 1], perm[r]; key = (min(a, b), max(a, b))
        assert key not in when, "a pair crosses twice"
        when[key] = t; perm[r - 1], perm[r] = b, a
    assert len(when) == m * (m - 1) // 2, "not every pair crosses"
    order = {i: [m] + [j for _, j in sorted((when[(min(i, j), max(i, j))], j) for j in range(m) if j != i)] for i in range(m)}
    order[m] = list(range(m))
    pos = {l: {x: k for k, x in enumerate(order[l])} for l in order}
    def consec(l, a, b):
        d = (pos[l][a] - pos[l][b]) % (n - 1)
        return d in (1, n - 2)
    v = lambda a, b: frozenset((a, b))
    edges = {frozenset((v(l, order[l][k]), v(l, order[l][(k + 1) % (n - 1)]))) for l in range(n) for k in range(n - 1)}
    assert len(edges) == n * (n - 1), "edge count"
    used = set(); ntri = 0
    for l in range(n):
        for k in range(n - 1):
            a, b = order[l][k], order[l][(k + 1) % (n - 1)]
            if l < min(a, b) and consec(a, l, b) and consec(b, l, a):
                ntri += 1
                for e in ((v(l, a), v(l, b)), (v(l, a), v(a, b)), (v(l, b), v(a, b))):
                    fe = frozenset(e); assert fe not in used, "3-cycles share an edge"; used.add(fe)
    rest = edges - used; deg = {}
    for e in rest:
        for x in e: deg[x] = deg.get(x, 0) + 1
    five = len(rest) == 5 and len(deg) == 5 and set(deg.values()) == {2}
    bound = (n * (n - 1) - 5) // 3; V = n * (n - 1) // 2
    ok = n % 6 == 2 and ntri == bound and five and 3 * ((ntri + 2) // 2) < V
    return ok, n, ntri, len(rest), five

if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    files = sys.argv[1:] or sorted(glob.glob(os.path.join(here, "words", "word_n*.json")), key=lambda p: int(p.rsplit("_n", 1)[1][:-5]))
    assert files, "no words"
    res = [check(p) for p in files]
    for ok, n, t, r, five in res:
        print("n=%d: %d 3-cycles (bound %d), %d remaining edges, 5-cycle=%s -> %s" % (n, t, (n*(n-1)-5)//3, r, five, "ok" if ok else "FAIL"))
    assert all(r[0] for r in res), "a certificate failed"
    print("RECOUNT OK: n = %s; in each, the 3-cycles are edge-disjoint, reach (n(n-1)-5)/3, and the remaining 5 edges form a 5-cycle"
          % ", ".join(str(r[1]) for r in res))
