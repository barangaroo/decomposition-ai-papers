"""Proposition 2 and the base case, by exhaustive search (standard library only).
- Every simple arrangement of n = 4 or n = 5 pseudolines (all reduced words of the longest permutation:
  16 for n = 4, 768 for n = 5) has projective graph with odd chromatic number exactly 5.
- The same arrangements have Euclidean graph with odd chromatic number 4.
- The doubled regular triangle (n = 6) has Euclidean odd chromatic number 3."""
from common import graph, is_odd_colouring, doubled_word


def reduced_words(n):
    out = []; pos = list(range(n)); w = []
    def rec():
        if len(w) == n * (n - 1) // 2:
            out.append(tuple(w)); return
        for r in range(1, n):
            if pos[r - 1] < pos[r]:
                w.append(r); pos[r - 1], pos[r] = pos[r], pos[r - 1]; rec()
                pos[r - 1], pos[r] = pos[r], pos[r - 1]; w.pop()
    rec(); return out


def chi_odd(adj, kmax=6):
    vs = sorted(adj, key=lambda v: -len(adj[v]))
    for k in range(1, kmax + 1):
        col = {}
        def bt(i, used):
            if i == len(vs):
                return is_odd_colouring(adj, col)
            v = vs[i]
            for c in range(min(k, used + 1)):        # colours introduced in order (symmetry breaking)
                if all(col.get(u) != c for u in adj[v]):
                    col[v] = c
                    if bt(i + 1, max(used, c + 1)): return True
                    del col[v]
            return False
        if bt(0, 0):
            return k
    return None


res = {}
for n in (4, 5):
    W = reduced_words(n)
    assert len(W) == {4: 16, 5: 768}[n]
    pv = {chi_odd(graph(n, list(w), True)[1]) for w in W}
    ev = {chi_odd(graph(n, list(w), False)[1]) for w in W}
    assert pv == {5} and ev == {4}, (n, pv, ev)
    res[n] = len(W)
n6, w6, _ = doubled_word(3)
assert chi_odd(graph(n6, w6)[1]) == 3
print(f"SMALL OK: all {res[4]} reduced words for n = 4 and all {res[5]} for n = 5 give projective odd chromatic "
      f"number 5 and Euclidean odd chromatic number 4; the doubled triangle (n = 6) has odd chromatic number 3")
