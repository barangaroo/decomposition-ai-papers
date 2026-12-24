"""Exact enumeration of all maximum independent sets of C_9^2 by a cyclic transfer matrix over rows.
A set is a cyclic sequence of 9 row sets (independent sets of C_9), consecutive rows (incl. row 8 -> row 0) far apart."""
import itertools, sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
P = 9
def d9(a, b):
    t = (a - b) % P; return min(t, P - t)
rows = [frozenset(s) for k in range(5) for s in itertools.combinations(range(P), k)
        if all(d9(a, b) >= 2 for a, b in itertools.combinations(s, 2))]
def ok(A, B):
    return all(d9(a, b) >= 2 for a in A for b in B)
comp = {A: [B for B in rows if ok(A, B)] for A in rows}
NEG = -10**9
best = 0; S18set = set()
for A in rows:
    # g[k][B] = max weight of rows k..8 given row k = B and row 8 compatible with A (rows 1..8)
    g = [dict() for _ in range(P)]
    for B in rows:
        g[P - 1][B] = len(B) if ok(B, A) else NEG
    for k in range(P - 2, 0, -1):
        for B in rows:
            g[k][B] = len(B) + max(g[k + 1][C] for C in comp[B])
    val = len(A) + max(g[1][B] for B in comp[A])
    if val > best:
        best = val; S18set = set()
    if val == best:
        def rec(seq, k, need):
            if k == P:
                if need == 0: S18set.add(frozenset((x, y) for x in range(P) for y in seq[x]))
                return
            for B in comp[seq[-1]]:
                if g[k][B] == need:
                    rec(seq + [B], k + 1, need - len(B))
        rec([A], 1, best - len(A))
S18 = sorted(S18set, key=sorted)
if __name__ == '__main__':
    print('independent row sets', len(rows), 'alpha(C9^2) =', best, 'number of maximum sets', len(S18))
    assert best == 18 and len(S18) == 36
