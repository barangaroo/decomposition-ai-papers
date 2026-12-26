#!/usr/bin/env python3
"""Referee ground truth. No SAT, no project code. All systems (lines size>=2; two lines share <=1 point; no 3 distinct
lines pairwise meeting in 3 distinct points) on m points up to isomorphism, by adding one point at a time
(deleting a point and the lines that become singletons keeps a system valid, so this reaches everything).
Self-check for m<=6: labelled count from orbit sizes vs. direct backtracking over sets of subsets."""
import itertools, math, sys, pickle, collections
def valid(lines):
    for a, b in itertools.combinations(lines, 2):
        if len(a & b) > 1: return False
    for a, b, c in itertools.combinations(lines, 3):
        x, y, z = a & b, a & c, b & c
        if x and y and z and len(x | y | z) == 3: return False
    return True
def canon(m, S):
    """smallest relabelling among orders compatible with an invariant refinement; returns (form, #automorphisms)"""
    col = {v: tuple(sorted(len(l) for l in S if v in l)) for v in range(m)}
    for _ in range(3):
        col = {v: (col[v], tuple(sorted(tuple(sorted(map(repr, (col[u] for u in l if u != v)))) for l in S if v in l))) for v in range(m)}
        r = {c: i for i, c in enumerate(sorted(set(col.values()), key=repr))}; col = {v: (r[col[v]],) for v in col}
    cl = collections.defaultdict(list)
    for v in range(m): cl[col[v]].append(v)
    best = None; cnt = 0
    for ps in itertools.product(*[itertools.permutations(cl[c]) for c in sorted(cl)]):
        pos = {v: i for i, v in enumerate(itertools.chain(*ps))}
        f = tuple(sorted(tuple(sorted(pos[v] for v in l)) for l in S))
        if best is None or f < best: best = f; cnt = 1
        elif f == best: cnt += 1
    return best, cnt
def extend(m, S):
    """systems on m+1 points whose deletion of point m is S: choose disjoint old lines to extend, and old points for 2-lines"""
    S = [frozenset(l) for l in S]
    def rec(i, used, ext):
        if i == len(S):
            free = [v for v in range(m) if v not in used]
            for k in range(len(free) + 1):
                for t in itertools.combinations(free, k):
                    N = [l | {m} if l in ext else l for l in S] + [frozenset((v, m)) for v in t]
                    if valid(N): yield N
            return
        yield from rec(i + 1, used, ext)
        if not (S[i] & used): yield from rec(i + 1, used | S[i], ext | {S[i]})
    yield from rec(0, frozenset(), frozenset())
def labelled(m):
    subs = [frozenset(c) for k in range(2, m + 1) for c in itertools.combinations(range(m), k)]
    def ok(cur, s):
        if any(len(s & a) > 1 for a in cur): return False
        for a, b in itertools.combinations(cur, 2):
            x, y, z = a & b, a & s, b & s
            if x and y and z and len(x | y | z) == 3: return False
        return True
    def rec(i, cur):
        n = 1
        for j in range(i, len(subs)):
            if ok(cur, subs[j]): n += rec(j + 1, cur + [subs[j]])
        return n
    return rec(0, [])
if __name__ == '__main__':
    M = int(sys.argv[1]); cur = {(): 1}
    for m in range(1, M + 1):
        nxt = {}
        for S in cur:
            for N in extend(m - 1, S):
                f, a = canon(m, N); nxt[f] = a
        cur = nxt; lab = sum(math.factorial(m) // a for a in cur.values())
        d = labelled(m) if m <= 6 else None
        print('m', m, 'iso classes', len(cur), 'labelled', lab, 'direct', d, flush=True); assert d is None or d == lab
        pickle.dump(list(cur), open(f'{sys.argv[2]}/sys{m}.pkl', 'wb'))
