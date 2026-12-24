"""Own profile enumerator for g8-theory, from README Lemmas 1-4.  profiles(M,N,K,a,b,U,mode) -> set of profiles.
A profile is a tuple (sorted, non-increasing) of branches; a branch is the non-increasing tuple of degrees of the other rows on one root column."""
import itertools as it
from functools import lru_cache
sq = lambda s, n: (lambda q, r: r * (q + 1) ** 2 + (n - r) * q * q)(*divmod(s, n))
def dmax(M, N, a, b):
    d = 0
    while 1 + (d + 1) * (b - 1) <= M and (d + 1) * (1 + (b - 1) * (a - 1)) <= N: d += 1
    return d
def small_ok(degs, need):            # degs any order; need[j] = least allowed sum of j smallest
    s = 0
    for j, d in enumerate(sorted(degs), 1):
        s += d
        if s < need[j]: return False
    return True
def seqs(k, tot, lo, hi):            # non-decreasing sequences
    if k == 0:
        if tot == 0: yield ()
        return
    for d in range(lo, min(hi, tot // k) + 1):
        for r in seqs(k - 1, tot - d, d, hi): yield (d,) + r
@lru_cache(None)
def joint_min(N, K, s, t, g, b, hic):
    """least sum over N columns of (t-1) L (d-1) + L^2, with b <= d <= hic, 0 <= L <= g d, sum d = K, sum L = s.  Own DP, layer by layer.
    Valid lower bound for the first two parts of Lemma 3(3): L_c = sum of mu_r over the rows r on c, and every mu_r <= g."""
    st = {(0, 0): 0}
    for i in range(N):
        nx = {}; left = N - i - 1
        for (k, l), v in st.items():
            for d in range(b, hic + 1):
                k2 = k + d
                if k2 + left * b > K or k2 + left * hic < K: continue
                for x in range(0, min(g * d, s - l) + 1):
                    y = v + (t - 1) * x * (d - 1) + x * x; q = (k2, l + x)
                    if y < nx.get(q, 10 ** 9): nx[q] = y
        st = nx
    return st.get((K, s), 10 ** 9)
JOINT = True
def degree_sequences(M, N, K, a, b, U, mode):
    R = [0] + [K - U(M - j, N) for j in range(1, M + 1)]; C = [0] + [K - U(M, N - j) for j in range(1, N + 1)]; out = []
    s = lambda d: max(d * (b - 1), C[d] - d)
    def part2(d):
        v = [d + max(n2 * (a - 1), R[n2] - n2) for n2 in range(max(s(d), 0), M)]
        return min(v) if v else 10 ** 9            # more collinear rows than there are rows: impossible
    for d in seqs(M, K, a, min(dmax(M, N, a, b), N)):
        if not small_ok(d, R): continue
        top = d[-1]; W = [part2(x) for x in (set(d) if mode == "w" else {top})]
        def part3(t):
            mu = [max(x - t, 0) for x in d]; S = sum(mu); z = sum(p * x for p, x in zip(mu, d))
            v = z + max((t - 1) * sum(p * s(x) for p, x in zip(mu, d)) + sq(z, N), joint_min(N, K, z, t, min(dmax(M, N, a, b), N) - t, b, min(dmax(N, M, b, a), M)) if JOINT else 0) - sum(p * p * x for p, x in zip(mu, d)) - S * sum(max(t - x, 0) for x in d); return -(-v // S)
        if mode == "w":
            T = (b - 1) * (sum(x * x for x in d) - K) + (a - 1) * (sq(K, N) - K) - (a - 1) * (b - 1) * K; W.append(-(-(K + max(T, 0)) // M)); W += [part3(t) for t in range(a, top)]
        elif top > a: W.append(part3(top - 1))
        if max(W) <= N: out.append((max(W), d))
    return out, R, C
def profiles(M, N, K, a, b, U, mode):
    DS, R, C = degree_sequences(M, N, K, a, b, U, mode); hi = min(dmax(M, N, a, b), N); hic = min(dmax(N, M, b, a), M); out = set()
    if not DS: return out
    cnts = [(W, [d.count(x) for x in range(hi + 1)], d[-1]) for W, d in DS]
    @lru_cache(None)
    def branches(cap, room):          # other rows' degrees on one column, non-increasing; they need sum(d-1) <= room further columns
        res = []
        def go(t, left):
            if len(t) + 1 >= b: res.append(t)
            if len(t) + 1 >= hic: return
            for d in range(min(t[-1] if t else cap, left + 1), a - 1, -1): go(t + (d,), left - d + 1)
        go((), room); return res
    def final(D, br):
        tree = [D] + [x for t in br for x in t]; l3 = sum(tree) - D - (len(tree) - 1); w = D + l3
        if len(tree) > M or w > N: return False
        c = [tree.count(x) for x in range(hi + 1)]
        if not any(W <= w and all(p <= q for p, q in zip(c, k)) and (mode == "w" or top == D) for W, k, top in cnts): return False
        rem = K - sum(tree); o = M - len(tree); F = N - w; dm = D if mode == "d" else hi        # edges meeting the tree rows = sum of their degrees
        if rem < a * o or rem < l3 * (b - 1) + F * b or rem > dm * o or rem > (D + F) * o: return False
        kn = [len(t) + 1 for t in br]; q, r = divmod(K - sum(kn), N - D) if N > D else (0, 0)
        if not small_ok(kn + [q + 1] * r + [q] * (N - D - r), C): return False
        # Lemma 1 for subsets of {root, its columns, collinear rows}: for each branch take the j lightest rows, with or without the column
        for root in (0, 1):
            st = {(root, 0): D * root}
            for t in br:
                up = sorted(t); nx = {}
                for (p, qn), e in st.items():
                    for j in range(len(up) + 1):
                        x = e + sum(up[:j])
                        for col in (0, 1):
                            y = x + (len(t) + 1 - j - root if col else 0); k = (p + j, qn + col)
                            if y < nx.get(k, 10 ** 9): nx[k] = y
                st = nx
            if any(K - e > U(M - p, N - qn) for (p, qn), e in st.items() if p + qn): return False
        return True
    for D in range(a, hi + 1):
        B = sorted(branches(D if mode == "d" else hi, N - D - (D - 1) * (b - 1) * (a - 1)), reverse=True)
        def rec(i, br, nr, l3):
            left = D - len(br)
            if not left:
                if final(D, br): out.add(tuple(br))
                return
            for j in range(i, len(B)):
                t = B[j]; r2 = nr + len(t); l = l3 + sum(t) - len(t)
                if r2 + (left - 1) * (b - 1) <= M and D + l + (left - 1) * (b - 1) * (a - 1) <= N: rec(j, br + [t], r2, l)
        rec(0, [], 1, 0)
    return out
