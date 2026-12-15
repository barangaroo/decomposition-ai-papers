"""Second, independent finite check of Theorem 3 on small boards. Exact integers only.

Independently of bishop_powers.py: adjacency in B_{p,q} is the test |dx| = |dy| > 0;
B^t is formed by boolean matrix powers (distance <= t); then
  * alpha(B^t) is computed by exhaustive branch and bound,
  * a clique of size ceil(p min(q,w)/2) is found by exhaustive search (chi lower bound),
  * a proper colouring of B^t with that many colours is found by exhaustive
    backtracking (chi upper bound),
and both are compared with the formulas of Theorem 3. Boards 2 <= p <= 4,
p <= q <= 10, powers 2 <= t <= 5.
"""
from itertools import product


def power_graph(p, q, t):
    cells = [(x, y) for x in range(q) for y in range(p)]
    n = len(cells)
    adj = [0] * n
    for i, (x, y) in enumerate(cells):
        for j, (u, v) in enumerate(cells):
            if i != j and abs(x - u) == abs(y - v):
                adj[i] |= 1 << j
    reach = [a | (1 << i) for i, a in enumerate(adj)]   # within distance <= 1
    for _ in range(t - 1):
        new = []
        for i in range(n):
            r, m = reach[i], reach[i]
            while m:
                j = (m & -m).bit_length() - 1
                m &= m - 1
                r |= adj[j]
            new.append(r)
        reach = new
    return n, [reach[i] & ~(1 << i) for i in range(n)]


def alpha(n, g):
    best = 0

    def rec(cand, size):
        nonlocal best
        if size + bin(cand).count("1") <= best:
            return
        if not cand:
            best = max(best, size)
            return
        v = (cand & -cand).bit_length() - 1
        rec(cand & ~(1 << v) & ~g[v], size + 1)
        rec(cand & ~(1 << v), size)

    rec((1 << n) - 1, 0)
    return best


def has_clique(n, g, k):
    def rec(cand, size):
        if size >= k:
            return True
        if size + bin(cand).count("1") < k:
            return False
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            if rec(cand & g[v], size + 1):
                return True
            if size + bin(cand).count("1") < k:
                return False
        return False

    return rec((1 << n) - 1, 0)


def colourable(n, g, k):
    order = sorted(range(n), key=lambda v: -bin(g[v]).count("1"))
    colour = [-1] * n

    def rec(i):
        if i == n:
            return True
        v = order[i]
        used = {colour[u] for u in range(n) if (g[v] >> u) & 1 and colour[u] >= 0}
        top = max(colour) + 1 if max(colour) >= 0 else 0
        for c in range(min(k, top + 1)):
            if c not in used:
                colour[v] = c
                if rec(i + 1):
                    return True
                colour[v] = -1
        return False

    return rec(0)


if __name__ == "__main__":
    count = 0
    for p in range(2, 5):
        for q in range(p, 11):
            for t in range(2, 6):
                n, g = power_graph(p, q, t)
                w = (t - 1) * (p - 1) + 2
                a_formula = 2 * (-(-q // w))
                c_formula = -(-(p * min(q, w)) // 2)
                assert alpha(n, g) == a_formula, (p, q, t)
                assert has_clique(n, g, c_formula), (p, q, t)
                assert colourable(n, g, c_formula), (p, q, t)
                count += 1
    print(f"bishop brute force: alpha and chi of B^t match Theorem 3 on {count} (board, power) cases")
