#!/usr/bin/env python3
"""Column-size profiles that survive the ball-counting inequality (Lemma 2 of README.md).

profiles(m,n,E): every multiset of n column sizes, all >= 2, with sum E, for which a
girth>=10 graph is not excluded by Lemma 2; returned as (sizes, W, q, slack).
"""
import sys


def parts(total, largest):
    """partitions of total into parts <= largest, as {part: multiplicity}"""
    if total == 0:
        yield {}
        return
    if largest == 0:
        return
    for c in range(total // largest, -1, -1):
        for q in parts(total - c * largest, largest - 1):
            d = dict(q)
            if c:
                d[largest] = c
            yield d


def min_square_sum(W, lows):
    """min of sum w_i^2 over integers w_i >= lows[i] with sum W (greedy; optimal by convexity)."""
    w = list(lows)
    if sum(w) > W:
        return None
    for _ in range(W - sum(w)):
        i = min(range(len(w)), key=lambda i: w[i])
        w[i] += 1
    return sum(v * v for v in w)


def profiles(m, n, E, refined=True):
    out = []
    for d in parts(E - 2 * n, max(E - 2 * n, 0)):
        if sum(d.values()) > n:
            continue
        a = {2 + k: c for k, c in d.items()}
        if n > sum(d.values()):
            a[2] = n - sum(d.values())
        if max(a) > m:
            continue
        W = sum(k * (k - 1) * c for k, c in a.items())
        Q = sum(k * (k - 1) ** 2 * c for k, c in a.items())
        big = max(a)
        lows = [big - 1] * big + [0] * (m - big) if refined else [0] * m
        s = min_square_sum(W, lows)
        if s is None or m + W + s - Q > m * m:
            continue
        q = W // m
        # slack for the plain bound: sum (w-q)(w-q-1) + #{ordered pairs at distance > 4}
        slack = m * m - m - W + Q - ((2 * q + 1) * W - q * (q + 1) * m)
        out.append((a, W, q, slack))
    return out


if __name__ == "__main__":
    for p in profiles(*map(int, sys.argv[1:4])):
        print("sizes %s W=%d q=%d slack=%d" % p)
