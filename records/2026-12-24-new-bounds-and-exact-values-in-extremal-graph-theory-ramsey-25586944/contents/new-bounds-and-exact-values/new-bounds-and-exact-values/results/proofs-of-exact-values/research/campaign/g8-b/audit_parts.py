def parts(t, mx, k):
    """partitions of t into at most k parts, each <= mx, largest first"""
    if t == 0: yield (); return
    if k == 0: return
    for a in range(min(t, mx), 0, -1):
        for r in parts(t - a, a, k - 1): yield (a,) + r
