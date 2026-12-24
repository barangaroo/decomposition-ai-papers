"""Exhaustive check of Lemma 10 (Lemma U) of the paper for 3 <= h <= HMAX.
Valid L: L in [1,2h-1], h in L, exactly one element of each pair {x,2h-x} (x<h), 2h not a subset sum.
Claim: [2h+1, 2h+d] is inside Sigma(L), d = min L, except (h,L) = (4,{2,4,5,7}).
Also checks the corollary used in the proof: the closure B* of Sigma(L) under +L is all of [2h+1, X] (X = 6h),
except for the same L, where it is {9} u [11, X]."""
import itertools, sys
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
bad = 0
for h in range(3, HMAX + 1):
    u = 2 * h; count = 0
    for choice in itertools.product((0, 1), repeat=h - 1):
        L = sorted([h] + [(x if c == 0 else u - x) for x, c in zip(range(1, h), choice)])
        S = 1
        for a in L: S |= S << a
        if (S >> u) & 1: continue
        count += 1
        d = L[0]
        ok = all((S >> x) & 1 for x in range(2 * h + 1, 2 * h + d + 1))
        exc = (h == 4 and L == [2, 4, 5, 7])
        if ok == exc:
            bad += 1; print("LEMMA U FAILS", h, L)
        X = 6 * h; B = set()
        for x in range(2 * h + 1, X + 1):
            if (S >> x) & 1 or any(x - l in B for l in L): B.add(x)
        full = B == set(range(2 * h + 1, X + 1))
        if full == exc:
            bad += 1; print("CLOSURE CLAIM FAILS", h, L, sorted(set(range(2*h+1, X+1)) - B))
    print(f"h={h} valid_L={count}", flush=True)
print("failures =", bad)
assert bad == 0
