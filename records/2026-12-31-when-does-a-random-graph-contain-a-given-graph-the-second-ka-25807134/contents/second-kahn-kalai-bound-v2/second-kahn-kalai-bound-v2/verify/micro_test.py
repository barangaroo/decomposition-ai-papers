"""Exact finite tests of the failed-source second moment on a common product draw."""
import argparse
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O. Exact checks require assertions.")


def check(n, rho, arcs, k, mutate=False):
    """Each arc has (label, mass, child guard). A zero guard means the child is always good;
    a nonzero guard makes the child bad iff every bit of the guard is absent from W."""
    law = {w: rho**w.bit_count() * (1-rho)**(n-w.bit_count()) for w in range(1 << n)}
    assert sum(law.values()) == sum(mass for b, mass, guard in arcs) == 1
    assert all(0 <= b < 2**n and 0 <= guard < 2**n and mass > 0 for b, mass, guard in arcs)
    if not mutate:
        assert all(not (b & guard) for b, mass, guard in arcs)
    # Direct joint enumeration, without any change of measure.
    def child_bad(guard, w):
        return bool(w & guard) if mutate else guard and not (w & guard)

    bad = [sum(p for w,p in law.items() if child_bad(guard, w))
           for b, mass, guard in arcs]
    fail_by_y = dict.fromkeys(law, F(0))
    charged = [F(0)] * len(arcs)
    failed_by_source = [F(0)] * len(arcs)
    events = [set() for _ in arcs]
    long_charge = F(0)
    short_charge = F(0)
    for w,p in law.items():
        for source,(c,mc,gc) in enumerate(arcs):
            y = w | c
            if any(not b & ~y and (b & ~w).bit_count() <= k and not child_bad(guard, w)
                   for b, mb, guard in arcs):
                continue
            fail_by_y[y] += p*mc
            failed_by_source[source] += p
            events[source].add(w)
            for i,(b,mb,gb) in enumerate(arcs):
                if not b & ~y:
                    term = p*mc*mb/rho**b.bit_count()
                    charged[i] += term
                    if (b & c).bit_count() > k:
                        long_charge += term
                    else:
                        short_charge += term
    fail = sum(fail_by_y.values())
    moment = sum(p*p/law[y] for y,p in fail_by_y.items())
    assert fail**2 <= moment <= sum(charged)
    for i,(b,mb,gb) in enumerate(arcs):
        cost = sum(mc*mb/rho**((b & c).bit_count()) *
                   (1 if (b & c).bit_count() > k else bad[i]) for c,mc,gc in arcs)
        assert charged[i] <= cost, (i, charged[i], cost)
    # Stronger bound used for the large intersections. Failure is decreasing
    # for each source. Condition separately for every ordered pair.
    assert all(w & ~(1 << bit) in group
               for group in events for w in group for bit in range(n))
    assert long_charge <= sum(
        mc*failed_by_source[j]*mb/rho**((b & c).bit_count())
        for j,(c,mc,_) in enumerate(arcs) for b,mb,_ in arcs if (b & c).bit_count() > k)
    assert short_charge <= sum(
        mc*mb*bad[i]/rho**((b & c).bit_count())
        for c,mc,_ in arcs for i,(b,mb,_) in enumerate(arcs) if (b & c).bit_count() <= k)
    # Full-hit calculation using direct enumeration.
    z = {w: sum(m/rho**b.bit_count() for b,m,g in arcs if b & ~w == 0) for w in law}
    missed = [w for w in law if all(b & ~w or child_bad(g, w) for b,_,g in arcs)]
    assert sum(law[w]*z[w] for w in law) == 1
    assert sum(law[w]*z[w] for w in missed) <= max(bad)
    return fail, moment


def main():
    parser = argparse.ArgumentParser()
    g = parser.add_mutually_exclusive_group()
    g.add_argument("--base", action="store_true")
    g.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.base:
        # Only one arc, no children, no residual allowed.
        assert check(1, F(1, 2), [(1, F(1), 0)], 0) == (F(1, 2), F(1, 2))
        print("single-arc control")
        return
    if args.mutate:
        # Allow a child to read its incoming label. Both child events are
        # now "bit 0 present". For the first arc this ruins factorization.
        check(2, F(1,2), [(1,F(1,2),1), (2,F(1,2),1)], 1, mutate=True)
        return
    # Ordered pairs of arcs, including repeated and empty labels. Disjointness
    # is required along paths only. No independence between different children.
    n = 3
    choices = [(b, guard) for b in range(2**n) for guard in range(2**n) if not b & guard]
    cases = 0
    for (b,g),(c,h) in product(choices, repeat=2):
        for k in (0,1):
            check(n, F(1,3), [(b, F(1,3), g), (c, F(2,3), h)], k)
            cases += 1
    print(f"{cases} joint laws, plus overlapping four-arc examples")
    for k in (0, 1, 2):
        for rho in (F(1,8), F(1,2), F(6,7)):
            check(5, rho, [(3,F(1,6),12), (5,F(1,3),10), (24,F(1,4),7), (14,F(1,4),17)], k)


if __name__ == "__main__":
    main()
