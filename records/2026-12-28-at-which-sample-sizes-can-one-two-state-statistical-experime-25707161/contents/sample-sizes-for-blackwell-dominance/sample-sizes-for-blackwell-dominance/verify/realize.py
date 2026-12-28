"""Print an exact pair realizing all requested sizes, plus a finite-horizon replay."""
import argparse
import json
import sys
from math import gcd
from check import block, compare, multiply


def pairs(G, N, mode, tie):
    if not G:
        # Every positive size fails, including when the horizon is short.
        if mode == "cdf":
            return {1: 1}, {0: 1}
        k = 2 if mode == "test" else 1
        return {1: 1+k}, {0: k, 2: 1}
    if min(G) == 1:
        return {0: 1, 1: 1}, {0: 1, 1: 1}
    return block(G, N, mode, tie)


def encode(p, mode):
    data = dict(values=sorted(p), masses=[p[j] for j in sorted(p)])
    data["normalizer"] = sum(data["masses"])
    if mode == "test":
        second = [p[j] << j for j in sorted(p)]
        data.update(second_masses=second, second_normalizer=sum(second))
    return data


def realize(G, N, mode="test", tie=False):
    """Positive generator list. Empty means no successes. Use the last gap for a cofinite set."""
    if not __debug__:
        raise RuntimeError("Assertions required")
    G = sorted(set(G))
    if N < 1 or any(g < 1 for g in G):
        raise ValueError("Use positive integers")
    method = "test" if mode == "majorization" else mode
    p, q = pairs(G, N, method, tie)
    assert sum(p.values()) == sum(q.values())
    good = {0}
    x = y = {0: 1}
    for n in range(1, N+1):
        if any(n-g in good for g in G):
            good.add(n)
        x, y = multiply(x, p), multiply(y, q)
        assert compare(x, y, method) == (n in good)
    good.remove(0)
    # A full run of min(G) successes generates the entire future by addition.
    tail = None
    if G and min(G) <= N and all(j in good for j in range(N-min(G)+1, N+1)):
        tail = 1 + max(set(range(1, N+1)) - good, default=0)
    out = {"order": mode, "generators": G, "through": N, "successes": sorted(good),
           "all_sizes_from": tail,
           "meaning": "Successes are exact through the horizon. A null tail gives no cutoff."}
    if mode == "majorization":
        # A column at j has 2**j times as much mass before normalization
        # in the second row. Split it into p[j]*2**j uniform labels.
        J = max(max(p), max(q))
        def runs(r):
            return [{"value": 1 << (J-j), "count": r[j] << j} for j in sorted(r)]
        out.update(x=runs(q), y=runs(p), normalizer=sum(p.values()) << J)
        assert sum(v["count"] for v in out["x"]) == sum(v["count"] for v in out["y"])
        out["convention"] = "Divide each value by normalizer. Compare tensor powers x majorized by y."
    else:
        out.update(left=encode(p, method), right=encode(q, method))
        out["convention"] = {
            "test": "The first row is masses over normalizer. Use second_masses and second_normalizer for row two. Left dominates right.",
            "cdf": "Compare sums at integer values. Left is stochastically smaller.",
            "convex": "Compare sums at integer values. Left is more dispersed in convex order."
        }[mode]
    if G:
        out["gcd"] = gcd(*G)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generators", nargs="*", type=int)
    parser.add_argument("--through", type=int, required=True)
    parser.add_argument("--order", default="test", choices=["test", "convex", "cdf", "majorization"])
    parser.add_argument("--tie", action="store_true", help="Include the common initial atom of Lemma 2.")
    args = parser.parse_args()
    if args.through < 1 or any(x < 1 for x in args.generators):
        parser.error("Use positive integers")
    # All numbers below are derived locally. Do not truncate large exact integer values.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(json.dumps(realize(args.generators, args.through, args.order, args.tie), indent=2))


if __name__ == "__main__":
    main()
