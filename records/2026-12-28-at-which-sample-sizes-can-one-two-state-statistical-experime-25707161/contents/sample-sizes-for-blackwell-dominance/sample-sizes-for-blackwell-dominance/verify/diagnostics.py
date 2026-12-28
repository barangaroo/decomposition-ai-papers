"""Extra finite checks of all addition-closed restrictions through seven."""
from itertools import product
from realize import realize
from verify import hist, sorted_order

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def patterns(horizon):
    for bits in product((0, 1), repeat=horizon):
        wanted = [j+1 for j, v in enumerate(bits) if v]
        if any(p+q <= horizon and p+q not in wanted for p in wanted for q in wanted):
            continue
        generators = [j for j in wanted if not any(j-x in wanted for x in wanted)]
        yield generators, wanted


def membership(generators, horizon):
    # Direct bounded sumsets, adjoining one generator at a time.
    values = {0}
    for g in sorted(set(generators)):
        values = {r+i*g for r in values for i in range(1+horizon//g) if r+i*g <= horizon}
    return sorted(values-{0})


def replay(G, wanted, method, tied, horizon):
    result = realize(G, horizon, method, tied)
    assert result["successes"] == wanted
    if method == "majorization":
        def runs(name):
            rows = [(r["value"], r["count"]) for r in result[name]]
            assert sum(u*v for u, v in rows) == result["normalizer"]
            return rows
        for i in range(1, horizon+1):
            x, y = [hist(runs(key), i, True) for key in ("x", "y")]
            assert sorted_order(x, y, largest=True) == (i in wanted)
    else:
        def counts(name):
            row = result[name]
            return list(zip(row["values"], row["masses"]))
        for i in range(1, horizon+1):
            left, right = (hist(counts(law), i) for law in ("left", "right"))
            if method == "test":
                left, right = ({2**x: v for x, v in w.items()} for w in (left, right))
            assert sorted_order(left, right, pointwise=(method == "cdf")) == (i in wanted)
    return horizon


def main():
    horizon = 7
    cases = list(patterns(horizon))
    assert len(cases) == 27
    # Compare with the image of all 128 generator selections through seven.
    outputs = {tuple(membership([i+1 for i in range(horizon) if bit >> i & 1], horizon))
               for bit in range(1 << horizon)}
    assert outputs == {tuple(wanted) for G, wanted in cases}
    total = 0
    for method, tied in product(("cdf", "convex", "test", "majorization"), (False, True)):
        for G, wanted in cases:
            assert membership(G, horizon) == wanted
            total += replay(G, wanted, method, tied, horizon)
    assert total == 1512
    print("All 27 patterns through seven match. The four formats and two atom settings give 1512 checks.")


if __name__ == "__main__":
    main()
