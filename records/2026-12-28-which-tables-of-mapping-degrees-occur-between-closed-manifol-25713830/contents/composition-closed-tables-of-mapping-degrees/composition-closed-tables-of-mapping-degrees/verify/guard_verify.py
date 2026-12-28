"""Compare graph reachability on residues to repeated passages through the new vertex."""
import argparse
from itertools import product

if not __debug__:
    raise SystemExit("This check requires assertions.")

modulus = 3
subsets = [frozenset(x for x, chosen in enumerate(z) if chosen)
           for z in product([False, True], repeat=modulus)]
E = frozenset()
I = frozenset({0})
S = frozenset({1})
T = frozenset({2})
G = frozenset(range(3))


def reaches_extra(edges, old, i):
    seen = {(i, 0)}
    pending = [(i, 0)]
    while pending:
        u, x = pending.pop()
        for v in range(3):
            for a in edges[u][v]:
                y = (x+a) % modulus
                if v < 2 and y not in old[i][v]:
                    return True
                if (v, y) not in seen:
                    seen.add((v, y))
                    pending.append((v, y))
    return False


def excursion(old, incoming, outgoing, loops, mutate):
    choices = {0}
    # Any shortest sequence to a residue has at most two steps.
    for _ in range(0 if mutate else 2):
        choices |= {(x+y) % modulus for x in choices for y in loops}
    return all((x+t+y) % modulus in old[i][j]
               for i, j in product((0, 1), repeat=2)
               for x in incoming[i] for t in choices for y in outgoing[j])


def run(mutate):
    examples = [((I, I), (E, I)), ((I, S), (T, I)), ((I, I|S), (E, I)),
                ((G, G), (E, I)), ((G, G), (G, G))]
    counts = []
    for old in examples:
        count = 0
        for a, b, c, d, loops in product(subsets, repeat=5):
            graph = [(*old[0], a), (*old[1], b), (c, d, loops)]
            valid = not any(reaches_extra(graph, old, i) for i in (0, 1))
            assert excursion(old, (a, b), (c, d), loops, mutate) == valid, graph
            count += valid
        counts.append(count)
    assert counts == [1046, 1070, 1088, 4592, 32768]
    print(f"Graph reachability in all {5 * 8**5} cases gave counts {counts}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    run(parser.parse_args().mutate)
