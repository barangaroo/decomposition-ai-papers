"""Mutation tests: each verifier must reject a corrupted input.

1. leapers.py: the periodic witness with one extra cell removed from the omitted set C
   (a selected cell added) must fail the odd-independence assertion.
2. torus_equality.py: the characterisation with one predicted equality set dropped
   must fail the comparison on the 4 x 4 torus.
3. bishop_powers.py: the block colouring built with width w + 1 instead of w must
   fail an assertion.
4. bishop_bruteforce.py: the independence formula with blocks of width w + 1 must
   disagree with the exhaustive value on some small board.
Each test prints REJECTED only if the expected AssertionError was raised; otherwise
this script itself fails.
"""
import leapers
import torus_equality
import bishop_powers
import bishop_bruteforce


def expect_failure(name, fn):
    try:
        fn()
    except AssertionError:
        print(f"mutation {name}: REJECTED (AssertionError raised as expected)")
        return
    raise SystemExit(f"mutation {name}: NOT rejected")


def mutated_leaper():
    period, selected = leapers.pattern(1, 2)

    def bad(x, y):
        if (x % period, y % period) == (0, 0):
            return not selected(x, y)
        return selected(x, y)

    leapers.pattern = lambda a, b: (period, bad)
    try:
        leapers.check_witness(1, 2)
    finally:
        import importlib
        importlib.reload(leapers)


def mutated_torus():
    original = torus_equality.predicted_equality_sets

    def dropped(verts, nbr):
        s = set(original(verts, nbr))
        if s:
            s.pop()
        return s

    torus_equality.predicted_equality_sets = dropped
    try:
        torus_equality.check_torus((4, 4))
    finally:
        torus_equality.predicted_equality_sets = original


def mutated_bishop():
    src = open(bishop_powers.__file__).read()
    src = src.replace("width = (power - 1) * span + 2", "width = (power - 1) * span + 3")
    assert "span + 3" in src
    ns = {"__name__": "mutant"}
    exec(compile(src, "bishop_powers_mutant", "exec"), ns)
    for p in range(2, 6):
        for q in range(p, 14):
            ns["check"](p, q)


def mutated_bruteforce():
    for p in range(2, 5):
        for q in range(p, 11):
            for t in range(2, 6):
                n, g = bishop_bruteforce.power_graph(p, q, t)
                w = (t - 1) * (p - 1) + 3
                assert bishop_bruteforce.alpha(n, g) == 2 * (-(-q // w))


if __name__ == "__main__":
    expect_failure("leaper witness, one cell flipped", mutated_leaper)
    expect_failure("torus characterisation, one set dropped", mutated_torus)
    expect_failure("bishop colouring, block width w+1", mutated_bishop)
    expect_failure("bishop alpha formula, block width w+1", mutated_bruteforce)
    print("all mutations rejected")
