"""Rank-one strip criterion. Run directly for the E10 experiment."""

import json
import sys
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def phase_test(k, l, free):
    """Test the normalized active character l/k and free values in [0,1)."""
    if not l:
        return not any(free)
    if (2 * l) % k in (1, k - 1) and all(k - 1 <= 2 * k * x <= k + 1 for x in free):
        return True
    if k == 5 and l in (1, 4):
        return all(5 * x in (1, 4) for x in free)
    if k == 3:
        return all(3 * x in (0, 1, 2) for x in free) or all(9 * x in (1, 3, 6, 8) for x in free)
    return False


def succeeds(m, normal):
    """The half-open strip uses the given oriented generator m. Return existence."""
    if not m or len(m) != len(normal) or any(type(i) is not int for v in (m, normal) for i in v):
        raise ValueError("expected two integer vectors of the same dimension")
    n = sum(x * y for x, y in zip(m, normal))
    k = sum(map(abs, m))
    if not n or k < 2:
        raise ValueError("noncomplementary strip or trivial step")
    if not k % 2:
        return True
    chi = [(F(t if x >= 0 else -t, n) - 1) / 2 % 1 for x, t in zip(m, normal)]
    values = {c for c, x in zip(chi, m) if x}
    if len(values) != 1:
        return False
    l = k * values.pop()
    assert l.denominator == 1
    return phase_test(k, int(l), [c for c, x in zip(chi, m) if not x])


def engine(h):
    # On Z the E10 verifier matches a cyclic stripe with the exact maximum
    # on an induced odd cycle. The restricted graph rescales to step h.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "engines/engine-kit"))
    from e10.windows import verify

    k = 2 * h + 1
    full = verify(
        {
            "D": [[1], [2 * h]],
            "points": [[i] for i in range(k)],
            "weights": [1] * k,
            "coeff": [h],
            "m": h,
            "N": k,
        }
    )
    reduced = verify(
        {"D": [[h]], "points": [[0], [h]], "weights": [1, 1], "coeff": [1], "m": h, "N": 2 * h}
    )
    assert full == F(h, k) and reduced == F(1, 2)
    assert not succeeds([1, 2 * h], [1, 0]) and succeeds([1, 2 * h], [1, 1])
    return {
        "m": [1, 2 * h],
        "unrestricted": str(full),
        "prescribed": str(reduced / 2),
        "ratio": str(reduced / 2 / full),
    }


if __name__ == "__main__":
    print(json.dumps([engine(h) for h in range(1, 25)], indent=2))
