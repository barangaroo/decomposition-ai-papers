"""Exercise the actual graph maps and check rejection of mutated certificates."""

import csv
import json
from ast import literal_eval
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path

from nonlinear import lift
from replay_extensions import accepted, check_floor, obstruction
from certify import solve

if not __debug__:
    raise RuntimeError("enable assertions")
ROOT = Path(__file__).resolve().parent


def reject(check, *args):
    try:
        check(*args)
    except AssertionError:
        return
    raise AssertionError("corrupted certificate accepted")


def exercise(M, g, w):
    image = lift(M, g, w)
    (a, b), (c, d), (_, e) = w["source"]
    u, t = w["frame"]
    X = [g * (u[0] * r + u[1] * s) for r, s in M]
    Y = [g * (t[0] * r + t[1] * s) for r, s in M]
    # Traversal modulo the planar period lattice using adjugate coordinates.
    D = abs(a * d - b * c)
    pending = [(0, 0)] if D else [(k, -k) for k in range(-25, 26)]
    seen = set()
    while pending:
        x, y = pending.pop()
        key = ((d * x - b * y) % D, (a * y - c * x) % D) if D else (x, y)
        if key in seen:
            continue
        seen.add(key)
        if D:
            pending.extend([(x + 1, y), (x, y + 1)])
        z = len(seen) % e - e
        point = image(x, y, z)
        for step in [(x + 1, y, z), (x, y + 1, z), (x, y, z + 1)]:
            assert sum(abs(i - j) for i, j in zip(image(*step), point)) == 1
        for shift, goal in [((x + a, y + c, z), X), ((x + b, y + d, z + e), Y)]:
            assert [i - j for i, j in zip(image(*shift), point)] == goal
    assert len(seen) == (D or 51)
    for z in range(-e, e):
        assert (
            sum(abs(i - j) for i, j in zip(image(-3, -7, z + 1), image(-3, -7, z))) == 1
        )
    return len(seen)


def run():
    with (ROOT / "panel.csv").open() as f:
        panel = {int(row["id"]): row for row in csv.DictReader(f)}
    total = count = mutations = 0
    for line in (ROOT / "extensions.jsonl").read_text().splitlines():
        record = json.loads(line)
        row = panel[record["id"]]
        M = literal_eval(row["columns"])
        rho = F(row["rho"])
        g = record.get("g")
        bad = deepcopy(record)
        if "nonlinear" in record:
            total += exercise(M, g, record["nonlinear"])
            count += 1
            bad["nonlinear"]["source"][2][1] += 2
            reject(check_floor, M, g, rho, bad["nonlinear"])
        elif "rigidity" in record:
            assert solve(M, 1)["density"] == str((1 - rho) / 2)
            D = record["rigidity"]["divisor"]
            for scale in range(3, 2 * D + 2, 2):
                ans = solve(M, scale)
                if scale % D == 0:
                    assert ans["density"] == str((1 - rho / scale) / 2)
                else:
                    assert ans["density"] is None
                    assert (
                        ans[
                            "no_sharp_comparison_from_rank_two_with_at_most_three_steps"
                        ]["divisor"]
                        == D
                    )
            bad["rigidity"]["divisor"] += 1
            reject(obstruction, M, rho, bad["rigidity"])
        elif "words" in record:
            bad["words"][0][1][0] += 1
            reject(accepted, M, g, rho, bad)
        else:
            continue
        mutations += 1
    assert count == 48 and mutations == 292
    print(
        count,
        "nonlinear maps,",
        total,
        "grid samples,",
        mutations,
        "mutations rejected",
    )


if __name__ == "__main__":
    run()
