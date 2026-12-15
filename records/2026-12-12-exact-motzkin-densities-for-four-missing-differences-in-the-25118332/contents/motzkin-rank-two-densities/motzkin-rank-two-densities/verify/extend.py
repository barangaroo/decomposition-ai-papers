"""Generate the comparison classification and all below-cutoff odd cases beyond one."""

import csv
import json
from ast import literal_eval
from fractions import Fraction as F
from pathlib import Path

from certify import solve


def generate():
    with Path(__file__).with_name("panel.csv").open() as stream:
        for row in csv.DictReader(stream):
            M = literal_eval(row["columns"])
            i = int(row["id"])
            if not row["cutoff"]:
                obstruction = solve(M, 1)[
                    "no_sharp_comparison_from_rank_two_with_at_most_three_steps"
                ]
                yield {"id": i, "rigidity": obstruction}
                continue
            for g in range(3, int(row["cutoff"]), 2):
                r = solve(M, g)
                if "nonlinear" in r:
                    assert r["density"] == str((1 - F(row["rho"]) / g) / 2)
                    yield {
                        "id": i,
                        "g": g,
                        "excluded": r["no_three_word_decomposition"],
                        "nonlinear": r["nonlinear"],
                    }
                elif r["density"]:
                    assert r["density"] == str((1 - F(row["rho"]) / g) / 2)
                    yield {
                        "id": i,
                        "g": g,
                        "method": r["method"],
                        "words": r["words"],
                        "pair": r["pair"],
                        "threshold": r["threshold"],
                    }
                else:
                    yield {
                        "single": r[
                            "no_sharp_comparison_from_rank_two_with_at_most_three_steps"
                        ],
                        "id": i,
                        "g": g,
                        "excluded": r["no_three_word_decomposition"],
                    }


if __name__ == "__main__":
    for record in generate():
        print(json.dumps(record, separators=(",", ":")))
