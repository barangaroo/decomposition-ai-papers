"""Extend the radius-three census to odd dilations using rank-two certificates."""

import ast
import csv
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import rank_two as R

lab = Path(__file__).resolve().parent
sys.path.insert(0, str(lab))
import gale


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    groups = Counter()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        ("id", "columns", "rho", "method", "cutoff", "u", "v", "threshold", "ell", "Q")
    )
    with (lab / "census2_B3_N44.tsv").open() as stream:
        for i, row in enumerate(csv.DictReader(stream, delimiter="\t"), 1):
            M = gale.gale(ast.literal_eval(row["D"]))
            rho, certs = R.analyze(M)
            assert (1 - rho) / 2 == F(row["kappa"])
            n = R.normals(M)
            u = v = T = ell = Q = ""
            bound = 1
            if not rho:
                method = "even"
            elif R.tight_walk(M, rho):
                method = "odd walk"
            elif len(n) <= 3:
                method = "lines"
            elif any(R.diamond(M, rho, u, v) for u, v, T in certs):
                method = "diamond"
                u, v, T = next(
                    (u, v, T) for u, v, T in certs if R.diamond(M, rho, u, v)
                )
            elif R.rectangle(M):
                method = "rectangle"
                u, v = R.rectangle(M)
            else:
                best = R.best_split(M, rho, certs)
                if best:
                    method = "split"
                    bound, u, v, T, ell, Q = best
                else:
                    method = "unresolved"
                    bound = None
            groups[method, bound] += 1
            out.writerow((i, M, rho, method, bound, u, v, T, ell, Q))
    print(i, sorted(groups.items()), file=sys.stderr)


if __name__ == "__main__":
    run()
