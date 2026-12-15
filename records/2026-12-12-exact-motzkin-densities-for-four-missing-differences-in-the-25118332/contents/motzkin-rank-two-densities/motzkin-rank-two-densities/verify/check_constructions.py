"""Check actual bases, finite independent sets and compressed words."""

import csv
import sys
from ast import literal_eval
from fractions import Fraction as F
from itertools import product
from pathlib import Path

import rank_two as R
from certify import solve

ROOT = Path(__file__).resolve().parent

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** j * x * determinant([r[:j] + r[j + 1 :] for r in rows[1:]])
        for j, x in enumerate(rows[0])
        if x
    )


def finite():
    count = 0
    for a in range(2, 17):
        for b in range(1, 16 // a + 1):
            for t in range(a):
                M = [(a, t), (0, b)]
                if not any(R.parity(M)) or (b == 1 and not t):
                    continue
                rho, w, c = R.optimum(M)
                L, S = R.adapted_basis(M, w, c)
                assert not S and abs(determinant(L)) == a * b

                def vertex(x, y, a=a, b=b, t=t):
                    return (x - (y // b) * t) % a + a * (y % b)

                graph = []
                stripe = 0
                for y, x in product(range(b), range(a)):
                    graph.append((1 << vertex(x + 1, y)) | (1 << vertex(x, y + 1)))
                    point = x, y
                    if (R.dot(point, c) - sum(point)) % 2 < 1 - rho:
                        stripe |= 1 << vertex(x, y)
                        # Reduce directly in the returned basis using Cramer's rule.
                        i = R.det(point, L[1]) // R.det(*L)
                        j = R.det(L[0], point) // R.det(*L)
                        assert (sum(point) - i * sum(L[0]) - j * sum(L[1])) % 2 == 0
                assert not any(
                    stripe >> i & 1 and e & stripe for i, e in enumerate(graph)
                )
                best = 0
                for mask in range(1, 1 << (a * b), 2):
                    if not any(mask >> i & 1 and e & mask for i, e in enumerate(graph)):
                        best = max(best, bin(mask).count("1"))
                assert best == bin(stripe).count("1") == a * b * (1 - rho) / 2
                count += 1
    return count


def check_words():
    bases = words = 0
    with (ROOT / "panel.csv").open() as stream:
        for row in csv.DictReader(stream):
            if row["cutoff"]:
                g = int(row["cutoff"])
                example = solve(literal_eval(row["columns"]), g)
                assert example["density"] == str((1 - F(row["rho"]) / g) / 2)
            if row["method"] == "even":
                continue
            M = literal_eval(row["columns"])
            rho, w, c = R.optimum(M)
            M3 = [R.mul(3, m) for m in M]
            S, B = R.mixed_basis(M3)
            assert all(sum(s) % 2 == 0 for s in S)
            assert list(map(sum, B)) == [1, 0, 0, 0]
            assert abs(determinant(B)) == abs(determinant(list(zip(*M3)) + S)) > 0
            phi = [x / 3 for x in c]
            L, S = R.adapted_basis(M3, w, phi)
            assert all(R.dot(x, phi) == 0 for x in L[1:] + S)
            assert R.dot(L[0], phi) == 1 and determinant(L + S)
            bases += 1
            if row["method"] != "split":
                continue
            u, v = map(literal_eval, (row["u"], row["v"]))
            G = int(row["cutoff"])
            for g in range(G, G + 2 * abs(R.det(u, v)), 2):
                plan = R.split(M, u, v, g, int(row["ell"]), int(row["Q"]))
                assert plan and 2 <= len(plan) <= 3
                for i, m in enumerate(M):
                    assert tuple(
                        sum(ray[j] * word[i] for ray, word in plan) for j in (0, 1)
                    ) == R.mul(g, m)
                B = [R.mul(sum(map(abs, word)), ray) for ray, word in plan]
                assert R.parity(M) == R.parity(B)
                assert sum(abs(R.dot(x, u)) for x in B) == g * sum(
                    abs(R.dot(x, u)) for x in M
                )
                assert rho * sum(abs(R.dot(x, v)) for x in B) <= g * int(
                    row["threshold"]
                )
                words += 1
    assert (bases, words) == (1075, 2036)
    return bases, words


if __name__ == "__main__":
    print("finite MIS matches", finite(), flush=True)
    print("basis pairs and signed word plans", check_words(), flush=True)

