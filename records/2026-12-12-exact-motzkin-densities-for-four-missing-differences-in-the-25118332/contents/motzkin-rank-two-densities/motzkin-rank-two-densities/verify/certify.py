"""Try a rank-two relation matrix, given as a JSON list of columns."""

import argparse
import importlib.util
import json
from ast import literal_eval
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path

import directions
import nonlinear
import rank_two as R


@lru_cache(None)
def planar_data():
    folder = Path(__file__).resolve().parent
    spec = importlib.util.spec_from_file_location(
        "replay_box", folder / "replay_box.py"
    )
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    windows = {}
    for path in ("certificates.jsonl", "balanced_windows.jsonl"):
        for line, text in enumerate((folder / path).read_text().splitlines(), 1):
            cert = json.loads(text)
            windows[replay.canonical(cert["D"])] = (path, line, cert)
    sets = [
        literal_eval(row.split("\t")[0])
        for row in (folder / "census2_B3_N44.tsv").read_text().splitlines()[1:]
    ]
    return replay, windows, sets


def planar_certificate(M, k):
    """Replay a matching weighted upper bound when the quotient is a known integer plane."""
    if len(M) != 4 or gcd(*(R.det(a, b) for a, b in combinations(M, 2))) != 1:
        return None
    replay, windows, sets = planar_data()
    for ds in sets:
        if any(R.dot(r, d) for r in zip(*M) for d in zip(*ds)):
            continue
        key = replay.canonical(ds)
        if key is None or key not in windows:
            continue
        path, line, cert = windows[key]
        if replay.window(cert) != (key, k):
            raise ValueError("planar certificate disagrees with character")
        return {"steps": ds, "file": path, "line": line}
    return None


def solve(M, g, *, extended=True):
    if (
        type(g) is not int
        or g <= 0
        or not isinstance(M, list)
        or not all(
            isinstance(m, (list, tuple))
            and len(m) == 2
            and all(type(x) is int for x in m)
            for m in M
        )
    ):
        raise ValueError(
            "expected integer columns of length two and a positive integer scale"
        )
    N = R.normals(M)
    if g % 2 == 0 or not any(R.parity(M)):
        return {"density": "1/2", "method": "ordinary parity"}
    rho, w, c = R.optimum(M)
    target = [R.mul(g, m) for m in M]
    phi = [x / g for x in c]
    L, S = R.adapted_basis(target, w, phi)
    k = (1 - rho / g) / 2
    result = {
        "scale": g,
        "character_value": str(k),
        "adapted_relation_basis": L,
        "adapted_complement": S,
        "character": [str((x - 1) / 2 % 1) for x in phi],
    }
    if len(M) > 2:
        comp, basis = R.mixed_basis(target)
        result.update(mixed_complement=comp, mixed_combined_basis=basis)
    method = None
    if len(N) <= 3:
        method = "at most three directions"
    elif walk := R.tight_walk(M, rho):
        method = "odd walk"
        result["walk_multiplier"] = walk
    elif R.rectangle(M):
        method = "rectangle"
        result["rectangle_basis"] = R.rectangle(M)
    else:
        _, certs = R.analyze(M)
        for u, v, T in certs:
            if T is None or abs(R.det(u, v)) == 2:
                method = "odd walk" if T is None else "determinant two"
                result["pair"] = u, v
                break
            for ell, Q in R.rays(u, v):
                words = R.split(M, u, v, g, ell, Q)
                if not words:
                    continue
                length = sum(
                    abs(R.dot(v, d)) * sum(map(abs, word)) for d, word in words
                )
                if rho * length <= g * T:
                    result.update(pair=(u, v), threshold=T, words=words)
                    method = "signed words"
                    break
            if method:
                break
    if extended and not method:
        faces = directions.contacts(M, rho)
        if obstruction := directions.rigidity(M, g, faces):
            result["no_sharp_comparison_from_rank_two_with_at_most_three_steps"] = (
                obstruction
            )
        elif faces:
            u = next(iter(faces))
            if plan := directions.search(M, u, rho, g):
                result.update(plan)
                method = "variable directions"
            else:
                result["no_three_word_decomposition"] = {"normal": u, "point": faces[u]}
                if witness := nonlinear.search(M, u, rho, g):
                    result["nonlinear"] = witness
                    method = "nested floors"
                elif last := directions.single_obstruction(M, g, rho, u, faces[u]):
                    result[
                        "no_sharp_comparison_from_rank_two_with_at_most_three_steps"
                    ] = last
    if extended and g == 1 and not method and (window := planar_certificate(M, k)):
        result["window"] = window
        method = "planar window"
    result.update(method=method, density=str(k) if method else None)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("columns", type=json.loads)
    parser.add_argument("--scale", type=int, default=1)
    args = parser.parse_args()
    print(json.dumps(solve(args.columns, args.scale), indent=2))
