#!/usr/bin/env python3
"""Verifier 1 for Theorem 5: replay both line-coupling certificates in exact arithmetic."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement as multisets
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

MASKS = [m for m in range(512) if not (m & (((m << 1) & 511) | (m >> 8)))]


def canonical(m):
    """The reflection fixes the unordered pair {0,1} setwise."""
    return min(m, sum(((m >> i) & 1) << ((1 - i) % 9) for i in range(9)))


def labels(occupied):
    return sorted({canonical(m) for m in MASKS if bool(m & 3) == occupied})


def number(x):
    assert type(x) is int and abs(x) <= 10**15
    return x


def matrix(entries, size):
    assert isinstance(entries, list) and len(entries) == size * (size + 1) // 2
    a = [[0] * size for _ in range(size)]
    for (i, j), x in zip(multisets(range(size), 2), entries):
        a[i][j] = a[j][i] = number(x)
    return a


def expand(d):
    """Expand the two triangle arrays into the Cartesian mask indexing of planes.cpp."""
    masks = [labels(False), labels(True)]
    assert len(MASKS) == 76 and list(map(len, masks)) == [21, 21]
    arrays = [matrix(d[k], len(ids)) for k, ids in zip(("empty", "occupied"), masks)]
    idx = [(bool(m & 3), masks[bool(m & 3)].index(canonical(m))) for m in MASKS]
    u = d.get("square_credit", 0)
    return [arrays[a][i][j] + u if a == b else 0 for a, i in idx for b, j in idx]


def stars(d):
    n = d["power"]
    pairs = tuple(combinations(range(n), 2))
    report = {}
    for key in ("empty", "occupied"):
        z = matrix(d[key], 21)
        # Repetitions matter. Two coordinates can give exactly the same line.
        count, maximum = 0, None
        for x in multisets(range(len(z)), n):
            c = sum(z[x[i]][x[j]] for i, j in pairs)
            assert c <= 0, (key, x, c)
            count += 1
            maximum = c if maximum is None else max(maximum, c)
        assert count == {5: 53130, 6: 230230}[n]
        report[key] = {"checked": count, "maximum": maximum}
    return report


def read(path, n):
    data = path.read_bytes()
    d = json.loads(data)
    extra = {"threshold", "square_credit", "point_debit"} if n == 6 else set()
    assert set(d) == {"format", "power", "denominator", "fourier", "plane", "empty", "occupied"} | extra
    assert d["format"] == "C9-rooted-plane-1"
    assert type(d["power"]) is int and d["power"] == n
    assert len(d["plane"]) == 13
    for x in d["plane"]:
        number(x)
    assert type(d["denominator"]) is int and d["denominator"] > 0
    assert len(d["fourier"]) >= 1
    return d, sha256(data).hexdigest()


def global_data(d):
    # The global arithmetic in fourier/fourier.py accepts a plane functional as an input.
    # Its validity AFTER summation is supplied by stars() and check_planes().
    return {k: d[k] for k in ("power", "denominator", "fourier", "plane")} | {"line": [0] * 4}


def cancellation(d):
    """At m >= threshold the sum of credits minus debits is nonpositive."""
    n = d["power"]
    if n == 5:
        assert not {"square_credit", "point_debit", "threshold"} & d.keys()
        return 0
    assert n == 6
    threshold = number(d["threshold"])
    u = number(d["square_credit"])
    debit = number(d["point_debit"])
    assert threshold > 0 and 0 <= 81*u <= 10**15 and debit >= 0
    margin = 2**(n-2) * threshold * debit - 9**(n-2) * 81 * u
    assert margin >= 0
    return margin


def global_check(d):
    from fourier.fourier import verify_planar_fourier_cert
    verdict = verify_planar_fourier_cert(global_data(d), cross_check=True)
    assert verdict["ok"] and verdict["min_profile_slack"] >= 0
    upper = Fraction(verdict["bound_num"], verdict["bound_den"])
    margin = cancellation(d)
    assert upper < {5: 1546, 6: 6774}[d["power"]]
    if d["power"] == 6:
        assert int(upper) + 1 == d["threshold"]
    return {"upper": str(upper), "floor": int(upper), "profile_count": verdict["num_profiles"],
            "cancellation_margin_per_pair": margin,
            "min_profile_slack": verdict["min_profile_slack"], "symmetry": verdict["symmetry"]}


def check_planes(certs, source=HERE / "planes.cpp"):
    cols = [[d["plane"][0] - d.get("point_debit", 0)] + d["plane"][1:] + expand(d) for d in certs]
    payload = "".join(f"{a} {b}\n" for a, b in zip(*cols))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "planes"
        subprocess.run(["c++", "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
        out = subprocess.run([str(exe)], input=payload, text=True, stdout=subprocess.PIPE,
                             check=True).stdout
    count, e5, e6, m5, m6 = map(int, out.split())
    assert count == 73913875 and min(e5, e6, m5, m6) >= 0
    assert [e5, e6] == [81*(d["empty"][0] + d.get("square_credit", 0)) for d in certs]
    return {"planes": count, "minimum_nonempty": [m5, m6], "empty": [e5, e6]}


def inputs(folder):
    return [read(folder / f"dual-{n}.json", n) for n in (5, 6)]


def replay(folder):
    cases = inputs(folder)
    results = [{"power": d["power"], "sha256": digest, **global_check(d), "stars": stars(d)}
               for d, digest in cases]
    return {"exact": results, "local": check_planes([d for d, _ in cases])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=HERE)
    print(json.dumps(replay(parser.parse_args().dir), indent=2))
