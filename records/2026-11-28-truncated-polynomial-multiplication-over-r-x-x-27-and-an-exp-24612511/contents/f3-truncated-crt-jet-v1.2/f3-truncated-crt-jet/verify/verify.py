#!/usr/bin/env python3
"""Independent checker for bilinear schemes of truncated multiplication T_n = F_3[x]/(x^n).

A scheme of rank R is a list of R triples (a, b, c) of vectors in F_3^n. It is correct iff
    sum_r a_r[i] * b_r[j] * c_r[k] = [i + j == k]  (mod 3)   for all 0 <= i, j, k < n,
i.e. sum_r (a_r . A)(b_r . B) c_r = A*B mod x^n for all A, B. Python standard library only.
Usage: python3 verify.py <data_dir>
"""
import json, os, random, sys


def check(obj):
    n = obj["dims"][0]
    T = obj["terms"]
    if obj["dims"] != [n, n, n] or len(T) != obj["rank"]:
        return False, "header"
    for t in T:
        for key in "abc":
            if len(t[key]) != n or any(v not in (0, 1, 2) for v in t[key]):
                return False, "entries"
    for i in range(n):
        for j in range(n):
            ab = [t["a"][i] * t["b"][j] for t in T]
            for k in range(n):
                s = sum(x * t["c"][k] for x, t in zip(ab, T)) % 3
                if s != (1 if i + j == k else 0):
                    return False, "tensor entry (%d,%d,%d)" % (i, j, k)
    return True, "ok"


def tampered(obj, rng):
    """Return a changed copy that must be rejected: one entry changed in a term whose a, b, c are all
    nonzero (adds a nonzero rank-one tensor), or one term dropped."""
    o = json.loads(json.dumps(obj))
    live = [t for t in o["terms"] if all(any(t[key]) for key in "abc")]
    if rng.randrange(2) == 0 and live:
        t = rng.choice(live); key = rng.choice("abc"); p = rng.randrange(len(t[key]))
        t[key][p] = (t[key][p] + rng.choice((1, 2))) % 3
    else:
        o["terms"].remove(rng.choice(live)); o["rank"] -= 1
    return o


def main():
    d = sys.argv[1]
    files = sorted(f for f in os.listdir(d) if f.endswith(".json"))
    rng = random.Random(20261127)
    bad = 0
    for f in files:
        obj = json.load(open(os.path.join(d, f)))
        ok, why = check(obj)
        rej = sum(1 for _ in range(5) if not check(tampered(obj, rng))[0])
        print("%-26s n=%2d rank=%2d  %s  tamper rejected %d/5" % (f, obj["dims"][0], obj["rank"], "PASS" if ok else "FAIL " + why, rej))
        bad += (not ok) + (rej != 5)
    print("ALL PASS" if bad == 0 else "FAILURES: %d" % bad)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
