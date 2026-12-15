"""Exact evaluation for verifier V1 (stdlib only).

usage: python3 v1_eval.py cert.json [threads]
Runs ./v1_pair (pair decomposition, verifies the declared linear symmetries) and rebuilds
  t = (S_red + S_blue) / (N^6 D^21),  S = sum_terms count * prod v_c^e_c * D^(21 - sum e).
"""
import json, os, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def load(path):
    def hook(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError("duplicate key")
            d[k] = v
        return d
    def nofloat(s):
        raise ValueError("float literal in certificate")
    c = json.load(open(path), object_pairs_hook=hook, parse_float=nofloat)
    n = int(c["n"]); D = int(c["D"]); A = [int(x) for x in c["A"]]
    if len(A) != (1 << n) or D < 1 or any(x < 0 or x > D for x in A):
        raise ValueError("bad certificate shape")
    gens = c.get("symmetry_generators", [])
    for g in gens:
        if len(g) != n:
            raise ValueError("bad generator")
    return c, n, D, A, gens


def tally_to_sum(txt, D):
    L = txt.strip().split("\n")
    out = {}
    i = 1
    while i < len(L):
        h = L[i].split(); col = h[1]
        vals = [int(v) for v in L[i + 1].split()[1:]]
        i += 2; s = 0
        while L[i] != "end":
            p = L[i].split(); e = list(map(int, p[:-1])); cnt = int(p[-1])
            term = cnt * D ** (21 - sum(e))
            for v, k in zip(vals, e):
                term *= v ** k
            s += term; i += 1
        out[col] = s; i += 1
    return out


def exact_value(n, D, A, gens, threads=2):
    tmp = os.path.join(HERE, ".v1_in_%d.txt" % os.getpid())
    with open(tmp, "w") as f:
        f.write("%d %d\n%s\n%d\n" % (n, D, " ".join(map(str, A)), len(gens)))
        for g in gens:
            f.write(" ".join(map(str, g)) + "\n")
    try:
        out = subprocess.run([os.path.join(HERE, "v1_pair"), tmp, str(threads)], capture_output=True, text=True, check=True).stdout
    finally:
        os.remove(tmp)
    S = tally_to_sum(out, D)
    return Fraction(S["red"] + S["blue"], (1 << (6 * n)) * D ** 21), out.split("\n")[0]


def main():
    c, n, D, A, gens = load(sys.argv[1])
    th = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    t, hdr = exact_value(n, D, A, gens, th)
    r = t * 2 ** 20
    print("V1", hdr)
    print("V1 exact t =", t.numerator, "/", t.denominator)
    print("V1 ratio t*2^20 =", r.numerator, "/", r.denominator)
    q = r.numerator * 10 ** 30 // r.denominator
    print("V1 ratio (trunc 30 dp) = %d.%030d" % (q // 10 ** 30, q % 10 ** 30))
    if "claimed_ratio_upper" in c:
        print("V1 check ratio < claimed", c["claimed_ratio_upper"], ":", "PASS" if r < Fraction(c["claimed_ratio_upper"]) else "FAIL")
    for name, val in c.get("compare_ratio", {}).items():
        print("V1 strictly below", name, val, ":", "PASS" if r < Fraction(val) else "FAIL")


if __name__ == "__main__":
    main()
