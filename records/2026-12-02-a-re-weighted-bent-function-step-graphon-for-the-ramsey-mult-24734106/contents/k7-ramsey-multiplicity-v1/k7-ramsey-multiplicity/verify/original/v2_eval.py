"""Exact evaluation for verifier V2 (stdlib only, no floats in the decision).

usage: python3 v2_eval.py cert.json [threads]
Reads the certificate (n, D, A), runs ./v2_vertex, rebuilds the exact rational
  t = (S_red + S_blue) / (N^6 D^21),   S = sum_terms count * prod v_c^e_c * D^(21 - sum e)
and prints it, the ratio to 2^-20, and checks the claimed bound if present.
"""
import json, os, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def load_cert(path):
    def no_dup(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError("duplicate key " + k)
            d[k] = v
        return d
    c = json.load(open(path), object_pairs_hook=no_dup, parse_float=lambda s: (_ for _ in ()).throw(ValueError("float in cert")))
    n = int(c["n"]); D = int(c["D"]); A = [int(a) for a in c["A"]]
    assert len(A) == 1 << n and D >= 1 and all(0 <= a <= D for a in A)
    return c, n, D, A


def parse_output(txt, D):
    lines = txt.strip().split("\n")
    S = {}
    i = 1
    while i < len(lines):
        hdr = lines[i].split()
        assert hdr[0] == "colour"
        col = hdr[1]
        vals = [int(v) for v in lines[i + 1].split()[1:]]
        i += 2
        tot = 0
        while lines[i] != "end":
            parts = lines[i].split()
            e = [int(x) for x in parts[:-1]]; cnt = int(parts[-1])
            assert len(e) == len(vals)
            term = cnt * D ** (21 - sum(e))
            for v, ee in zip(vals, e):
                term *= v ** ee
            tot += term
            i += 1
        S[col] = tot
        i += 1
    return S


def exact_value(n, D, A, threads=2, binary=os.path.join(HERE, "v2_vertex")):
    txt_in = "%d %d\n%s\n" % (n, D, " ".join(map(str, A)))
    tmp = os.path.join(HERE, ".v2_in_%d.txt" % os.getpid())
    open(tmp, "w").write(txt_in)
    try:
        out = subprocess.run([binary, tmp, str(threads)], capture_output=True, text=True, check=True).stdout
    finally:
        os.remove(tmp)
    S = parse_output(out, D)
    N = 1 << n
    return Fraction(S["red"] + S["blue"], N ** 6 * D ** 21), S


def main():
    c, n, D, A = load_cert(sys.argv[1])
    th = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    t, S = exact_value(n, D, A, th)
    ratio = t * 2 ** 20
    print("V2 exact t =", t.numerator, "/", t.denominator)
    print("V2 ratio t*2^20 =", ratio.numerator, "/", ratio.denominator)
    # 30 decimals, exact truncation
    q = ratio.numerator * 10 ** 30 // ratio.denominator
    print("V2 ratio (trunc 30 dp) = %d.%030d" % (q // 10 ** 30, q % 10 ** 30))
    if "claimed_ratio_upper" in c:
        bound = Fraction(c["claimed_ratio_upper"])
        print("V2 check ratio < claimed", c["claimed_ratio_upper"], ":", "PASS" if ratio < bound else "FAIL")
    if "compare_ratio" in c:
        for name, val in c["compare_ratio"].items():
            print("V2 strictly below", name, val, ":", "PASS" if ratio < Fraction(val) else "FAIL")


if __name__ == "__main__":
    main()
