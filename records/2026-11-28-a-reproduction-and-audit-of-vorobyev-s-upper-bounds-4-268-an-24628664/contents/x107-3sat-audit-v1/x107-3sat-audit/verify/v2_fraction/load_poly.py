"""Load the author's polynomial data (P and R) and verify the minorant identity exactly.

Data sources (data only, no author code executed):
  lean/SatFinal/PolynomialNumerics/Data.lean : `coefficients` (P, 193 entries), `squareCoefficients` (R, 96 entries)
  certificate/polynomial-seed.json           : R numerators / scale
Checks (exact Fraction arithmetic):
  1. seed R == Lean squareCoefficients
  2. P(0) = 0 and P' == 2R - (1-x)R^2 coefficientwise (P obtained from Lean array)
"""
import json, os, re, sys
from fractions import Fraction

REPO = os.environ.get("SAT_REPO", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "lit", "repo", "bound-4266785"))  # set SAT_REPO to <clone>/bound-4266785
PAT = re.compile(r"\((-?0x[0-9a-f]+) : ℚ\)/(0x[0-9a-f]+)")


def lean_array(name):
    lines = open(REPO + "/lean/SatFinal/PolynomialNumerics/Data.lean", encoding="utf-8").read().split("\n")
    start = None
    for i, l in enumerate(lines):
        if l.startswith("def %s : Array ℚ := ⟨[" % name):
            start = i
            break
    out = []
    for l in lines[start + 1:]:
        if l.startswith("]⟩"):
            break
        m = PAT.search(l)
        assert m, l[:80]
        out.append(Fraction(int(m.group(1), 16), int(m.group(2), 16)))
    return out


def load():
    P = lean_array("coefficients")
    R = lean_array("squareCoefficients")
    seed = json.load(open(REPO + "/certificate/polynomial-seed.json"))
    sc = int(seed["scale"])
    Rs = [Fraction(int(c), sc) for c in seed["coefficients"]]
    return P, R, Rs


def polymul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def check():
    P, R, Rs = load()
    report = {}
    report["len_P"] = len(P)
    report["len_R"] = len(R)
    report["seed_R_equals_lean_R"] = (R == Rs)
    report["P0_is_zero"] = (P[0] == 0)
    R2 = polymul(R, R)
    # rhs = 2R - (1-x) R^2 = 2R - R2 + x R2
    n = max(len(R), len(R2) + 1)
    rhs = [Fraction(0)] * n
    for i, c in enumerate(R):
        rhs[i] += 2 * c
    for i, c in enumerate(R2):
        rhs[i] -= c
        rhs[i + 1] += c
    dP = [P[i] * i for i in range(1, len(P))]
    m = max(len(dP), len(rhs))
    dP += [Fraction(0)] * (m - len(dP))
    rhs += [Fraction(0)] * (m - len(rhs))
    report["deriv_identity_exact"] = (dP == rhs)
    report["deg_P"] = max(i for i, c in enumerate(P) if c != 0)
    report["max_abs_coeff_P_log2"] = max(abs(c) for c in P).numerator.bit_length() - max(abs(c) for c in P).denominator.bit_length()
    report["num_negative_coeffs_P"] = sum(1 for c in P if c < 0)
    return P, R, report


if __name__ == "__main__":
    P, R, rep = check()
    for k, v in rep.items():
        print(k, v)
