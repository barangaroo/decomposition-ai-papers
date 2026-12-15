"""verify/stress.py -- adversarial stress file for the Fermat-Catalan computations
(WRITING_STANDARD.md section 13).  Every check asserts; nothing prints a verdict
without an assertion behind it.

Usage:
    python3 verify/stress.py            # quick suite (~10 s)
    python3 verify/stress.py --full     # adds the exhaustive 2^50 run (~40 s)
    python3 verify/stress.py --hits FILE --bound N   # compare an external hit list

What it checks (and what it does not):
  * enumerates primitive sums  S + P = Q / P + Q = S  with S a square and P, Q
    perfect powers of (largest) exponents e(P), e(Q) >= 3, 1/e(P)+1/e(Q) < 1/2,
    max term < N, by two independent algorithms (fc_enum.pairs, fc_enum.brute);
  * calibrates against the 10 known primitive solutions;
  * mutation tests: injected fake hit, dropped hit, disabled coprimality filter,
    disabled hyperbolicity filter, shrunken bound -- each must be detected;
  * the spectral-height library is calibrated separately in verify/calib_paper.py;
  * it does NOT check any proof on paper, nor j-full (non-power) sums.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import os
import sys
import subprocess
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_enum import (pairs, brute, known_triples, powers_upto,
                     powers_table_direct, hyperbolic, max_exp, INF)
from math import gcd, isqrt

N_CHECKS = 0
N_MUTATIONS_CAUGHT = 0


def check(cond, msg):
    global N_CHECKS
    assert cond, msg
    N_CHECKS += 1
    print("ok  ", msg)


def mutation(detected, msg):
    """a mutation test: `detected` must be True (the corruption was caught)."""
    global N_MUTATIONS_CAUGHT
    assert detected, "MUTATION NOT DETECTED: " + msg
    N_MUTATIONS_CAUGHT += 1
    print("ok   mutation caught:", msg)


def validate_hit(t, N):
    """independent per-hit validator; returns True iff t is a genuine hit < N."""
    a, b, c = t
    if not (0 < a <= b < c and a + b == c and c < N):
        return False
    if gcd(a, b) != 1:
        return False
    vals = (a, b, c)
    def e(v):
        return INF if v == 1 else max_exp(v)
    for i in range(3):
        S = vals[i]
        others = [vals[j] for j in range(3) if j != i]
        if S == 1 or isqrt(S) ** 2 == S:
            e1, e2 = e(others[0]), e(others[1])
            if e1 >= 3 and e2 >= 3 and hyperbolic(e1, e2):
                return True
    return False


def compare(theirs, mine, N, label):
    """exact set comparison plus per-hit validation."""
    theirs, mine = set(map(tuple, theirs)), set(map(tuple, mine))
    for t in theirs:
        if not validate_hit(t, N):
            return False, f"{label}: invalid hit {t}"
    if theirs != mine:
        return False, f"{label}: missing {sorted(mine - theirs)} extra {sorted(theirs - mine)}"
    return True, "equal"


def main():
    full = "--full" in sys.argv
    t0 = time.time()

    # 1. two power tables built by different code agree
    for N in (10 ** 4, 10 ** 6, 10 ** 8):
        check(powers_upto(N) == powers_table_direct(N), f"power tables agree for N={N}")

    # 2. max_exp spot checks (boundary of perfect-power detection)
    for v, e in [(64, 6), (2 ** 9, 9), (3 ** 4, 4), (12 ** 2, 2), (2 ** 60, 60),
                 (6 ** 35, 35), (10 ** 18, 18), (2 ** 61 - 1, 1)]:
        check(max_exp(v) == e, f"max_exp({v}) = {e}")

    # 3. known solutions are genuine and each validates
    K = known_triples()
    check(len(K) == 10 and len(set(K)) == 10, "10 distinct known solutions")
    for t in K:
        check(validate_hit(t, 2 ** 51), f"known hit validates: {t}")

    # 4. two independent algorithms agree on small boxes, and find exactly the
    #    known solutions below N
    for N in (10, 9, 82, 81, 5042, 10 ** 6, 10 ** 8):
        P, B = pairs(N), brute(N)
        check(P == B, f"pairs == brute for N={N} ({len(P)} hits)")
        exp = {t for t in K if t[2] < N}
        check(P == exp, f"hits below N={N} are exactly the known ones ({sorted(P)})")

    # 5. boundary: strict bound max term < N
    check((1, 8, 9) not in pairs(9) and (1, 8, 9) in pairs(10), "strict bound at 9")
    check((32, 49, 81) not in pairs(81) and (32, 49, 81) in pairs(82), "strict bound at 81")

    # 6. mutation tests
    N = 10 ** 8
    mine = pairs(N)
    fake = set(mine) | {(2, 7, 9)}          # 2+7=9 but 2,7 not powers
    ok, msg = compare(fake, mine, N, "inject non-power")
    mutation(not ok, "injected fake hit (2,7,9) -> " + msg)
    fake2 = set(mine) | {(1, 3, 4)}         # 1+3=4, 3 not a power
    ok, msg = compare(fake2, mine, N, "inject")
    mutation(not ok, "injected fake hit (1,3,4) -> " + msg)
    dropped = set(mine) - {(169, 343, 512)}
    ok, msg = compare(dropped, mine, N, "drop")
    mutation(not ok, "dropped known hit 7^3+13^2=2^9 -> " + msg)
    nogcd = pairs(N, check_gcd=False)
    scaled = (2 ** 25, 49 * 2 ** 20, 81 * 2 ** 20)   # 2^20*(2^5+7^2=3^4)
    check(scaled[0] + scaled[1] == scaled[2], "scaled non-primitive identity holds")
    mutation(scaled in nogcd and scaled not in mine,
             "coprimality filter removed: non-primitive 2^25+(7*2^10)^2=(3*2^5)^4 appears")
    mutation(not validate_hit(scaled, N), "validator rejects non-primitive scaled triple")
    nohyp = pairs(10 ** 6, check_hyp=False)
    extra = nohyp - pairs(10 ** 6)
    mutation(len(extra) > 0, f"hyperbolicity filter removed: {len(extra)} extra non-hyperbolic hits, e.g. {sorted(extra)[:3]}")
    for t in sorted(extra)[:20]:
        check(not validate_hit(t, 10 ** 6), f"validator rejects non-hyperbolic {t}")
    # shrunken bound: a search to 2^49 misses 43^8+96222^3=30042907^2 (~9.03e14 > 2^49)
    if full:
        small = pairs(2 ** 49)
        big_known = {t for t in K if t[2] < 2 ** 50}
        ok, msg = compare(small, big_known, 2 ** 50, "shrunk bound")
        mutation(not ok, "search run with N=2^49 instead of 2^50 -> " + msg)

    # 7. exhaustive run to 2^50: exactly the 10 known solutions
    if full:
        t1 = time.time()
        H = pairs(2 ** 50)
        check(H == set(K), f"pairs(2^50) = exactly the 10 known solutions ({time.time()-t1:.1f}s)")

    # 8. optional external hit list (e.g. finite/ output): one triple per line "a b c"
    if "--hits" in sys.argv:
        f = sys.argv[sys.argv.index("--hits") + 1]
        Nb = int(eval(sys.argv[sys.argv.index("--bound") + 1], {"__builtins__": {}}))
        theirs = [tuple(sorted(map(int, l.split()))) for l in open(f) if l.strip() and not l.startswith("#")]
        mine = pairs(Nb)
        ok, msg = compare(theirs, mine, Nb, "external")
        check(ok, f"external hit list {f} equals independent enumeration below {Nb}: {msg}")
        ok2, _ = compare(list(theirs) + [(2, 7, 9)], mine, Nb, "external+fake")
        mutation(not ok2, "external list with injected fake hit is rejected")

    # 9. python -O refusal (section 10/13)
    ROOT = os.path.dirname(HERE)
    for rel, label in [
        (os.path.abspath(__file__), "verify/stress.py"),
        (os.path.join(HERE, "calib_paper.py"), "verify/calib_paper.py"),
        (os.path.join(HERE, "verify_covers.py"), "verify/verify_covers.py"),
        (os.path.join(ROOT, "covers", "certify_all_cutoffs.py"), "covers/certify_all_cutoffs.py"),
        (os.path.join(ROOT, "finite", "crosscheck_small.py"), "finite/crosscheck_small.py"),
    ]:
        if os.path.exists(rel):
            r = subprocess.run([sys.executable, "-O", rel], capture_output=True, text=True)
            check(r.returncode != 0 and "RuntimeError" in r.stderr,
                  f"python -O refuses {label}")

    # 10. Cutoff-vs-enumeration closure check + mutation tests (Theorems A, B, C)
    import json
    cj_path = os.path.join(ROOT, "covers", "certified_cutoffs.json")
    if os.path.exists(cj_path):
        cj = json.load(open(cj_path))
        def check_closure(cdict):
            # Required finite search bit bounds (actual logs in finite/logs/)
            # A1: two_yr H'=90; A2: gauss_2iyr H_alpha=80; B: p6_p6 H=100;
            # C: d23_2r H=108 (even k>=14), p3_pk_deep H=115 (k=13), 103 (k=15), 96 (k=17), 92 (k>=19)
            # Signed C requires M = x^2 < 2^(H_sgn + 1) <= 2^H_run!
            if cdict["Theorem_A"]["A1_H_X_bound"] >= 90: return False, "A1 X gap"
            if cdict["Theorem_A"]["A1_H_D_bound"] >= 90: return False, "A1 D gap"
            if cdict["Theorem_A"]["A2_H_alpha_bound"] >= 80: return False, "A2 gap"
            if cdict["Theorem_B"]["jk_ge_6"]["H_bound"] >= 100: return False, "B gap"
            byk = cdict["Theorem_C"]["by_k"]
            reqs = [("13", 115), ("14", 108), ("15", 103), ("16", 108), ("17", 96), ("18", 108), ("19", 92)]
            for ks, Hrun in reqs:
                if byk[ks]["H_pos_bound"] >= Hrun: return False, f"C pos gap k={ks}"
                if byk[ks]["H_sgn_bound"] + 1.0 >= Hrun: return False, f"C sgn+1 gap k={ks}"
            return True, "closed"

        ok, msg = check_closure(cj)
        check(ok, f"all Theorems A/B/C cutoffs strictly closed by finite/logs (incl. +1-bit signed C): {msg}")
        # Mutation: weaken k=13 H_sgn by +1.5 bits (so H_sgn + 1 > 115) -> must be caught!
        import copy
        cj_mut = copy.deepcopy(cj)
        cj_mut["Theorem_C"]["by_k"]["13"]["H_sgn_bound"] += 1.5
        ok_m, msg_m = check_closure(cj_mut)
        mutation(not ok_m, f"weakened k=13 H_sgn cutoff (+1.5 bits) exceeds H=115 -> {msg_m}")
        # Mutation: weaken Theorem B cutoff by +3 bits (so H > 100) -> must be caught!
        cj_mut2 = copy.deepcopy(cj)
        cj_mut2["Theorem_B"]["jk_ge_6"]["H_bound"] += 3.0
        ok_m2, msg_m2 = check_closure(cj_mut2)
        mutation(not ok_m2, f"weakened Theorem B cutoff (+3 bits) exceeds H=100 -> {msg_m2}")

    print(f"stress: {N_CHECKS} checks passed, {N_MUTATIONS_CAUGHT} mutations caught, "
          f"{time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
