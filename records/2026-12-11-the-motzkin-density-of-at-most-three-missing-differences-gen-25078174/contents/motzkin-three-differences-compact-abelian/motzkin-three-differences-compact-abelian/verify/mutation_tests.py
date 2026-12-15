#!/usr/bin/env python3
"""Mutation tests for the two Python sanity checkers: corrupted inputs must be rejected.

Usage (from the archive root):  python3 verify/mutation_tests.py

Each test calls a checking function of verify_certificates.py or verify_independent_milp.py with a
corrupted input and requires an AssertionError. A baseline call with the uncorrupted input must
succeed first. The script exits with a non-zero status if a corruption is not detected.
These tests concern the Python scripts only; the Lean mutation test is described in the README.
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_certificates as vc          # noqa: E402
import verify_independent_milp as vm      # noqa: E402


def greedy_avoiding_set(d, r, mods, length):
    """Deterministic greedy D-avoiding subset of [0, length) x H for D = {(d_i, r_i)}."""
    occ = set()
    for t in range(length):
        for y in vc.all_H(mods):
            if all((t + d[i], vc.add_H(y, r[i], mods)) not in occ
                   and (t - d[i], vc.sub_H(y, r[i], mods)) not in occ for i in range(3)):
                occ.add((t, y))
    return occ


def must_fail(label, fn):
    try:
        fn()
    except AssertionError as exc:
        msg = str(exc)[:60]
        print(f"  rejected, as required: {label} [AssertionError{': ' + msg if msg else ''}]")
        return
    print(f"MUTATION NOT DETECTED: {label}")
    sys.exit(1)


def main():
    # Worked example of the paper: D = {(1,0), (2,1), (5,2)} in Z x Z/5Z (Subcase 3a).
    d, r, mods = [1, 2, 5], [(0,), (1,), (2,)], (5,)
    good = greedy_avoiding_set(d, r, mods, sum(d))
    vc.verify_subcase_3a(d, r, mods, good)
    print(f"  baseline accepted: Subcase 3a construction on a greedy avoiding set of size {len(good)}")

    # 1. A set that is not D-avoiding: add a point at difference (d_0, r_0) from an occupied point.
    t0, y0 = min(p for p in good if p[0] + d[0] < sum(d))
    bad = set(good) | {(t0 + d[0], vc.add_H(y0, r[0], mods))}
    must_fail("Subcase 3a, set with two points at difference (1, 0)",
              lambda: vc.verify_subcase_3a(d, r, mods, bad))

    # 2. A corrupted sign function: flip the sign of one defect edge after Lemma 4.1 is applied.
    original = vc.balanced_signs

    def flipped(incidences, defects):
        signs = original(incidences, defects)
        edge = min(e for e in defects)
        signs[edge] = -signs[edge]
        return signs

    vc.balanced_signs = flipped
    try:
        must_fail("Subcase 3a, one edge sign flipped",
                  lambda: vc.verify_subcase_3a(d, r, mods, good))
    finally:
        vc.balanced_signs = original

    # 3. Proposition 3 with a set that is not {a, b}-avoiding (H = Z/12Z, a = 1, b = 5).
    a, b, mods3 = (1,), (5,), (12,)
    assert vc.verify_prop3(a, b, mods3, {(0,), (2,), (4,)}) is True
    print("  baseline accepted: Proposition 3 construction for {0, 2, 4} in Z/12Z, D = {1, 5}")
    must_fail("Proposition 3, set {0, 2, 5} containing the difference 5",
              lambda: vc.verify_prop3(a, b, mods3, {(0,), (2,), (5,)}))

    # 4. Periodic witness with density inflated from 7/15 to 8/15.
    D, modsw = [(1, (0,)), (2, (1,)), (5, (2,))], (5,)
    kap, char = vm.exact_kappa_Z_H(D, modsw)
    assert kap == Fraction(7, 15)
    vm.verify_periodic_witness(D, modsw, kap, char)
    print("  baseline accepted: periodic witness of density 7/15")
    must_fail("periodic witness with density 8/15",
              lambda: vm.verify_periodic_witness(D, modsw, kap + Fraction(1, 15), char))

    print("MUTATION TESTS OK: 4 corrupted inputs rejected, 3 baselines accepted.")


if __name__ == "__main__":
    main()
