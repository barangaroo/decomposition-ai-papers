"""Mutation tests: corrupted inputs must make the verifiers' assertions fail.

M1  replace the term v*b*c of the eight-variable cubic by v*b*b; the concision / center /
    Koszul-rank assertions of verify_eight must fail.
M2  ask the four-block family to specialize to F + a^3 instead of F; the specialization
    assertion of verify_eight.check_A5 must fail.
M3  corrupt the (1,2,1,1) moment data (last point -12/25 -> -1/2); the one-dimensional-kernel
    assertion of verify_five.B3 must fail.
The script exits 0 only if every mutation is caught.
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # allow `python3 -I` and runs from any directory
from fractions import Fraction

import verify_eight as V8
import verify_five as V5
from exact import Ring, add, power


def expect_failure(label, fn):
    try:
        fn()
    except AssertionError as err:
        print(f"{label}: caught as expected ({err})")
        return
    raise SystemExit(f"{label}: NOT caught -- verifier is vacuous")


def m1():
    R = Ring(V8.NAMES)
    F = V8.eight_cubic(R, mutate=True)
    T, _ = V8.check_A1_A2(F)
    V8.check_A3(T)


def m2():
    R = Ring(V8.NAMES)
    F = V8.eight_cubic(R)
    V8.check_A5(add(F, power(R.var("a"), 3)))


def m3():
    F131, F1211 = V5.B2()
    V5.B3(F131, F1211, s=[Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(-1, 2)])


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O: assertions are required.")
    expect_failure("M1", m1)
    expect_failure("M2", m2)
    expect_failure("M3", m3)
    print("ALL MUTATIONS CAUGHT")
