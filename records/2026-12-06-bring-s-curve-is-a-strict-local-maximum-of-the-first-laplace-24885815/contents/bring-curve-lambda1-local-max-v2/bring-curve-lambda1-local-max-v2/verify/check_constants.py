#!/usr/bin/env python3
"""Regression pins (version 2). Reads the printed output of the author verifier and of the second C++ check and
asserts that the printed constants equal the values of version 2. The constants depend on the cell quadrature rule:
removing the mixed term in the C certifier or in the C++ program reverts them to the version 1 values
(slope 0.081317474, tau_4- -0.064546748, tau_5- -0.048155761, C++ tau_4- -0.053593333) and this script then fails.
Removal in the Python cross-check does not change these printed constants; it is guarded by an assertion in
verify_bring_local_max.py (err_uv at least hs*hv/4). The widening is guarded by the assertion of step 2b.
This is a regression check on printed numbers, not an independent proof of the rule (see the paper, Section 4)."""
import sys
author = open(sys.argv[1]).read()
second = open(sys.argv[2]).read()
PINS = [
    (author, "slope <= -0.081258143"),
    (author, "tau_4- <= -0.064187666"),
    (author, "tau_5- <= -0.047850362"),
    (author, "lambda_1 in [1.91569978, 1.91809397]"),
    (second, "tau_4- <= -0.053332763"),
    (second, "tau_5- <= -0.038928528"),
]
for text, pin in PINS:
    assert pin in text, f"regression pin missing: {pin}"
    print(f"  [PIN OK] {pin}")
print("REGRESSION PINS PASSED: printed constants equal the version 2 values")
