#!/usr/bin/env python3
"""Stress driver: independent recomputations and mutation tests.

Runs stress_fields.py and stress_rings.py (independent code, no shared helpers with the check
scripts), then every mutation of check_fields.py and check_rings.py. Each mutation must be rejected
by an AssertionError; any other exception stops the run. It does not check the paper's proofs.
Run: python3 -B stress.py
Expected last line: stress: 10 mutations rejected; independent recomputations agree
"""
import contextlib
import io

import common
import check_fields
import check_rings
import stress_fields
import stress_rings

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

EXPECTED_MUTATIONS = 10


def main():
    stress_fields.main()
    stress_rings.main()
    mutations = [("check_fields", name, fn) for name, fn in check_fields.MUTANTS]
    mutations += [("check_rings", name, fn) for name, fn in check_rings.MUTANTS]
    assert len(mutations) == EXPECTED_MUTATIONS
    rejected = 0
    for module, name, fn in mutations:
        sink = io.StringIO()
        try:
            with contextlib.redirect_stdout(sink):
                fn()
        except AssertionError:
            rejected += 1
            print(f"stress: {module} mutation {name} rejected by an assertion")
        else:
            raise AssertionError(f"{module} mutation {name} was not rejected")
    assert rejected == EXPECTED_MUTATIONS
    print(f"stress: {rejected} mutations rejected; independent recomputations agree")


if __name__ == "__main__":
    main()
