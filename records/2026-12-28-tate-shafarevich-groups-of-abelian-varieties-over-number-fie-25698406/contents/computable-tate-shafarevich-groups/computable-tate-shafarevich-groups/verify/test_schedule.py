"""Pin the constants of bound.py to the formulas printed in Appendices D and E of the paper.

The formulas are restated here independently (Appendix D, "Order of choices" and D.5; Appendix E,
"Collecting inputs" and "Last operations"), not imported, and compared with bound.schedule and
bound.outer_exponent for several dimensions, base degrees and inputs.
"""

if not __debug__:
    raise SystemExit("Verification requires assertions. Refusing optimized Python.")

import bound


def paper_schedule(g, a_f):
    A = 1000 * (g + 1)          # A_* = 1000(g+1)
    C = 10**4 * A               # C = 10^4 A_*
    B = 10 * C                  # B = 10C
    k = 200 * B * g * g         # k_* = 200 B g^2
    C0 = 10**5 * k              # C_0 = 10^5 k_*
    r0 = 64 * C0                # r_0 = 64 C_0
    I = 4 * C0                  # |I| = 4 C_0
    U = 25 * a_f * I * k        # U = 25 a_F |I| k
    N = 64 * U * U + 1          # N = 64 U^2 + 1
    A1 = 32 * k * U + 1         # A' = 32 k U + 1
    R = 32 * k * A1 * U         # R = 32 k A' U
    return dict(k=k, c0=C0, r0=r0, u=U, copies=N, cutoff=A1, cost_scale=R)


def l2(n):
    """l_2(n) = 1 + floor(log2 n) for positive integers n, computed by repeated halving."""
    assert n >= 1
    t = 0
    while n:
        n //= 2
        t += 1
    return t


def paper_exponent(g, a_f, cost, shift, log_floor, p_floor, s_floor):
    w = paper_schedule(g, a_f)
    L0 = max(log_floor, 10**10, 4 * 2**14000000 * (w["r0"] + 2 * w["c0"] + 2), 1000 * g, w["r0"],
             (w["cost_scale"] * (shift + 1)) ** 8)
    m = max(2 * L0, l2(p_floor), l2(s_floor), 105 + 101 * l2(64 * a_f),
            6 * g * l2(32 * w["cost_scale"] * (cost + 1)), l2(400 * g * w["k"] * w["u"]), l2(w["cost_scale"]))
    return 102 * m


def main():
    n = 0
    for g in range(1, 7):
        for a_f in (1, 2, 3, 5, 48):
            got = bound.schedule(g, a_f)
            want = paper_schedule(g, a_f)
            for key, value in want.items():
                assert getattr(got, key) == value, (g, a_f, key)
            n += 1
    for args in ((1, 1, 1, 1, 1, 1, 1), (2, 3, 10**6, 7, 10**12, 2**70, 2**90), (4, 48, 1, 10**30, 1, 1, 10**5)):
        assert bound.outer_exponent(args[0], args[1], cost=args[2], shift=args[3], log_floor=args[4],
                                    p_floor=args[5], s_floor=args[6]) == paper_exponent(*args), args
    # A larger log floor must never lower the exponent.
    assert bound.outer_exponent(1, 1, cost=1, shift=1, log_floor=2**14000200, p_floor=1, s_floor=1) \
        > bound.outer_exponent(1, 1, cost=1, shift=1, log_floor=1, p_floor=1, s_floor=1)
    print(f"SCHEDULE OK: bound.py matches the formulas of Appendices D and E in {n} schedules and 4 exponent cases")


if __name__ == "__main__":
    main()
