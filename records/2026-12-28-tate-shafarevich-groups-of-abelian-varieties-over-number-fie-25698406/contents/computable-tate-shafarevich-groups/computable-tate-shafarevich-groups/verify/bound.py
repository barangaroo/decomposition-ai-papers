"""Final outer arithmetic once the fixed geometric majorants have been obtained.

This file does not compute the geometric data of an abelian variety. The inputs
are the certified integer majorants specified in Appendix E of the paper. The result represents
2^(2^outer_exponent) without allocating that integer. All operations are exact.
"""

if not __debug__:
    raise SystemExit("Verification requires assertions. Refusing optimized Python.")


from dataclasses import dataclass


@dataclass(frozen=True)
class Schedule:
    k: int
    c0: int
    r0: int
    u: int
    copies: int
    cutoff: int
    cost_scale: int


def schedule(g, base_degree):
    """The fixed choices in Appendix D.5 of the paper."""
    if not all(type(v) is int and v > 0 for v in (g, base_degree)):
        raise ValueError(
            "The factor dimension and base degree must be positive integers."
        )
    a = 1000 * (g + 1)
    b = 10 * 10**4 * a
    k = 200 * b * g**2
    c0 = 10**5 * k
    u = 25 * base_degree * 4 * c0 * k
    cutoff = 32 * k * u + 1
    return Schedule(k, c0, 64 * c0, u, 64 * u**2 + 1, cutoff, 32 * k * cutoff * u)


def outer_exponent(g, base_degree, *, cost, shift, log_floor, p_floor, s_floor):
    """An integer e representing an upper bound 2^(2^e) on prime support.

    p_floor here is a lower bound on P = log(p), not on the auxiliary prime.
    s_floor is for the integer in Appendix A.2 of the paper, not a slot thickness.
    """
    if not all(
        type(v) is int and v >= 1 for v in (cost, shift, log_floor, p_floor, s_floor)
    ):
        raise ValueError("Supply positive integer majorants, rounding up.")
    w = schedule(g, base_degree)
    # log2(10) < 10/3, so 10^(200000*21) < 2^14000000.
    opening = (4 * (w.r0 + 2 * w.c0 + 2)) << 14_000_000
    log_req = max(
        log_floor, 10**10, opening, 1000 * g, w.r0, (w.cost_scale * (shift + 1)) ** 8
    )
    m = max(
        2 * log_req,
        p_floor.bit_length(),
        s_floor.bit_length(),
        105 + 101 * (64 * base_degree).bit_length(),
        6 * g * (32 * w.cost_scale * (cost + 1)).bit_length(),
        (400 * g * w.k * w.u).bit_length(),
        w.cost_scale.bit_length(),
    )
    return 102 * m
