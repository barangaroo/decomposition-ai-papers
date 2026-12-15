#!/usr/bin/env python3
"""Explicit exact check of the E8 statements on actual lattice vectors (third check for E8).

E8 = { x in Z^8 or (Z+1/2)^8 : sum(x) even }.  We work in doubled coordinates X = 2x (integers),
so |x|^2 = |X|^2/4 and x.y = X.Y/4.  All arithmetic is integer or Fraction.

Enumerated: every vector with |x|^2 <= 14.  Asserted:
  * shell sizes 240, 2160, 6720, 17520, 30240, 60480, 82560 (theta series 240*sigma_3(k));
  * for every v with 0 < |v|^2 <= 12, p = v/4 lies in the closed Voronoi cell V: checked against all
    240 roots; vectors of norm >= 4 satisfy it by Cauchy-Schwarz since 4|p|^2 <= 3 < 4 (asserted);
    |v - 2p|^2 = |v|^2/4 < 4 = (2R)^2; and the active roots at p together with v span a subspace of
    dimension at most 7 < n, so a nonzero h orthogonal to v, p and all active roots exists
    (exact rank by Fraction Gaussian elimination);
  * for every v with |v|^2 = 14 there is y in V (checked against all roots; Cauchy-Schwarz for the
    rest) with |v - 2y|^2 <= 14/3 = (2R)^2 * 7/6, using y = v/4 if every root pairs with v at most 4,
    and y = (u + w)/3 with w = v - 2u otherwise.
Does NOT check: the continuum overlap argument, the packing theorem, or the Leech lattice.
"""
from fractions import Fraction as Q
import sys
import time


def enumerate_e8(max_norm4):
    """All X (doubled coords) with |X|^2 <= max_norm4, all coords same parity, sum X = 0 mod 4."""
    out = []
    for par in (0, 1):
        vals = [a for a in range(-8, 9) if a % 2 == par]
        def rec(prefix, s2):
            k = len(prefix)
            if k == 8:
                if sum(prefix) % 4 == 0:
                    out.append(tuple(prefix))
                return
            rem = 8 - k - 1
            minrest = rem * (1 if par else 0)
            for a in vals:
                t = s2 + a * a
                if t + minrest <= max_norm4:
                    prefix.append(a)
                    rec(prefix, t)
                    prefix.pop()
        rec([], 0)
    return out


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def rank(rows):
    M = [[Q(x) for x in r] for r in rows]
    r = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [M[i][k] - f * M[r][k] for k in range(ncol)]
        r += 1
    return r


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    t0 = time.time()
    vecs = enumerate_e8(56)  # |x|^2 <= 14  <=>  |X|^2 <= 56
    shells = {}
    for X in vecs:
        n4 = dot(X, X)
        if n4:
            assert n4 % 8 == 0  # |x|^2 even
            shells.setdefault(n4 // 4, []).append(X)
    sizes = {k: len(shells[k]) for k in sorted(shells)}
    assert sizes == {2: 240, 4: 2160, 6: 6720, 8: 17520, 10: 30240, 12: 60480, 14: 82560}, sizes
    print(f"E8 shells |x|^2<=14 enumerated: {sizes}")
    roots = shells[2]
    # In doubled coordinates, the Voronoi inequality y.x <= |x|^2/2 for a root x reads (Y.X)/4 <= 1.
    n_short = 0
    max_active_dim = 0
    for N in (2, 4, 6, 8, 10, 12):
        assert 4 * Q(N, 16) < 4  # Cauchy-Schwarz covers all non-roots (norm >= 4)
        assert Q(N, 4) < 4       # |v - 2p|^2 < (2R)^2
        for V_ in shells[N]:
            # p = v/4, so P = V_/4 in doubled coords; p.x = (V_.X)/16
            active = []
            for X in roots:
                pr = dot(V_, X)          # p.x = pr/16 (integer comparison, exact)
                assert pr <= 16, ("v/4 outside V", V_, X)
                if pr == 16:
                    active.append(X)
            dim = rank(active + [list(V_)])
            assert dim <= 7, (V_, dim)  # a nonzero h orthogonal to all of them exists
            max_active_dim = max(max_active_dim, dim)
            n_short += 1
    print(f"All {n_short} vectors with 0<|v|^2<=12: v/4 in V, |v-2p|^2<4, "
          f"max dim span(active roots, v) = {max_active_dim} < 8")
    d02 = Q(14, 3)
    n_a = n_b = 0
    for V_ in shells[14]:
        pair = [(dot(V_, X) // 4, X) for X in roots]  # v.x = dot/4, an integer in E8
        assert all(dot(V_, X) % 4 == 0 for X in roots)
        top = max(p for p, _ in pair)
        assert top <= 5
        if top <= 4:
            Y = [Q(a, 4) for a in V_]                       # y = v/4 (doubled coords)
            n_a += 1
        else:
            U = next(X for p, X in pair if p == 5)
            W = [V_[i] - 2 * U[i] for i in range(8)]
            assert dot(W, W) == 8                            # w is a root
            Y = [Q(U[i] + W[i], 3) for i in range(8)]        # y = (u+w)/3
            n_b += 1
        if top <= 4:
            assert all(dot(V_, X) <= 16 for X in roots)     # y.x = (V.X)/16 <= 1
        else:
            for X in roots:
                assert sum(Y[i] * X[i] for i in range(8)) / 4 <= 1
        y2 = sum(c * c for c in Y) / 4
        assert 4 * y2 < 4                                   # Cauchy-Schwarz for norms >= 4
        gap = sum((Q(V_[i]) - 2 * Y[i]) ** 2 for i in range(8)) / 4
        assert gap <= d02, (V_, gap)
    print(f"All {len(shells[14])} vectors with |v|^2=14: witness in V with |v-2y|^2<=14/3 "
          f"({n_a} via y=v/4, {n_b} via y=(u+w)/3)")
    print(f"All assertions passed. {time.time()-t0:.1f}s")


def mutation():
    """Shrinking the root bound must break the check: a vector of norm 12 pairs to 4 with some root."""
    roots = [X for X in enumerate_e8(8) if dot(X, X) == 8]
    v = next(X for X in enumerate_e8(48) if dot(X, X) == 48 and max(dot(X, R) for R in roots) == 16)
    # using p = v/3 instead of v/4 must leave V
    return any(Q(dot(v, R), 12) > 1 for R in roots)


if __name__ == "__main__":
    main()
    assert mutation(), "mutated witness was not rejected"
    print("Mutation test: p = v/3 for a norm-12 vector is rejected (leaves V).")
