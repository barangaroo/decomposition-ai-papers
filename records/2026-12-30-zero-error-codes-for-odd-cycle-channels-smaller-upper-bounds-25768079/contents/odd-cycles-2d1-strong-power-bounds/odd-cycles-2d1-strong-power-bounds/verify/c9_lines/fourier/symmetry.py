"""Exact batched Fourier phase counts for powers of an odd cycle.

For distance profile P, H(q,P,t) counts vectors x in the signed-permutation
orbit P with q.x = t mod p. Permuting or negating coordinates of q permutes x
within that orbit. For a unit u, H(q,P,t) = H(u*q,P,u*t). The phase label
matters even when the character has been reduced to a canonical profile.
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import defaultdict
from collections.abc import Iterable, Iterator, Sequence
from itertools import combinations_with_replacement
from math import gcd

Profile = tuple[int, ...]
Table = dict[Profile, list[int]]


def unsigned_profile(vec: Iterable[int], p: int) -> Profile:
    """Signed-permutation representative, including for noncanonical residues."""
    return tuple(sorted(min(x % p, (-x) % p) for x in vec))


def phase_distributions(
    character: Sequence[int], p: int = 9
) -> dict[tuple[int, ...], list[int]]:
    """Exact integer phase residue counts mod p for every unsigned distance profile."""
    assert p >= 3 and (p % 2 == 1)
    max_d = (p - 1) // 2
    states: dict[tuple[int, ...], list[int]] = {(): [1] + [0] * (p - 1)}
    for coord in character:
        new_states: dict[tuple[int, ...], list[int]] = {}
        for profile, counts in states.items():
            for dist in range(max_d + 1):
                key = tuple(sorted(profile + (dist,)))
                bucket = new_states.get(key)
                if bucket is None:
                    bucket = [0] * p
                    new_states[key] = bucket
                choices = (0,) if dist == 0 else (dist, p - dist)
                for step in choices:
                    shift = (coord * step) % p
                    for i, c in enumerate(counts):
                        if c:
                            bucket[(i + shift) % p] += c
        states = new_states
    return states


def _representative(q: Profile, p: int) -> tuple[Profile, int]:
    # u and -u have the same unsigned profile. Never divide by a nonunit,
    # including when q itself has a nontrivial stabilizer (e.g. 3 mod 9).
    return min(
        (unsigned_profile((u * a for a in q), p), u)
        for u in range(1, p // 2 + 1)
        if gcd(u, p) == 1
    )


def _layers(n: int, p: int):
    """For each new distance, precompute the destination of every shorter word."""
    letters = range(p // 2 + 1)
    profiles = [()]
    layers = []
    for k in range(1, n + 1):
        longer = list(combinations_with_replacement(letters, k))
        ids = {profile: i for i, profile in enumerate(longer)}
        targets = [
            [ids[tuple(sorted(prev + (d,)))] for prev in profiles] for d in letters
        ]
        layers.append((len(longer), targets))
        profiles = longer
    return profiles, layers


def _packed_tables(keys, p, n):
    """Compute common prefixes once, keeping only the current path of tables."""
    profiles, layers = _layers(n, p)
    # One base-2**width digit per residue. Every partial bucket is bounded
    # by the total p**n, strictly below this base. No addition carries.
    width = (p**n).bit_length()
    bits = width * p
    mask = (1 << bits) - 1
    digit = (1 << width) - 1

    def advance(row, a, layer):
        size, targets = layer
        nxt = [0] * size
        for d, destinations in enumerate(targets):
            shift = (a * d % p) * width
            if not shift:
                # Distance zero occurs once. Both signs of every other
                # distance count, even if they give the same residue.
                mult = 1 if d == 0 else 2
                for j, number in zip(destinations, row):
                    nxt[j] += mult * number
            else:
                other = bits - shift
                for j, number in zip(destinations, row):
                    plus = ((number << shift) & mask) | (number >> other)
                    minus = ((number << other) & mask) | (number >> shift)
                    nxt[j] += plus + minus
        return nxt

    previous, stack = (), [[1]]
    for key in sorted(keys):
        common = 0
        while common < len(previous) and previous[common] == key[common]:
            common += 1
        del stack[common + 1 :]
        for k in range(common, n):
            stack.append(advance(stack[-1], key[k], layers[k]))
        previous = key
        yield (
            key,
            {
                profile: [(v >> (i * width)) & digit for i in range(p)]
                for profile, v in zip(profiles, stack[-1])
            },
        )


def phase_rows(
    characters: Iterable[Sequence[int]],
    p: int = 9,
    *,
    symmetry: bool = True,
    cross_check: bool = False,
    stats: dict | None = None,
) -> Iterator[tuple[int, Table]]:
    """Yield (original row index, phase table) in orbit order. Treat tables as read-only.

    With cross_check, compare every output cell with the original per-row
    recurrence. With symmetry disabled only that reference recurrence runs.
    """
    if type(p) is not int or p < 3 or p % 2 == 0:
        raise ValueError("expected an odd modulus >= 3")
    if cross_check and not symmetry:
        raise ValueError("cross-check needs symmetry enabled")
    rows = [tuple(q) for q in characters]
    n = len(rows[0]) if rows else 0
    if any(len(q) != n or any(type(v) is not int for v in q) for q in rows):
        raise ValueError("expected equal-length integer characters")
    groups = defaultdict(list)
    if symmetry:
        for i, q in enumerate(rows):
            key, unit = _representative(q, p)
            groups[key].append((i, unit))
    if stats is not None:
        stats.update(
            enabled=symmetry,
            rows=len(rows),
            phase_tables=len(groups) if symmetry else len(rows),
            cross_checked=cross_check,
        )
    if not symmetry:
        for i, q in enumerate(rows):
            yield i, phase_distributions(q, p)
        return
    if not rows:
        return
    for key, table in _packed_tables(groups, p, n):
        for i, unit in groups[key]:
            if unit == 1:
                result = table
            else:
                labels = [(unit * t) % p for t in range(p)]
                result = {
                    profile: [bucket[t] for t in labels]
                    for profile, bucket in table.items()
                }
            if cross_check and result != phase_distributions(rows[i], p):
                raise AssertionError(
                    f"phase counts differ for C_{p} character {rows[i]}"
                )
            yield i, result
