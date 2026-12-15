"""Independently regenerate the Taylor minimum words for a direct rank-four replay."""

import subprocess
import sys
import tempfile

from taylor import INFTY, N, POINTS, code, echelon, exceptional_orbits, gram, normalized_replay
from taylor_d3 import point, orbit_census


def scale(a, b, c):
    return point(2*a - b, a + 2*b, 5*c)


def invert(a, b, c):
    if a == b == c == 0:
        return INFTY
    real = 4 * (a*a+b*b) % 7
    inverse_norm = pow((real*real+c*c) % 7, -1, 7)
    return point((a*real+b*c)*inverse_norm, (b*real-a*c)*inverse_norm, -c*inverse_norm)


def make_map(operation, infinity_image):
    result = [operation(*p) for p in POINTS] + [infinity_image]
    assert sorted(result) == list(range(N))
    return result


def image(word, permutation):
    result = 0
    while word:
        bit = word & -word
        result |= 1 << permutation[bit.bit_length() - 1]
        word ^= bit
    return result


def orbit_full(anchor, permutations):
    found = {anchor}
    queue = [anchor]
    for word in queue:
        for permutation in permutations:
            moved = image(word, permutation)
            if moved not in found:
                found.add(moved)
                queue.append(moved)
    return found


def minimum_words():
    basis = code(gram())
    seeds = []
    for exceptions in exceptional_orbits():
        seeds.extend(normalized_replay(basis, exceptions, collect_words=True))
    at_infinity, _ = orbit_census(seeds)
    permutations = [
        make_map(lambda a, b, c: point(a, b, c + 1), INFTY),
        make_map(lambda a, b, c: point(a + 1, b, c + b), INFTY),
        make_map(lambda a, b, c: point(a, b + 1, c - a), INFTY),
        make_map(scale, INFTY),
    ]
    anchor = at_infinity[-1]
    assert orbit_full(anchor, permutations) == set(at_infinity)
    permutations.append(make_map(invert, 0))
    words = orbit_full(anchor, permutations)
    assert len(words) == 58_996
    assert len(words) * 96 == len(at_infinity) * N
    assert set(at_infinity) == {word for word in words if word >> INFTY}
    # Validate each resulting word algebraically, independently of the permutation model.
    pivots = list(echelon(basis, range(N)).items())
    for word in words:
        assert bin(word).count("1") == 96
        for i, pivot in pivots:
            if (word >> i) & 1:
                word ^= pivot
        assert word == 0
    return anchor, sorted(words)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: taylor_rank_four_replay.py DIRECT_REPLAY_BINARY")
    anchor, words = minimum_words()
    with tempfile.TemporaryFile(mode="w+") as stream:
        for word in [anchor, *words]:
            print(*(word >> j & (2**64-1) for j in range(0, 384, 64)), file=stream)
        stream.seek(0)
        subprocess.run([sys.argv[1]], stdin=stream, check=True)


if __name__ == "__main__":
    main()
