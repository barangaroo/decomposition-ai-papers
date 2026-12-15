"""Certify five-ball covers for all four-dimensional cylinder extremizers."""
from math import isqrt
from pathlib import Path

SCALE = 100000
UNIT_SQUARED = SCALE**2
RADIUS_SQUARED_LIMIT = 24999 * UNIT_SQUARED // 100000
SQRT_HALF_FLOOR = isqrt(UNIT_SQUARED // 2)
SQRT_HALF_CEIL = SQRT_HALF_FLOOR + 1


def min_norm_squared(box):
    return sum(max(lo, -hi, 0)**2 for lo, hi in box)


def certify(qlo, qhi, centers):
    # Fold x,y to their nonnegative quadrants. The last two coordinates are signed.
    height_limit = isqrt(3 * UNIT_SQUARED // 8) + 1
    boxes = [((0, SCALE//2), (0, SCALE//2), (-SCALE//2, SCALE//2),
              (-height_limit, height_limit))]
    s_min = isqrt(UNIT_SQUARED // 4 - qhi**2)
    visited = largest = covered = excluded = 0
    while boxes:
        box = boxes.pop()
        visited += 1
        (xmin, _), (ymin, _), (_, zmax), (hmin, hmax) = box
        if min_norm_squared(box[:3]) > UNIT_SQUARED // 4:
            excluded += 1
            continue
        # Round the three linear upper bounds on squared norm outward.
        height_upper = hmax * (SQRT_HALF_CEIL if hmax >= 0 else SQRT_HALF_FLOOR)
        height_lower = hmin * (SQRT_HALF_FLOOR if hmin >= 0 else SQRT_HALF_CEIL)
        qz_upper = zmax * (qhi if zmax >= 0 else qlo)
        norm_upper = min(
            sum(max(hi**2, lo**2) for lo, hi in box),
            3 * UNIT_SQUARED // 8,
            5 * UNIT_SQUARED // 8 + height_upper,
            5 * UNIT_SQUARED // 8 - SCALE*xmin - height_lower,
            5 * UNIT_SQUARED // 8 - 2*s_min*ymin + 2*qz_upper + height_upper,
        )
        if norm_upper < min_norm_squared(box):
            excluded += 1
            continue
        for center in centers:
            far = norm_upper + sum(
                a*a - 2*a*(lo if a >= 0 else hi)
                for a, (lo, hi) in zip(center, box))
            if far < RADIUS_SQUARED_LIMIT:
                largest = max(largest, far)
                covered += 1
                break
        else:
            axis = max(range(4), key=lambda i: box[i][1] - box[i][0])
            lo, hi = box[axis]
            assert hi - lo > 1, ('uncovered box', box)
            mid = (lo + hi) // 2
            for interval in ((lo, mid), (mid, hi)):
                boxes.append(box[:axis] + (interval,) + box[axis+1:])
    assert visited == 2*(covered + excluded) - 1
    assert 0 < largest < RADIUS_SQUARED_LIMIT < UNIT_SQUARED // 4
    return visited, largest


def main():
    assert __debug__
    previous = 0
    for line in Path(__file__).with_name('JOIN-CENTERS.txt').read_text().splitlines():
        qlo, qhi, *entries = map(int, line.split())
        assert qlo == previous < qhi <= SCALE//4 and len(entries) == 12
        centers = [entries[i:i+4] for i in (0, 4, 8)]
        assert centers[0][1] == centers[1][0] == centers[2][0] == centers[2][1] == 0
        visits, largest = certify(qlo, qhi, centers)
        print(qlo, qhi, visits, largest)
        previous = qhi
    assert previous == SCALE//4


if __name__ == '__main__':
    main()
