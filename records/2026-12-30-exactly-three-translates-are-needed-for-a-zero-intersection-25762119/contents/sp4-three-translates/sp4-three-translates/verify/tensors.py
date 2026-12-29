"""Compare the formulas with the original tensor and raising-kernel implementations."""
from math import comb
from pathlib import Path
import argparse
import sys

if not __debug__:
    sys.exit("Run without -O.")

import flags


def predict(short, m, b):
    if short:
        size = comb(m+b+3, 3)-comb(b+2, 3)
        pair = m+1+sum(range(m+1, 0, -2)) if b == 1 else 2*(m+1)+int(m % 2 == 0)
    else:
        assert b % 2 == 0
        def harmonics(k):
            return (k+1)*(k+2)*(2*k+3)//6
        size = harmonics(m+b//2)-harmonics(b//2-1)
        pair = m+1
    return size, pair, 0, m+1, m+1


def main(base, mutate):
    cases = [(short, m, b) for short in (True, False)
             for b in ((1, 2, 3) if short else (2, 4))
             for m in sorted({b, b+1, 2*b})]
    assert len(cases) == 14
    cases += [(True, 7, 1), (True, 5, 2), (True, 4, 4), (True, 5, 3),
              (False, 5, 2), (False, 6, 4)]
    for parameters in cases[:1] if base else cases:
        values = predict(*parameters)
        direct = flags.intersections(*parameters, mutate)
        joint = flags.joint_rank(*parameters)
        assert values == direct == joint, (parameters, values, direct, joint)
        print(1 if parameters[0] else 2, *parameters[1:], "|", *values, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    main(args.base, args.mutate)
