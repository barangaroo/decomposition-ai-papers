"""Try to break the checks: every corruption must be rejected.

Run from this directory:  python3 -B stress.py

1. Positive stress options. Each of these runs both programs of one part on
   a sample and, inside, feeds them a list of altered inputs that both must
   reject (turn: eleven alterations; cover: sixteen corruptions of two roots;
   tangent and coupled: altered small-turn trees). The option succeeds only
   if every alteration was rejected and the unaltered input was accepted.
2. Mutation controls. Each command changes one fact the proof relies on
   (removes a root, substitutes an impossible exclusion, shrinks a chord
   bound, discards a whole half-space, drops an iterate from a power, sets
   the scale cap to zero, moves a piece of the control dissection, ...) and
   must exit with an error.
3. Every Python driver must refuse to run under python3 -O.
"""

import subprocess as sp
import sys
import time
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions")

ROOT = Path(__file__).resolve().parent.parent

PASS = [
    ("turn/verify.py", "--base"),
    ("turn/verify.py", "--stress"),
    ("cover/verify.py", "--stress"),
    ("tangent/verify.py", "--stress"),
    ("coupled/verify.py", "--stress"),
    ("mirror/replay.py", "--base"),
    ("solution/shifts.py", "--sample"),
]

FAIL = [
    ("solution/verify.py", "--mutate"),     # angular root (36,23,60) removed
    ("turn/verify.py", "--mutate"),
    ("cover/verify.py", "--mutate"),
    ("tangent/verify.py", "--mutate"),
    ("coupled/verify.py", "--mutate"),
    ("mirror/replay.py", "--mutate"),
    ("solution/spot.py", "--mutate"),       # impossible exclusion of A
    ("solution/direct.py", "--mutate"),
    ("solution/bernstein.py", "--mutate"),
    ("solution/extreme.py", "--mutate"),
    ("solution/arcs.py", "--mutate"),       # chord bound 10^-6
    ("solution/halves.py", "--mutate"),     # cut discarding the whole domain
    ("solution/words.py", "--mutate"),      # one iterate removed from a power
    ("solution/shifts.py", "--sample --mutate"),  # total-scale cap set to 0
    ("solution/control.py", "--mutate"),    # translation 6 -> 5
]


def run(path, args):
    start = time.time()
    r = sp.run([sys.executable, "-B", str(ROOT / path), *args.split()],
               cwd=(ROOT / path).parent, capture_output=True, text=True)
    return r, time.time() - start


def main():
    for path, args in PASS:
        r, t = run(path, args)
        assert r.returncode == 0, (path, args, r.stdout[-500:], r.stderr[-500:])
        last = (r.stdout.strip().splitlines() or [""])[-1]
        print("accepted  %s %s: %s" % (path, args, last), flush=True)
    for path, args in FAIL:
        r, t = run(path, args)
        assert r.returncode != 0, (path, args, "corruption was not rejected", r.stdout[-500:])
        err = [l.strip() for l in r.stderr.splitlines() if l.strip()]
        key = [l for l in err if "Error" in l or "Assertion" in l or "error" in l or "failed" in l]
        err = key or err
        assert err, (path, args, "no error message")
        print("rejected  %s %s: %s" % (path, args, err[-1][:90]), flush=True)
    drivers = sorted(p for p in ROOT.rglob("*.py") if "__debug__" in p.read_text())
    for p in drivers:
        r = sp.run([sys.executable, "-B", "-O", str(p), "--help"], cwd=p.parent,
                   capture_output=True, text=True)
        assert r.returncode != 0 and "RuntimeError" in r.stderr, (p, r.stderr[-300:])
    print("refused under -O: %d of %d Python files" % (len(drivers), len(list(ROOT.rglob("*.py")))))
    print("All %d stress runs, %d mutation controls and %d -O refusals behaved as required"
          % (len(PASS), len(FAIL), len(drivers)))


if __name__ == "__main__":
    main()
