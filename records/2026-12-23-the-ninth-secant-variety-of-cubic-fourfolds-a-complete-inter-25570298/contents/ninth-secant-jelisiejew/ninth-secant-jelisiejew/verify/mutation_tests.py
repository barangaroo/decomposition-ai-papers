"""Mutation tests for the four verifiers (added in the preprint package; not part of the proof).

Each test copies the verifier scripts into a temporary directory, applies a text substitution that makes the
checked statement false, runs the mutated script, and requires a nonzero exit status. The substitution itself is
asserted to have changed the source, so a stale pattern cannot make a test pass vacuously.

Run:  python3 mutation_tests.py     (a few seconds; needs NumPy, like the verifiers)
Exit status 0 only if every mutated script fails.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = ["common_exact.py", "verify_projected_ranks.py", "verify_smooth_and_component.py",
         "verify_nonic_plane.py", "verify_veronese_incidence.py"]

# (name, script to run, file to edit, old text, new text)
MUTATIONS = [
    ("nonic: F0 replaced by the quartic-cone witness (which lies in D, so N = c*h^3)",
     "verify_nonic_plane.py", "verify_nonic_plane.py",
     "    F0 = [[[vals[tuple(sorted((a, b, c)))] for c in range(6)] for b in range(6)] for a in range(6)]\n",
     "    from verify_projected_ranks import cone_tensor\n"
     "    F0 = [[[cone_tensor(a, b, c) for c in range(6)] for b in range(6)] for a in range(6)]\n"),
    ("projected ranks: witness replaced by the cube of (1,...,1)",
     "verify_projected_ranks.py", "verify_projected_ranks.py",
     "    return CONE[idx.count(5)][sum(x for x in idx if x != 5)]\n",
     "    return 1\n"),
    ("smooth/component: witness replaced by the cube of (1,...,1)",
     "verify_smooth_and_component.py", "verify_projected_ranks.py",
     "CONE = (\n",
     "CONE = ((1,) * 13, (1,) * 9, (1,) * 5, (1,)) if True else (\n"),
    ("veronese incidence: the nine points all equal",
     "verify_veronese_incidence.py", "verify_veronese_incidence.py",
     "    pts = [[rng.randint(-7, 7) for _ in range(3)] for _ in range(9)]\n",
     "    pts = [[1, 0, 0] for _ in range(9)]\n"),
]


def main():
    failures = 0
    for name, script, target, old, new in MUTATIONS:
        tmp = tempfile.mkdtemp(prefix="mut_")
        try:
            for f in FILES:
                shutil.copy(os.path.join(HERE, f), tmp)
            path = os.path.join(tmp, target)
            src = open(path).read()
            assert old in src, "mutation pattern not found: " + name
            open(path, "w").write(src.replace(old, new))
            res = subprocess.run([sys.executable, script], cwd=tmp, capture_output=True, text=True)
            last = (res.stderr.strip().splitlines() or res.stdout.strip().splitlines() or [""])[-1]
            ok = res.returncode != 0 and "ALL ASSERTIONS HOLD" not in res.stdout
            print(("REJECTED (exit %d): " % res.returncode if ok else "NOT REJECTED (exit %d): " % res.returncode)
                  + name + "  [" + last[:100] + "]")
            failures += 0 if ok else 1
        finally:
            shutil.rmtree(tmp)
    assert failures == 0, "%d mutated script(s) were not rejected" % failures
    print("ALL %d MUTATIONS REJECTED" % len(MUTATIONS))
    return 0


if __name__ == "__main__":
    sys.exit(main())
