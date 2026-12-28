"""Local replay of the independent tests. No network calls or external writes."""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from math import factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Refusing optimized execution.")

here = Path(__file__).resolve().parent
pilot = here
python = [sys.executable]
if os.environ.get("SAGE_PYTHON"):
    sage = [os.environ["SAGE_PYTHON"]]
else:
    if not shutil.which("sage"):
        raise RuntimeError("Provide SAGE_PYTHON or place Sage on PATH.")
    sage = ["sage", "-python"]


def run(runtime, file, *args, refused=None, optimized=False):
    command = (
        runtime + ["-B"] + (["-O"] if optimized else []) + [str(file)] + list(args)
    )
    start = time.monotonic()
    env = os.environ.copy()
    for name in (
        "OMP_NUM_THREADS",
        "OPENBLAS_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
        "MKL_NUM_THREADS",
    ):
        env[name] = "1"
    p = subprocess.run(
        command,
        cwd=here,
        check=False,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=180,
    )
    label = [file.name, *args]
    if refused:
        assert p.returncode != 0 and refused in p.stdout, (command, p.stdout)
        label.append("rejected")
        if optimized:
            label.append("-O")
    else:
        assert p.returncode == 0, (command, p.stdout)
        print(p.stdout.strip())
    print(*label, round(time.monotonic() - start, 3), "s", flush=True)


def corrupt(path, old, new, runtime):
    text = path.read_text()
    assert text.count(old) == 1
    with tempfile.TemporaryDirectory() as work:
        target = Path(work) / path.name
        target.write_text(text.replace(old, new))
        run(runtime, target, refused="AssertionError")


def corrupt_bound(old, new):
    """Damage bound.py in a temporary copy; test_schedule.py must then fail."""
    text = (here / "bound.py").read_text()
    assert text.count(old) == 1
    with tempfile.TemporaryDirectory() as work:
        Path(work, "bound.py").write_text(text.replace(old, new))
        shutil.copy(here / "test_schedule.py", work)
        run(python, Path(work) / "test_schedule.py", refused="AssertionError")


def check_rank_zero():
    # Conductor and local equations are justified in Section 4 of the paper.
    for p, order in ((3, 4), (5, 8)):
        assert (
            1 + sum((y * y - x**3 + x) % p == 0 for x in range(p) for y in range(p))
            == order
        )
    assert 2 * Fraction(314, 100) / (4 * Fraction(99, 70)) > Fraction(11, 10)
    assert Fraction(99, 70) ** 2 > 2
    assert sum(Fraction(11, 10) ** j / factorial(j) for j in range(6)) > 3
    q = Fraction(1, 3)
    assert 8 * (2 * q + 4 * q**3 / (1 - q)) / 4 < 2


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--elliptic", action="store_true")
    opt = p.parse_args()
    check_rank_zero()
    for name, runtime, message in (
        ("split.py", python, "wrong identification"),
        ("ramification.py", python, "wild prime included"),
        ("endpoint.py", python, "power saving lost"),
    ):
        run(runtime, here / name)
        run(runtime, here / name, "--base")
        run(runtime, here / name, "--mutate", refused=message)
        run(runtime, here / name, refused="Refusing", optimized=True)
    for name, runtime, message in (
        ("check_split.py", sage, "-O"),
        ("check_ramification.py", sage, "-O"),
        ("check_endpoint.py", python, "-O"),
    ):
        run(runtime, here / name)
        run(runtime, here / name, refused=message, optimized=True)
    corrupt(here / "check_split.py", "[-1225, -1088]", "[-1225, -1225]", sage)
    corrupt(here / "check_ramification.py", "(36, 45)", "(36, 63)", sage)
    corrupt(here / "check_endpoint.py", "20 * mesh == j", "8 * mesh == j", python)
    run(python, here / "test_schedule.py")
    run(python, here / "test_schedule.py", refused="Refusing", optimized=True)
    corrupt_bound("k = 200 * b * g**2", "k = 2 * g")
    if opt.elliptic:
        run(python, pilot / "check_twists.py")
        for curve in ("E1", "E1513", "E110057"):
            run(sage, pilot / "pilot.py", "--curve", curve)
        run(sage, pilot / "pilot.py", "--mutate", refused="Ignoring index two")
    print("STRESS OK: all direct and independent checks passed, every mutation was rejected"
          + (", elliptic inputs reproduced" if opt.elliptic else ""), flush=True)


if __name__ == "__main__":
    main()
