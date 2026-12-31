"""Short negative controls. The full independent positive replays are in run.sh."""

from pathlib import Path
import json
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Run without -O")

ROOT = Path(__file__).resolve().parent
py = [sys.executable, "-B"]


def command(argv, data=""):
    return subprocess.run(argv, capture_output=True, text=True, cwd=ROOT,
                          input=data, timeout=45)


def must_reject(argv, error, data=""):
    run = command(argv, data)
    assert run.returncode != 0 and error in (run.stdout+run.stderr), (
        argv, run.returncode, run.stdout[-300:], run.stderr[-300:])


def make(src, dst):
    opts = [os.getenv("CXX", "c++"), "-std=c++17", "-O2", "-ftrapv"]
    prefix = Path(os.environ.get("GMP_PREFIX", "/opt/homebrew/opt/gmp"))
    if prefix.is_dir():
        opts.extend([f"-I{prefix}/include", f"-L{prefix}/lib"])
    cmd = opts + [src, "-lgmpxx", "-lgmp", "-o", str(dst)]
    run = command(cmd)
    assert run.returncode == 0, run.stderr


def main():
    tested = [
        "tilt", "facets", "laplace", "laplace_second", "large", "large_second",
        "finite/cover", "finite/area", "variance/check", "variance/second",
        "small/compare", "small/root_check", "small/root_raw", "small/mesh",
        "small/tiles", "mixtures", "stress",
    ]
    for path in tested:
        must_reject(py + ["-O", path+".py"], "without -O" if path not in
                    ("tilt", "laplace", "laplace_second", "facets") else "assertions required")
    print("Disabled assertions refused by", len(tested), "Python entry points")
    for name in ("tilt", "facets", "laplace", "laplace_second", "large",
                 "finite/cover", "small/mesh", "mixtures"):
        must_reject(py + [name+".py", "--mutate"], "AssertionError")
        print("Rejected mutation", name)
    with TemporaryDirectory() as where:
        dst = Path(where)
        for name in ("center", "centroid"):
            program = dst/name
            make("small/"+name+".cpp", program)
            assert command([program, "--base"]).returncode == 0
            corrupt = command([program, "--mutate"])
            assert corrupt.returncode != 0 and "assert" in corrupt.stderr.lower()
            print("Rejected corrupted coefficient", name)
        for name in ("interval", "recheck"):
            program = dst/name
            make("finite/"+name+".cpp", program)
            for folder in ("finite", "small"):
                line = (ROOT/folder/"boxes.txt").read_text().splitlines()[0]
                assert command([program], line+"\n").returncode == 0
                terms = line.split()
                terms[10] = terms[11] = "0"
                bad = command([program], " ".join(terms)+"\n")
                assert bad.returncode == 1 and "fail" in (bad.stdout+bad.stderr).lower()
                print("Rejected zero kernel", folder, name)
        program = dst/"check"
        make("variance/check.cpp", program)
        # Direct call to the changed terminal transition avoids any long search.
        code = """
import io, json, sys, subprocess
sys.path.insert(0, 'small')
import root_check
k, a, b, p, L, cut, co = json.load(open('small/extra.json'))[0]
for mutant in [False, True]:
    if mutant:
        sys.argv.append('--mutate')
    f = io.StringIO()
    root_check.terminal(f, k, a, b, p, co)
    run = subprocess.run([sys.argv[1], str(L), str(cut)], input=f.getvalue(),
                         capture_output=True, text=True)
    if mutant:
        assert run.returncode == 1 and 'fail' in run.stdout, run.stdout
    else:
        assert run.returncode == 0 and 'ok' in run.stdout
"""
        trial = command(py + ["-c", code, str(program)])
        assert trial.returncode == 0, (trial.stdout, trial.stderr)
        print("Rejected a hundredfold root credit")
    print("All negative controls behaved as required")


if __name__ == "__main__":
    main()
