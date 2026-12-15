"""Mutation tests: each corrupted copy of a verifier input must make the verifier fail.

Run with python3 mutation_test.py. Works in a temporary directory; the files here are not changed.
"""
import json, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(tmp, script):
    return subprocess.run([sys.executable, script], cwd=tmp, capture_output=True, text=True).returncode


def mutate(name, edit):
    with tempfile.TemporaryDirectory() as tmp:
        for f in HERE.iterdir():
            if f.is_file():
                shutil.copy(f, tmp)
        scripts = edit(Path(tmp))
        codes = {s: run(tmp, s) for s in scripts}
        assert all(c != 0 for c in codes.values()), (name, codes)
        print(f"{name}: corrupted input rejected, exit codes {codes}")


def tighten_planar_bound(tmp):
    # Lower the first planar block-norm bound from 1052/1000 to 1000/1000.
    data = json.loads((tmp / "rows.json").read_text())
    assert data["planar_bounds"][0] == [1, 0, 1052]
    data["planar_bounds"][0][2] = 1000
    (tmp / "rows.json").write_text(json.dumps(data))
    return ["proj_replay.py", "proj_independent.py"]


def change_d(tmp):
    # Replace d = 12/25 by 47/100 in both tetrahedral verifiers.
    p = tmp / "tetra_verify.py"
    s = p.read_text()
    assert "4:(48000,48000)" in s and "d, e = 48*p//100" in s
    p.write_text(s.replace("4:(48000,48000)", "4:(47000,47000)").replace("d, e = 48*p//100", "d, e = 47*p//100"))
    q = tmp / "tetra_cube_check.py"
    s = q.read_text()
    assert "lo = (292, 353, 105, 480, 140)" in s
    q.write_text(s.replace("lo = (292, 353, 105, 480, 140)", "lo = (292, 353, 105, 470, 140)")
                  .replace("hi = (296, 354, 113, 480, 140)", "hi = (296, 354, 113, 470, 140)"))
    return ["tetra_verify.py", "tetra_cube_check.py"]


if __name__ == "__main__":
    mutate("planar bound 1052 -> 1000", tighten_planar_bound)
    mutate("parameter d = 12/25 -> 47/100", change_d)
    print("all mutation tests: every corrupted input was rejected")
