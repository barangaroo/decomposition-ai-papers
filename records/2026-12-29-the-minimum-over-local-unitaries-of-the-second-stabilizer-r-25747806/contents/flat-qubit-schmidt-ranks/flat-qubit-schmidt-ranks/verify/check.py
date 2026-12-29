"""Exact proof checks for flat qubit Schmidt spectra, including a failing perturbation."""
import pathlib
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

HERE = pathlib.Path(__file__).resolve().parent
if __name__ == "__main__":
    if len(sys.argv) > 1:
        assert len(sys.argv) == 2 and sys.argv[1] in ("--mutate", "--base")
    subprocess.run([sys.executable, "-B", "patterns.py", *sys.argv[1:]], cwd=HERE, check=True)
    if len(sys.argv) > 1:
        raise SystemExit(0)
    subprocess.run([sys.executable, "-B", "rows.py"], cwd=HERE, check=True)
    expected = ((204856,29),(828348,37),(1838,24),(82897,26),(5628,20))
    with tempfile.TemporaryDirectory() as tmp:
        binary = pathlib.Path(tmp, "intervals")
        subprocess.run(["c++","-std=c++17","-Wall","-Wextra","-Werror","-O3","-ftrapv",
                        "cover.cpp","-o",str(binary)], cwd=HERE, check=True)
        for mode,(n,d) in enumerate(expected,1):
            r = subprocess.run([str(binary),str(mode)], text=True, check=True, capture_output=True)
            assert r.stdout.strip() == f"mode {mode} leaves {n} max-depth {d}", r.stdout
            print(r.stdout.strip())
    assert sum(x for x,_ in expected) == 1123567
    print("All five covers and finite comparisons passed.")
