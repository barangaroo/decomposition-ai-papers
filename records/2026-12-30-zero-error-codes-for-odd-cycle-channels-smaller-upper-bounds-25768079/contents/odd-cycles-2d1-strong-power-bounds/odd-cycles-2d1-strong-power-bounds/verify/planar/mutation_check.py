"""Non-vacuity test: certificates with the Fourier weights removed, or with the planar
constant lowered, must be rejected by the global checks of both verifiers."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import json, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rejected(script, data):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "mutant.json"
        path.write_text(json.dumps(data))
        r = subprocess.run([sys.executable, str(HERE / script), str(path)], capture_output=True)
        return r.returncode != 0


for n in (4, 5, 6):
    base = json.loads((HERE / f"c9_power{n}_dual.json").read_text())
    no_fourier = dict(base, fourier=[])
    lowered = dict(base, line=[base["line"][0] - base["denominator"]] + base["line"][1:])
    for script in ("check_planar_certificate.py", "replay_planar_global.py"):
        assert rejected(script, no_fourier), (n, script, "fourier removed")
        assert rejected(script, lowered), (n, script, "line constant lowered")
    print(f"power {n}: both mutants rejected by both verifiers")
