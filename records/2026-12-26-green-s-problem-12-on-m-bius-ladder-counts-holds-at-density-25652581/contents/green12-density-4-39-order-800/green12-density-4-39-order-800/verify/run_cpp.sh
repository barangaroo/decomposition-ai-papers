#!/bin/bash
# Build density_check.cpp (C++17, GMP) and run it on the certificate, then on three corrupted
# copies, each of which must be rejected with exit code 1.
# GMP is looked up under $GMP_PREFIX (default /opt/homebrew); CXX defaults to c++.
set -euo pipefail
cd "$(dirname "$0")"
GMP_PREFIX="${GMP_PREFIX:-/opt/homebrew}"
WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT
"${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra -Werror -I"$GMP_PREFIX/include" density_check.cpp \
  -L"$GMP_PREFIX/lib" -lgmp -o "$WORK/density_check_cpp"
echo "compiled density_check.cpp with -O3 -std=c++17 -Wall -Wextra -Werror (0 warnings)"
"$WORK/density_check_cpp" cert_green12_4of39.json
python3 - "$WORK" <<'PY'
import copy, json, os, subprocess, sys
work = sys.argv[1]
base = json.load(open("cert_green12_4of39.json"))
def bump_tc(c):
    c["intervals"][5]["tc"] = [c["intervals"][5]["tc"][0] + 25, c["intervals"][5]["tc"][1]]
def neg_um(c):
    c["intervals"][0]["um"] = [-1, 1]
def neg_k14(c):
    c["small_x"]["K14"] = [-7, 4]
killed = 0
for name, fn in (("raise t_c on interval 6", bump_tc), ("u_m = -1 on interval 1", neg_um), ("K^(1/4) bound = -7/4", neg_k14)):
    m = copy.deepcopy(base); fn(m)
    p = os.path.join(work, "mutant.json")
    json.dump(m, open(p, "w"))
    r = subprocess.run([os.path.join(work, "density_check_cpp"), p], capture_output=True, text=True)
    assert r.returncode == 1, (name, r.returncode, r.stdout, r.stderr)
    killed += 1
    print(f"mutant rejected (exit 1): {name}")
assert killed == 3
print("density_check.cpp: 3/3 corrupted certificates rejected")
PY
