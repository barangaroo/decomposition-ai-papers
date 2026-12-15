#!/usr/bin/env bash
# Replays every exact check in this archive. Run from the archive root:
#   bash verify/run_all.sh            (exact checks; C99 + standard-library Python only)
#   bash verify/run_all.sh --symbolic (also runs the SymPy/mpmath symbolic check; needs sympy, mpmath)
# Every step exits nonzero on failure (set -e); no verdict is printed without a check behind it.
set -euo pipefail
cd "$(dirname "$0")/.."
SYMBOLIC=0
for a in "$@"; do [ "$a" = "--symbolic" ] && SYMBOLIC=1; done

echo "Compiler: $(clang --version | head -n 1)"
echo "Python:   $(python3 --version)"

echo "[1] Compile verify/verify_3phase_exact.c (C99, -Werror, no -lm)"
clang -std=c99 -O3 -Wall -Wextra -Werror verify/verify_3phase_exact.c -o verify/verify_3phase_exact

echo "[2] Static scans: no floating-point tokens in the C source, no float literals in the Python verifier"
python3 - <<'PY'
import ast, re
c = open("verify/verify_3phase_exact.c", encoding="utf-8").read()
c = re.sub(r"/\*.*?\*/", "", c, flags=re.S); c = re.sub(r"//.*", "", c); c = re.sub(r'"(?:\\.|[^"\\])*"', '""', c)
bad = re.findall(r"\b(?:float|double|math\.h|sqrt|cos|sin|tan|atan|pow|fabs|ceil|floor|round)\b", c)
assert not bad, bad
tree = ast.parse(open("verify/verify_independent_exact.py", encoding="utf-8").read())
allowed = {"sys", "time", "math", "fractions", "concurrent.futures"}
for n in ast.walk(tree):
    assert not (isinstance(n, ast.Constant) and isinstance(n.value, float)), n.value
    if isinstance(n, ast.Import):
        assert all(a.name in allowed for a in n.names)
    if isinstance(n, ast.ImportFrom):
        assert n.module in allowed
    assert not (isinstance(n, ast.Name) and n.id in {"float", "round"})
print("  scans clean")
PY
if nm -u verify/verify_3phase_exact | grep -E '(_sqrt|_cos|_sin|_tan|_pow|_fabs|_ceil|_floor|_exp|_log|__float|__fix|__adddf|__muldf)'; then
  echo "unexpected floating-point symbols"; exit 1; fi

echo "[3] C99 verifier on data/cert_r3092.txt (r = 773/2500)"
# Theorem 1 needs r = 773/2500: pin the certificate header and the accepted radius.
read -r tag rnum rden _ < data/cert_r3092.txt
[ "$tag" = "HEADER" ] && [ "$rnum" = "773" ] && [ "$rden" = "2500" ] || { echo "certificate header is not r = 773/2500"; exit 1; }
out3="$(mktemp)"
time ./verify/verify_3phase_exact data/cert_r3092.txt | tee "$out3"
grep -qx "ALL CHECKS PASSED: certificate accepted for r = 773/2500" "$out3" || { echo "r = 773/2500 not confirmed"; exit 1; }
rm -f "$out3"
echo "  header and accepted radius are r = 773/2500"
echo "[4] C99 verifier on data/cert_r3090.txt (r = 309/1000)"
./verify/verify_3phase_exact data/cert_r3090.txt

echo "[5] C99 built-in mutations (each must exit 2)"
for m in 1 2 3 4 5 6; do
  set +e; ./verify/verify_3phase_exact data/cert_r3092.txt --mutate "$m" >/dev/null 2>&1; ec=$?; set -e
  echo "  mutation $m: exit=$ec"; [ "$ec" -eq 2 ]
done

echo "[6] Python verifier (Bareiss minors; ignores the stored Cholesky factor) + its 6 mutations on cert_r3092.txt"
out6="$(mktemp)"
time python3 verify/verify_independent_exact.py data/cert_r3092.txt --self-test | tee "$out6"
grep -q "PASS (.*): r=773/2500," "$out6" || { echo "Python verifier did not confirm r = 773/2500"; exit 1; }
rm -f "$out6"

echo "[7] Separately written C99 verifier (verify/cleanroom/) on both certificates"
clang -std=c99 -O3 -Wall -Wextra -Werror verify/cleanroom/cleanroom_verify_cert_c99.c -o verify/cleanroom/cleanroom_verify_cert_c99
if nm -u verify/cleanroom/cleanroom_verify_cert_c99 | grep -E '(_sqrt|_cos|_sin|_tan|_pow|_fabs|_exp|_log|__adddf|__muldf)'; then
  echo "unexpected floating-point symbols"; exit 1; fi
time ./verify/cleanroom/cleanroom_verify_cert_c99 data/cert_r3090.txt
out7="$(mktemp)"
time ./verify/cleanroom/cleanroom_verify_cert_c99 data/cert_r3092.txt | tee "$out7"
grep -q "PASS: r=773/2500 " "$out7" || { echo "separate C99 verifier did not confirm r = 773/2500"; exit 1; }
rm -f "$out7"

echo "[8] File-level tamper suite (8 cases; corrupted certificates must be rejected)"
time python3 verify/cleanroom/cleanroom_tamper_test.py

if [ "$SYMBOLIC" -eq 1 ]; then
  echo "[9] Symbolic re-derivation of the reduction identities (SymPy, mpmath)"
  time "${PYTHON_SYMBOLIC:-python3}" verify/cleanroom/cleanroom_verify_borsuk_math.py
fi
echo "ALL STEPS EXITED 0"
