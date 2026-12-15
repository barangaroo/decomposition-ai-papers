#!/usr/bin/env bash
# test_mutations.sh — Zero-float/zero-libm source & binary symbol audit plus
# 6 adversarial mutation tests for certify_cw5_x12.c.
# Every mutation MUST exit non-zero, proving PASS is non-vacuous.
set -euo pipefail

cd "$(dirname "$0")"
TMPDIR_MUT="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_MUT"' EXIT

echo "=== 0. Build Clean Certifier ==="
clang -O3 -Wall -Wextra -Werror certify_cw5_x12.c -o certify_cw5_x12

echo ""
echo "=== 1. Zero-Float / Zero-Libm Source & Binary Symbol Audit ==="
python3 - certify_cw5_x12.c <<'PY'
import re, sys
src = open(sys.argv[1]).read()
# Strip /* ... */, // ..., and "..." string literals so only C code tokens remain
code = re.sub(r'/\*.*?\*/', ' ', src, flags=re.S)
code = re.sub(r'//[^\n]*', ' ', code)
code = re.sub(r'"(?:\\.|[^"\\])*"', '""', code)
hits = []
for lineno, line in enumerate(code.splitlines(), 1):
    for m in re.finditer(r'\b(float|double|_Float\d+|math\.h|sin|cos|tan|sqrt|atan|acos|asin|pow|log|exp|fabs|ceil|floor)\b', line):
        hits.append(f"line {lineno}: {m.group(0)}")
if hits:
    print("FAIL: floating-point or libm token in C code:", hits)
    sys.exit(1)
PY
if nm -u certify_cw5_x12 | grep -Ei '(_sin|_cos|_tan|_sqrt|_atan|_acos|_pow|_log|_exp|___.*df|___.*sf|___.*tf)'; then
    echo "FAIL: FP/libm symbol found in certify_cw5_x12 binary!"
    exit 1
fi
echo "  AUDIT OK: certify_cw5_x12.c + binary (0 float/double/math.h code tokens, 0 FP/libm symbols)"

echo ""
echo "=== 2. Mutation Test 1: Corrupted PI_LO must abort verify_constants() ==="
sed 's/#define PI_LO      3373259426ULL/#define PI_LO      3380000000ULL/' certify_cw5_x12.c > "$TMPDIR_MUT/mut1.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut1.c" -o "$TMPDIR_MUT/mut1"
if "$TMPDIR_MUT/mut1" > /dev/null 2>&1; then
    echo "FAIL: Mutation 1 (corrupted PI_LO) unexpectedly passed!"
    exit 1
fi
echo "  MUTATION 1 OK: corrupted PI_LO rejected (non-zero exit)"

echo ""
echo "=== 3. Mutation Test 2: Corrupted SQRT5_LO must abort verify_constants() ==="
sed 's/#define SQRT5_LO   2400959708ULL/#define SQRT5_LO   2400959750ULL/' certify_cw5_x12.c > "$TMPDIR_MUT/mut2.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut2.c" -o "$TMPDIR_MUT/mut2"
if "$TMPDIR_MUT/mut2" > /dev/null 2>&1; then
    echo "FAIL: Mutation 2 (corrupted SQRT5_LO) unexpectedly passed!"
    exit 1
fi
echo "  MUTATION 2 OK: corrupted SQRT5_LO rejected (non-zero exit)"

echo ""
echo "=== 4. Mutation Test 3: Bad D_7d height z_1 = 3/5 (s_0 < 3/8) must FAIL Stage 1 ==="
sed -e 's/#define Z1_NUM  19ULL/#define Z1_NUM  24ULL/' \
    -e 's/#define R1_SQ_NUM 1239ULL/#define R1_SQ_NUM 1024ULL/' \
    -e 's/#define R1_LO       944877552ULL/#define R1_LO       858993459ULL/' \
    -e 's/#define R1_HI       944877553ULL/#define R1_HI       858993460ULL/' \
    certify_cw5_x12.c > "$TMPDIR_MUT/mut3.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut3.c" -o "$TMPDIR_MUT/mut3"
if "$TMPDIR_MUT/mut3" > /dev/null 2>"$TMPDIR_MUT/mut3.err"; then
    echo "FAIL: Mutation 3 (z_1 = 24/40 = 0.6 with s_0 < 3/8) unexpectedly passed!"
    exit 1
fi
grep -q "s_0_lb failed to exceed 3/8" "$TMPDIR_MUT/mut3.err" || { echo "FAIL: mut3 failed at unexpected stage:"; cat "$TMPDIR_MUT/mut3.err"; exit 1; }
echo "  MUTATION 3 OK: suboptimal z_1 = 3/5 (s_0 < 3/8) rejected at Stage 1 ($(cat "$TMPDIR_MUT/mut3.err"))"

echo ""
echo "=== 5. Mutation Test 4: Weaker S^1 factor (hexagon c_2^2 = 3/4 instead of octagon) must FAIL ==="
sed -e 's/uint64_t c2_sq_lo = (2 \* Q_ONE + SQRT2_LO) \/ 4;/uint64_t c2_sq_lo = (3 * Q_ONE) \/ 4;/' \
    -e 's/uint64_t c2_sq_hi = (2 \* Q_ONE + SQRT2_HI + 3) \/ 4;/uint64_t c2_sq_hi = (3 * Q_ONE) \/ 4;/' \
    -e 's/if (lhs_lo > SQRT2_HI \/ 2 + 1 || lhs_hi < SQRT2_LO \/ 2)/(void)lhs_lo; (void)lhs_hi; if (0)/' \
    -e 's/if (ac_at_c2 > (PI_HI + 7) \/ 8)/(void)ac_at_c2; if (0)/' \
    certify_cw5_x12.c > "$TMPDIR_MUT/mut4.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut4.c" -o "$TMPDIR_MUT/mut4"
if "$TMPDIR_MUT/mut4" > /dev/null 2>"$TMPDIR_MUT/mut4.err"; then
    echo "FAIL: Mutation 4 (11-line D_7d + hexagon config) unexpectedly passed!"
    exit 1
fi
grep -q "s_0_lb failed to exceed 3/8" "$TMPDIR_MUT/mut4.err" || { echo "FAIL: mut4 failed at unexpected stage:"; cat "$TMPDIR_MUT/mut4.err"; exit 1; }
echo "  MUTATION 4 OK: weaker 11-line (D_7d + hexagon) config rejected at Stage 1 ($(cat "$TMPDIR_MUT/mut4.err"))"

echo ""
echo "=== 6. Mutation Test 5: Dividing V_CB budget by 15 must FAIL Stage 2A one-shot ==="
sed 's/return res_q60;/return res_q60 \/ 15;/' certify_cw5_x12.c > "$TMPDIR_MUT/mut5.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut5.c" -o "$TMPDIR_MUT/mut5"
if "$TMPDIR_MUT/mut5" > /dev/null 2>"$TMPDIR_MUT/mut5.err"; then
    echo "FAIL: Mutation 5 (V_CB / 15) unexpectedly passed!"
    exit 1
fi
grep -q "Stage 2A" "$TMPDIR_MUT/mut5.err" || { echo "FAIL: mut5 failed at unexpected stage:"; cat "$TMPDIR_MUT/mut5.err"; exit 1; }
echo "  MUTATION 5 OK: V_CB / 15 correctly rejected in Stage 2A ($(cat "$TMPDIR_MUT/mut5.err"))"

echo ""
echo "=== 7. Mutation Test 6: Dividing V_CB budget by 20 must FAIL Stage 2B 16-band check ==="
sed -e 's/if (P_oneshot >= V_oneshot)/if (0)/' \
    -e 's/return res_q60;/return res_q60 \/ 20;/' \
    certify_cw5_x12.c > "$TMPDIR_MUT/mut6.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut6.c" -o "$TMPDIR_MUT/mut6"
if "$TMPDIR_MUT/mut6" > /dev/null 2>"$TMPDIR_MUT/mut6.err"; then
    echo "FAIL: Mutation 6 (V_CB / 20) unexpectedly passed Stage 2B!"
    exit 1
fi
grep -q "Stage 2B" "$TMPDIR_MUT/mut6.err" || { echo "FAIL: mut6 failed at unexpected stage:"; cat "$TMPDIR_MUT/mut6.err"; exit 1; }
echo "  MUTATION 6 OK: V_CB / 20 correctly rejected in Stage 2B ($(cat "$TMPDIR_MUT/mut6.err"))"

echo ""
echo "ALL ZERO-FLOAT AUDITS AND 6/6 ADVERSARIAL MUTATION TESTS PASSED!"
