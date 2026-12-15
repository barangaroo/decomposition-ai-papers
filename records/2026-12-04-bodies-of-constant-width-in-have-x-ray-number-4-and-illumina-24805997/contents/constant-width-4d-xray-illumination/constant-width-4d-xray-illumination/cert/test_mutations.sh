#!/usr/bin/env bash
# test_mutations.sh — Zero-float/zero-libm audit + non-vacuity mutation tests for
# certify_thin.c, certify_slab.c, and certify_sep2.c.
# Every mutation MUST cause a non-zero exit code (verifying that PASS is non-vacuous).
set -euo pipefail

cd "$(dirname "$0")"
TMPDIR_MUT="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_MUT"' EXIT

echo "=== 1. Zero-float / Zero-libm Source & Binary Symbol Audit ==="
for src in certify_thin.c certify_slab.c certify_sep2.c; do
    if grep -En '\b(float|double|math\.h|sin|cos|tan|sqrt|atan|acos)\b' "$src" | grep -Ev '^[0-9]+:[[:space:]]*(\*|//|/\*)' | grep -Ev 'qsqrt|isqrt|atan_|acos_|SQRT3' ; then
        echo "FAIL: floating-point or libm token found in $src!"
        exit 1
    fi
    bin="${src%.c}"
    if nm -u "$bin" | grep -Ei '(_sin|_cos|_tan|_sqrt|_atan|_acos|_pow|_log|_exp|___.*df|___.*sf|___.*tf)'; then
        echo "FAIL: FP/libm symbol found in $bin!"
        exit 1
    fi
    echo "  AUDIT OK: $src + $bin (0 float/double/math.h tokens, 0 FP/libm symbols)"
done

echo ""
echo "=== 2. Mutation Test A: certify_thin.c (corrupted h0 = 20/1000 must FAIL) ==="
sed 's/int h0_num = 4, h0_den = 1000;/int h0_num = 20, h0_den = 1000;/' certify_thin.c > "$TMPDIR_MUT/mut_thin.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut_thin.c" -o "$TMPDIR_MUT/mut_thin"
if "$TMPDIR_MUT/mut_thin" > /dev/null 2>&1; then
    echo "FAIL: mutated certify_thin unexpectedly passed!"
    exit 1
else
    echo "  MUTATION A OK: corrupted h0=20/1000 correctly rejected (non-zero exit)"
fi

echo ""
echo "=== 3. Mutation Test B: certify_thin.c (corrupted PI_LO must abort startup check) ==="
sed 's/#define PI_LO    3373259426LL/#define PI_LO    3380000000LL/' certify_thin.c > "$TMPDIR_MUT/mut_pi.c"
clang -O3 -Wall -Wextra -Werror "$TMPDIR_MUT/mut_pi.c" -o "$TMPDIR_MUT/mut_pi"
if "$TMPDIR_MUT/mut_pi" > /dev/null 2>&1; then
    echo "FAIL: corrupted PI_LO unexpectedly passed!"
    exit 1
else
    echo "  MUTATION B OK: corrupted PI_LO correctly aborted in verify_constants()"
fi

echo ""
echo "=== 4. Mutation Test C: certify_slab.c (corrupted c_slab budget / 100 must FAIL) ==="
sed 's/return qdiv_lo(num_lo, den_hi);/return qdiv_lo(num_lo, den_hi) \/ 100;/' certify_slab.c > "$TMPDIR_MUT/mut_slab.c"
# Restrict to a single fast band [295/1000, 305/1000] so the mutation test finishes fast
python3 - "$TMPDIR_MUT/mut_slab.c" <<'PY'
import sys, re
p = sys.argv[1]
s = open(p).read()
s = re.sub(r'SlabBandJob jobs\[\] = \{.*?\};',
           'SlabBandJob jobs[] = { {295, 1000, 305, 1000, 3502, 0, 0, 0, 0} };',
           s, flags=re.S)
open(p, 'w').write(s)
PY
clang -O3 -Wall -Wextra -Werror -pthread "$TMPDIR_MUT/mut_slab.c" -o "$TMPDIR_MUT/mut_slab"
if "$TMPDIR_MUT/mut_slab" > /dev/null 2>&1; then
    echo "FAIL: mutated certify_slab unexpectedly passed!"
    exit 1
else
    echo "  MUTATION C OK: corrupted c_slab budget (/100) correctly rejected (non-zero exit)"
fi

echo ""
echo "=== 5. Mutation Test D: certify_sep2.c (corrupted Vlb4 budget on [373/1000, 375/1000] must FAIL) ==="
python3 - certify_sep2.c "$TMPDIR_MUT/mut_sep2.c" <<'PY'
import sys, re
src = open(sys.argv[1]).read()
src = src.replace('return qdiv_lo(num_lo, den_hi);\n}\n\nstatic int64_t coeff_slab_lo',
                  'return qdiv_lo(num_lo, den_hi) / 2;\n}\n\nstatic int64_t coeff_slab_lo')
src = re.sub(r'/\* PASS_SETUP_START \*/.*?/\* PASS_SETUP_END \*/',
             'g_nbands = 0; add_band(373, 1000, 375, 1000, 1, 2, 0); check_contiguous(0, 0);\n    if (!run_pass(6, 5000, "mut")) all_ok = 0;',
             src, flags=re.S)
open(sys.argv[2], 'w').write(src)
PY
clang -O3 -Wall -Wextra -Werror -pthread "$TMPDIR_MUT/mut_sep2.c" -o "$TMPDIR_MUT/mut_sep2"
if "$TMPDIR_MUT/mut_sep2" > /dev/null 2>&1; then
    echo "FAIL: mutated certify_sep2 unexpectedly passed!"
    exit 1
else
    echo "  MUTATION D OK: halved Vlb4 budget correctly rejected (non-zero exit)"
fi

echo ""
echo "ALL ZERO-FLOAT AUDITS AND 4/4 MUTATION TESTS PASSED!"
