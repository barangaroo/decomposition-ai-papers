#!/usr/bin/env bash
# Turnkey independent kernel verification + Corollary 1.2 PR check for openai/math (Family 379).
# Recommended host: Ubuntu 22.04/24.04 x86_64 with >= 64 GB RAM and >= 100 GB free disk.
set -euo pipefail

KIT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK_DIR="${WORK_DIR:-$HOME/verify-openai-math}"
REPORT="$WORK_DIR/VERIFICATION_REPORT.md"

echo "=== [1/7] System & mmap tuning (per openai/math lean/README.md) ==="
if [[ "$(uname -s)" == "Linux" ]]; then
  if [[ -w /proc/sys/vm/max_map_count ]] || command -v sudo >/dev/null 2>&1; then
    sudo sysctl -w vm.max_map_count=2097152 || true
  fi
  export GLIBC_TUNABLES="glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1"
fi

echo "=== [2/7] Install elan / Lean 4 toolchain (leanprover/lean4:v4.34.1) ==="
if ! command -v elan >/dev/null 2>&1; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi
elan toolchain install leanprover/lean4:v4.34.1

echo "=== [3/7] Clone openai/math ==="
mkdir -p "$WORK_DIR"
PINNED_SHA="${PINNED_SHA:-3344da59991ed94f9ba711217b29c1d760badfa6}"
if [[ ! -d "$WORK_DIR/math/.git" ]]; then
  git clone --depth 1 https://github.com/openai/math.git "$WORK_DIR/math"
fi
cd "$WORK_DIR/math"
git fetch --depth 1 origin "$PINNED_SHA" && git checkout --quiet "$PINNED_SHA"
COMMIT_SHA="$(git rev-parse HEAD)"
echo "Auditing commit: $COMMIT_SHA"

echo "=== [4/7] Fetch Mathlib cache & build targeted MatrixExponent modules ==="
cd "$WORK_DIR/math/lean"
lake exe cache get

# Compile ONLY the MatrixExponent + SpectralBooks.ExactExponent slice (not the entire 700-paper repo)
lake build OAI.LinearAlgebra.SpectralBooks.ExactExponent
lake build ComparatorChallenges.MatrixExponent

echo "=== [5/7] Run Comparator (and optional nanoda) on MatrixExponent.json ==="
if command -v comparator >/dev/null 2>&1; then
  lake env comparator ComparatorChallenges/MatrixExponent.json | tee "$WORK_DIR/comparator_stock.log"
  # Also test with independent minimal kernel checker nanoda enabled
  python3 -c '
import json
cfg = json.load(open("ComparatorChallenges/MatrixExponent.json"))
cfg["enable_nanoda"] = True
json.dump(cfg, open("ComparatorChallenges/MatrixExponent_nanoda.json", "w"), indent=2)
'
  lake env comparator ComparatorChallenges/MatrixExponent_nanoda.json | tee "$WORK_DIR/comparator_nanoda.log" || true
else
  echo "WARNING: comparator not on PATH. Install from https://github.com/leanprover/comparator"
fi

echo "=== [6/7] Print axioms directly via Lean kernel ==="
cat <<'EOF' > "$WORK_DIR/check_axioms.lean"
import OAI.LinearAlgebra.SpectralBooks.ExactExponent
#print axioms OAI.LinearAlgebra.SpectralBooks.square_exponent
#print axioms OAI.LinearAlgebra.SpectralBooks.dual_exponent
#print axioms OAI.LinearAlgebra.SpectralBooks.rectangular_exponent
EOF
lake env lean "$WORK_DIR/check_axioms.lean" | tee "$WORK_DIR/axioms_stock.log"

echo "=== [7/7] Drop in the Corollary 1.2 modules and verify ==="
for m in MultiplicationGateBound NonscalarGateBound RectangularGateBound; do
  cp "$KIT_DIR/lean/$m.lean" "$WORK_DIR/math/lean/OAI/LinearAlgebra/SpectralBooks/$m.lean"
done
cp "$KIT_DIR/lean/ComparatorChallenges/NonscalarGateBound.lean" \
   "$KIT_DIR/lean/ComparatorChallenges/NonscalarGateBound.json" \
   "$WORK_DIR/math/lean/ComparatorChallenges/"
lake build OAI.LinearAlgebra.SpectralBooks.RectangularGateBound ComparatorChallenges.NonscalarGateBound
cat <<'EOF' > "$WORK_DIR/check_axioms_cor12.lean"
import OAI.LinearAlgebra.SpectralBooks.RectangularGateBound
#print axioms OAI.LinearAlgebra.SpectralBooks.rpow_nine_fourths_le_tensorRank
#print axioms OAI.LinearAlgebra.SpectralBooks.productQuotientCount_ceil_lower
#print axioms OAI.LinearAlgebra.SpectralBooks.algebraicClosure_rank_le_twice_nonscalarCount
#print axioms OAI.LinearAlgebra.SpectralBooks.nonscalarCount_ceil_lower
#print axioms OAI.LinearAlgebra.SpectralBooks.nonscalarCount_benchmark_ceil_lower
#print axioms OAI.LinearAlgebra.SpectralBooks.nonscalarCount_volume_ceil_lower
EOF
if command -v comparator >/dev/null 2>&1; then
  lake env comparator ComparatorChallenges/NonscalarGateBound.json | tee "$WORK_DIR/comparator_cor12.log"
  python3 -c '
import json
cfg = json.load(open("ComparatorChallenges/NonscalarGateBound.json"))
cfg["enable_nanoda"] = True
json.dump(cfg, open("ComparatorChallenges/NonscalarGateBound_nanoda.json", "w"), indent=2)
'
  lake env comparator ComparatorChallenges/NonscalarGateBound_nanoda.json | tee "$WORK_DIR/comparator_cor12_nanoda.log"
fi
lake env lean "$WORK_DIR/check_axioms_cor12.lean" | tee "$WORK_DIR/axioms_cor12.log"

cat <<EOF > "$REPORT"
# Independent Verification Report: openai/math Matrix Multiplication Exponent (9/4)

- **Date (UTC):** $(date -u +"%Y-%m-%dT%H:%M:%SZ")
- **Repository Commit:** \`$COMMIT_SHA\`
- **Toolchain:** \`$(cat "$WORK_DIR/math/lean/lean-toolchain")\`

## Axioms (Stock Theorems)
\`\`\`
$(cat "$WORK_DIR/axioms_stock.log")
\`\`\`

## Axioms (New Corollary 1.2 Nonscalar Gate Formalization)
\`\`\`
$(cat "$WORK_DIR/axioms_cor12.log")
\`\`\`
EOF

echo "DONE! Verification report written to $REPORT"
