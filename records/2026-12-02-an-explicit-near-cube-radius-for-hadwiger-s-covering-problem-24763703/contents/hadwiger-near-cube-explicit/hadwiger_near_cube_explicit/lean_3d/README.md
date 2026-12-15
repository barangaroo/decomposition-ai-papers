# Hadwiger's Covering Conjecture in 3D — Lean 4 Formalization

## Build & Verify
```bash
lake exe cache get
lake build Challenge ChallengeAudit Solution
python3 scripts/check_clean.py .
lake env comparator config.json
```

## Layout & Config
- Compiled artifacts land in `.lake/build/lib/lean/` (git-ignored).
- `Challenge.lean` (read-only): 18-line standalone theorem statement (`hadwiger_covering_3d`, zero custom definitions).
- `ChallengeAudit.lean`: machine-checked equivalence to non-uniform ratios, `Pointwise` notation, `Fin 3 → ℝ`, and sharpness (`[0, 1]³` cannot be covered by 7 smaller homothets).
- `Solution.lean` & `Solution/`: full zero-`sorry` Lean 4 (`v4.33.1` + stock Mathlib `v4.33.1`) formalization of `hadwiger_3d.tex` (`13,725` total / `12,488` non-comment lines across `34` files).
- `config.json`: `comparator` configuration (`Challenge` vs `Solution`, theorem `hadwiger_covering_3d`, permitted axioms `propext`, `Quot.sound`, `Classical.choice`).
