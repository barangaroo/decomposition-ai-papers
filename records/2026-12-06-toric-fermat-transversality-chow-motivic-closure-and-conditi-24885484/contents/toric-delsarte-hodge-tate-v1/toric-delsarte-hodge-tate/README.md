# Toric–Fermat transversality, Chow-motivic closure, and conditional Hodge/Tate/standard conjectures for smooth toric–Delsarte hypersurfaces

Preprint, not peer reviewed. Text and code were produced with substantial help from AI systems; the author directed the work.

- `paper/` – paper (Markdown source and PDF). Theorems 1–3 are proved in prose; Theorem 4 is conditional on the Rational Hodge Conjecture for CM abelian varieties (OpenAI preprint, Oct 2026) and Milne's theorems, cited as in that preprint.
- `lean/ToricFermatBridge.lean` – Lean 4.36.0, core Lean only: the linear-algebraic Jacobian obstruction, Delsarte identities, and an abstract induction wrapper. Toric geometry, Chow motives and Theorem 4 are not formalised. Run `lean ToricFermatBridge.lean` (expected: exit 0, axioms listed in `logs/lean_axioms.log`).
- `verify/verify_toric_delsarte.py` – exact integer/SymPy checks (smoothness over Q and supersingular F_p, exponents, pullback identity, explicit Goward principalisations of three Delsarte fans). Run `python3 verify_toric_delsarte.py` (needs sympy; ~2 s). Output: `logs/verify.log`.
- `REFEREE.md` – referee report and the changes it caused.

The verifier does not check Theorems 2–4; those rest on the cited literature and the prose proofs.
License: CC BY 4.0.
