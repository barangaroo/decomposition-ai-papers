# Self-check: geo4_kg4_h4 (WRITING_STANDARD.md)

Date: 2026-12-06 (Round-1, Round-2 referee revisions applied; Round-3 sign-off PUBLISHABLE).

## Gates
- [x] `claim_check.py` on `PROOF.md`: `0 BANNED`, `4 REVIEW` (all 4 justified below).
- [x] `cite_check.py` on `PROOF.md`: `15 arXiv IDs, 13 DOIs`, `0 NOT FOUND, 0 UNCHECKED`; every printed title verified verbatim against the reference list.
- [x] Independent referee report saved as `REFEREE.md` (verdict: `PUBLISHABLE WITH CHANGES`).
- [x] Every referee change applied in full (see Round-1 revision log below).
- [x] Round-2 independent referee report saved as `REFEREE_ROUND2.md` (verdict: `PUBLISHABLE WITH CHANGES` — two text-only typos remaining; both applied below).
- [x] Round-3 independent referee sign-off saved in `REFEREE.md` (verdict: `PUBLISHABLE`).
- [x] Packaging (2026-12-06): paper typeset from the referee-approved text (title shortened, nothing added to the claims; "clean-room" reworded to "independently written"; internal listing name replaced by a neutral description); archive unzipped into a fresh folder and every verifier rerun there; logs in `logs/`.

## Round-1 Referee Revision Log (all 5 Required Changes from `REFEREE.md`)
1. **Verifier positivity & hardening + expanded tamper suite:**
   - Added strict `v0 > 0`, `eta > 0`, `nu2 in (0, 1]`, `v_cert > 0`, `kg4 > 0` assertions to all three verifiers (`verifiers/verify_kg4_c99.c`, `verifiers/verify_kg4_arb.py` including Arb lower-endpoint positivity, and `verifiers/verify_kg4_mpmath.py`).
   - Hardened `verifiers/verify_kg4_mpmath.py` with strict `+`/`-` character validation (`parse_pm_strategy`), exact $H_4$ Cartan Gram matrix + reflection involution + orthoscheme ray assertions, orbit norm invariance check, and BSP non-empty-child assertions.
   - Hardened `verifiers/verify_kg4_arb.py` with `len(all_verts_set) == 2*m`, `len(pair_map) == 2*m`, and exact `set(pair_map.keys()) == all_verts_set` checks.
   - Added `--mutate negate_v0` (negating $v_0$ while flipping all $A$-strategy signs so $\|X - v_0 P\|_2$ stays tiny) to all three verifiers, plus `--mutate corrupt_strat_char` and BSP mutations to `verify_kg4_mpmath.py`; verified both built-in `--mutate negate_v0` (17 mutations total in `verifiers/run_all_verifications.sh`) and an actual on-disk negated-$v_0$ + flipped-$A$ certificate are rejected with nonzero exit across C99, Arb, and `mpmath`.
2. **Removed unsourced/false attributions (`PROOF.md` §1):**
   - Removed false attributions of $a_4 = 1$, $\beta(4 \mapsto 1) = 2/\pi$, and $K_G(4 \mapsto 3) \le 1.180435$ to Briët, de Oliveira Filho, and Vallentin (`arXiv:1011.1754v2`, §5 / Theorem 5.2); cited `1011.1754v2` §5 only for surveying Krivine's finite-rank bounds $K_G(2) = \sqrt{2}$, $K_G(3) \le 1.517$, and $K_G(4) \le \pi/2$, and dropped the unverified `1.180435` numerical evaluation.
   - Removed the false claim that Márton et al. (`arXiv:2611.22893v1`, §1) confirm Krivine's $\pi/2$ as unbeaten for $K_G(4)$; cited only Bene and Vértesi (`arXiv:2609.35399v1`, Table 1) for listing Krivine's $1.570796$.
3. **Prior-art & citation accuracy (`PROOF.md` Abstract, §1, §2, §5, References):**
   - Added Porto et al. (2026, unpublished, $K_G(3) \le 1.44705$, as cited in `arXiv:2611.22893v1` §1) alongside the published $K_G(3)$ progression.
   - Distinguished the exact lower bound $K_G(4) \ge 1.48579$ (`arXiv:2409.03739v4`, Table 2b) from the exact-denominator, numerical-numerator lower bound $K_G(4) \ge 1.486092$ (`arXiv:2611.22893v1`, §4.1, Table 4), and computed the fully certified interval width using the exact lower bound (`[1.485790, 1.538397]`, width `0.052607`).
   - Fixed author order everywhere to **Márton, Bene, Diviánszky, and Vértesi**.
   - Distinguished `1.4996*` (Table 1) from `1.49956` (Table 2a) of `arXiv:2409.03739v4`.
   - Added version `v1` to `arXiv:quant-ph/0606138v1`.
4. **Table, prose, and indexing fixes (`PROOF.md` Abstract, §2, §3.1):**
   - Updated `H4_m1920` to outward-rounded Arb `1.549229497804`, Arb residual `2.0354 \times 10^{-5}`, and exact rational $v_0 = 0.6590323545$ (and updated `H4_m2520` to exact rational $v_0 = 0.6590059359$ and Arb residual `5.9776 \times 10^{-7}`).
   - Split Section 2 into Table 1 (only the 3 BSP-certified polytopes `H4_m1920`, `H4_m2520`, `H4_m3240` with complete files in `certs/`) and Table 2 (uncertified solver-level calibration/preliminary runs `V120`, `V600`, `H4_m720`, dropping the unbacked `BSP leaves = 2` entry).
   - Removed the inaccurate word "nested" (`H4_m2520` uses $w_0 + 3w_3$, not $w_0 + 2w_3$) and dropped "zero-float".
   - Unified simple-root and orthoscheme-ray indexing to $(2r_{j+1}) \cdot w_i = 0$ ($j \ne i$) and $(2r_{i+1}) \cdot w_i > 0$ ($i, j \in \{0, 1, 2, 3\}$).
5. **Lean 4 docstrings/proofs & path portability:**
   - Strengthened `cone_split_pos` in `lean/GrothendieckKG4.lean` to prove the boundary $S_p = 0$ case unconditionally, added and proved `cone_split_neg` (with $S_m = 0$), and fixed the header/theorem docstrings (`linear_cube_le_signs` instead of nonexistent `bilinear_cube_le_signs`). All 10 theorems compile cleanly in Lean 4.36 (`1.74 s`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).
   - Stripped all local user paths and other local paths from `PROOF.md`, `SELF_CHECK.md`, and `verifiers/run_all_verifications.sh`.

## Round-2 Referee Revision Log (both text-only fixes from `REFEREE_ROUND2.md`)
1. Corrected `arXiv:2611.22893v1` table reference from `Table 2` to **`Table 4`** (`\label{Grothendieck_table}`) in `PROOF.md:29` and `SELF_CHECK.md`.
2. Corrected `H4_m1920` reciprocal in `PROOF.md:48` from `1.51737618` to **`1.51737619`** ($1 / 0.6590323545 = 1.5173761852\dots$).

## Key values and scope match their source (§3, §4, §9)
- Title = Theorem 1 ($K_G(4) \le 1.538396970814$, computer-assisted, Lean 4 structural proofs); nothing stronger. Lean 4.36 file (`lean/GrothendieckKG4.lean`) proves 10 algebraic/structural lemmas over $\mathbb{Q}$ (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`); prose/cited steps (finite-group chamber folding, Cauchy–Schwarz on $S^3$, orbit averaging in $\mathcal{L}_m$, Designolle et al. Lemma 1) are explicitly separated in Section 5.
- Every headline and Table 1 number copied verbatim from hardened verifier outputs (`verify_kg4_arb.py`, `verify_kg4_c99`, `verify_kg4_mpmath.py`):
  - `H4_m1920`: $m = 1{,}920$, $D = 383$, $5$ BSP leaves, $K = 382$, $v_0 = 6590323545/10^{10}$, Arb $\eta \ge 0.989676305881$, $\eta^2 \ge 0.979459190424$, $\|X - v_0 P\|_2 \le 2.0354 \times 10^{-5}$, $K_G(4) \le 1.549229497804$.
  - `H4_m2520`: $m = 2{,}520$, $D = 635$, $6$ BSP leaves, $K = 634$, $v_0 = 6590059359/10^{10}$, Arb $\eta \ge 0.992488142100$, $\eta^2 \ge 0.985032712210$, $\|X - v_0 P\|_2 \le 5.9776 \times 10^{-7}$, $K_G(4) \le 1.540494952999$.
  - `H4_m3240`: $m = 3{,}240$, $D = 1{,}048$, $6$ BSP leaves (depth $3$), `147,720` zero inconsistent entries, $K = 1{,}048$, $v_0 = 6590080443/10^{10}$, Arb outward-rounded $\eta \ge 0.993162778209$, $\eta^2 \ge 0.986372304021$, $\|X - v_0 P\|_2 \le 3.1515 \times 10^{-9}$, $\nu_2 \ge 0.999999996848$, $v_{\mathrm{cert}} \ge 0.650027280976$, $K_G(4) \le 1.538396970814$.
  - Standalone C99 `__int128` (`H4_m3240`): $\eta \ge 0.993162778209$, $\|X - v_0 P\|_2 \le 3.4316 \times 10^{-9}$, $K_G(4) \le 1.538396971248$.
  - Independent 55-digit `mpmath` + `Fraction` (`H4_m3240`): $\eta \ge 0.99316277820976$, $\|X - v_0 P\|_2 \le 3.15152 \times 10^{-9}$, $K_G(4) \le 1.5383969708136$.
- Uncertified solver runs (`V120`, `V600`, `H4_m720`) are separated into Table 2; the exploratory $v_{\mathrm{poly}}(\mathrm{H4\_m2520}) \approx 0.6595$ remark is explicitly labelled "Computational observation (not a proof)".

## Citations (§7) and prior work (§8)
- Every identifier checked online on `2026-12-06` via `cite_check.py`: `15 arXiv IDs` and `13 DOIs`, all `OK`, `0 NOT FOUND`, `0 UNCHECKED`.
- Numbered statements read directly in versioned primary LaTeX sources:
  - Briët, de Oliveira Filho, and Vallentin (`arXiv:1011.1754v2`, §5).
  - Designolle et al. (`arXiv:2302.04721v4`, Lemma 1, Appendix D and §E.2).
  - Designolle, Vértesi, and Pokutta (`arXiv:2409.03739v4`, Proposition 1, Tables 1, 2a, 2b, 3).
  - Bene and Vértesi (`arXiv:2609.35399v1`, Table 1).
  - Márton, Bene, Diviánszky, and Vértesi (`arXiv:2611.22893v1`, §1 and §4.1, Table 4).
  - Unread classical primary sources explicitly listed in Section 5.
- Strongest published baselines verified on `2026-12-06`: upper bound $K_G(4) \le \pi/2 \approx 1.570796326795$ (Krivine 1979; listed in `2609.35399v1` Table 1); exact lower bound $K_G(4) \ge 1.48579$ (`2409.03739v4` Table 2b) and exact-denominator, numerical-numerator lower bound $K_G(4) \ge 1.486092$ (`2611.22893v1` §4.1, Table 4).

## Verifiers (§10)
- Every check asserts and fails with nonzero exit code on violation; zero cached verdicts or scalar bounds (`eta`, `eta2`, `err`, `nu2`, `v_cert`, `kg4_cert`) are trusted or read by any verifier.
- Mutation suite: 17 adversarial tamper tests across all three verifiers (6 C99, 7 Arb, 4 `mpmath`), including `negate_v0` (negating $v_0$ and flipping all $A$-strategy signs) on all three verifiers and invalid strategy-character injection on `mpmath`; all verified to exit nonzero.

## claim_check REVIEW hits (`PROOF.md`)
- `PROOF.md:108` — numbered statement of another work (`Lemma 1` of Designolle et al., `arXiv:2302.04721v4`, Appendix D and §E.2): version given and read in full primary LaTeX source.
- `PROOF.md:110` — numbered statement of another work (`Proposition 1` of Designolle, Vértesi, and Pokutta, `arXiv:2409.03739v4`): version given and read in full primary LaTeX source.
- `PROOF.md:146` — numbered statement of another work (`Lemma 1` of Designolle et al., `arXiv:2302.04721v4`, Appendix D / §E.2): same verified citation in Scope section.
- `PROOF.md:171` — word `new` occurs solely inside the verbatim published title of Ref. 11 (*Improved local models and new Bell inequalities via Frank–Wolfe algorithms*).

## Not done / open (also in `PROOF.md` §5)
- Finite-group chamber folding (Step 1), Cauchy–Schwarz on $S^3$, orbit-averaging preservation of $\mathcal{L}_m$, and Lemma 1 of Designolle et al. (`2302.04721v4`) remain prose/cited rather than Lean-formalized.
- OpenAlex REST API returned HTTP 429 and Zenodo REST API timed out on `2026-12-06`; prior-work coverage relied on arXiv API, a local listing of recent arXiv submissions, `site:zenodo.org` web search, and direct inspection of primary TeX for `2609.35399v1` and `2611.22893v1`.

## Packaging record (2026-12-06)
- Archive `geo4-kg4-h4-v1.zip` built, unzipped into a fresh folder, and `bash verifiers/run_all_verifications.sh certs/cert_H4_m3240_v0.6590_LP.npz` rerun there (python-flint 0.9.0, mpmath, NumPy in a fresh virtual environment; Lean 4.36.0; Apple M5 Max). Exit 0 in 3 min 12.5 s. Results: Lean 10/10 theorems with axioms `[propext, Classical.choice, Quot.sound]`; C99 `1.538396971248`; Arb `1.538396970814`; mpmath `1.5383969708136`; 17 of 17 mutations rejected. The log in `logs/run_all_verifications.log` is from the archive without `logs/` and without the final PDF; `lean/`, `verifiers/`, `certs/` and `src/` are byte-identical to the shipped archive (checked with `diff -r`).
- The Lean, C99, Arb and mpmath timings in the paper were measured in this run (Lean and C99 re-timed separately on the same unzipped files).
- Packaging text changes only: shorter title, reserved DOI and status line added, one internal listing name replaced by a neutral description, "clean-room" reworded to "independently written", paper timings updated, Table 1 column widths set for the PDF. Source comments and printed banners in the verifier files still say "clean-room"; they were left unchanged so that the code stays identical to what the referee reran.
- `claim_check.py` on paper, description, README and metadata: 0 BANNED. REVIEW hits: paper lines 108, 110, 146 and README line 27 and description (Lemma 1 of arXiv:2302.04721v4, Proposition 1 and Tables of arXiv:2409.03739v4): statements read in the versioned arXiv LaTeX sources, version given. Paper line 171 and the description: the word "new" occurs only in the verbatim title of reference 11, and the description's search statement is dated and lists sources. Metadata title: Unicode math in the title is the owner rule; the description uses LaTeX.
- `cite_check.py`: 15 arXiv ids and 14 DOIs, 0 UNCHECKED. The single NOT FOUND is the reserved DOI of this record itself (10.5281/zenodo.24889147), which exists on doi.org only after publication; with that string removed the result is 0 NOT FOUND, 0 UNCHECKED.
