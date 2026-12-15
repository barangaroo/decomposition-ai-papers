# Independent referee reports for `geo4-kg4-h4`

Three rounds, each by a separate agent given the files. Verdicts: round 1 PUBLISHABLE WITH CHANGES, round 2 PUBLISHABLE WITH CHANGES, round 3 PUBLISHABLE.

---

## Round 1

# Independent Referee Report: `geo4_kg4_h4` ($K_G(4) \le 1.538396970814$)

**Verdict: PUBLISHABLE WITH CHANGES**

The headline bound $K_G(4) \le 1.538396970814$ is mathematically sound and independently verified in scratch replays (including direct 14,400-element $H_4$ averaging matching $v_0 P_{ij}$ to $10^{-16}$, plus facet-normal/100k-$S^3$ checks of all 6 BSP leaves). Before release, concrete citation misrepresentations, a verifier assertion gap, table/rounding errors, and Lean docstring mismatches must be fixed.

## Issues (`file:line`)

1. **Missing positivity assert in verifiers (`verify_kg4_c99.c:518,757`, `verify_kg4_arb.py:507,540`, `verify_kg4_mpmath.py:165,341`):** None asserts `v0 > 0` (`v_cert > 0`). Negating `V0` and flipping all `A` signs exits `0`, certifying `K_G(4) <= -1.538396971248` (C99) and `<= -1.549229611500` (Arb on `m1920`). Also `verify_kg4_mpmath.py:176-177` silently maps non-`+` chars to `-1` and skips Cartan/non-empty-child checks; `verify_kg4_arb.py:395-398` omits `len(all_verts_set)==2*m` and `len(pair_map)==2*m`.
2. **Unsourced/false attributions (`PROOF.md:29`):**
   - Attributes $a_4=1$, $\beta(4\mapsto 1)=2/\pi$, and $K_G(4\mapsto 3)\le 1.180435$ to Briët–de Oliveira Filho–Vallentin (`arXiv:1011.1754v2`, §5 / Thm. 5.2). Neither `1011.1754v2` nor the ToC 2014 PDF contains these (`1.180435` is an undisclosed numerical evaluation of Thm. 5.2).
   - Claims Márton et al. (`arXiv:2611.22893v1`, §1) confirm Krivine's $\pi/2$ as unbeaten for $K_G(4)$; §1 never mentions $\pi/2$ or any $K_G(4)$ upper bound.
3. **Prior-art & citation defects (`PROOF.md:11,25,29,53,142,159`):**
   - `PROOF.md:25` omits the tighter unpublished claim $K_G(3)\le 1.44705$ (Porto et al. 2026, cited in `2611.22893v1` §1).
   - `PROOF.md:11,29` label `2611.22893v1`'s $1.486092$ "rigorous"/"certified", though §4.1 notes its numerator $q_4$ is floating-point (exact bound: $1.48579$, `2409.03739v4` Table 2b).
   - Wrong author order "Márton, Diviánszky, Bene, and Vértesi" (`PROOF.md:11,29,142`; actual: Márton, Bene, Diviánszky, Vértesi); `PROOF.md:29,53` write `1.49956*` for Table 1 of `2409.03739v4` (Table 1: `1.4996*`; Table 2a: `1.49956`); `PROOF.md:159` omits `v1` on `arXiv:quant-ph/0606138`.
4. **Table, prose, Lean & path bugs (`PROOF.md:13,42,46-49,73,114-120`, `GrothendieckKG4.lean:10,20,317`, `run_all_verifications.sh:4-6`):**
   - `PROOF.md:49` rounds `H4_m1920` inward (`1.549229497803` vs Arb `1.549229497804`) and cites float64 residual `2.04e-5` vs Arb `2.0354e-5`.
   - `PROOF.md:46-48` list `V120`, `V600`, `H4_m720` under "Certified" columns (`BSP leaves=2` for `H4_m720`) with no BSP/cert files in `certs/`.
   - `PROOF.md:13,42` wrongly call the polytopes "nested" (`H4_m2520` uses $w_0+3w_3$, not $w_0+2w_3$). `PROOF.md:73` mixes 1-indexed $r_1\dots r_4$ with 0-indexed $w_0\dots w_3$ (undefined $r_0$).
   - `GrothendieckKG4.lean:10,20` docstrings name nonexistent `cone_split_neg` and `bilinear_cube_le_signs` (actual: `linear_cube_le_signs`); `cone_split_pos` (L317) omits `Sp=0`.
   - Local local absolute paths appear in `PROOF.md:114-120` and `run_all_verifications.sh:4-6`; drop "zero-float" (`PROOF.md:13`).

## Required Changes

1. Assert `v0>0`, `v_cert>0`, `kg4>0` in all verifiers; harden `verify_kg4_mpmath.py` (`+-`/Cartan/child asserts) and `verify_kg4_arb.py` (`2*m` set sizes); add negative-`v0` tamper test and rerun.
2. Fix `PROOF.md:29`: remove false attributions to `1011.1754v2` and `2611.22893v1` §1; label `1.180435` as our evaluation (or drop).
3. Fix `PROOF.md:11,25,29,53,142,159`: cite Porto et al. (2026, unpublished, $K_G(3)\le 1.44705$); distinguish exact ($1.48579$) vs numerical-numerator ($1.486092$) lower bounds; fix author order, `1.4996*`/`1.49956`, and `quant-ph/0606138v1`.
4. Fix `PROOF.md:13,42,46-49,73`: update `H4_m1920` to `1.549229497804` (`2.0354e-5`), mark `V120`/`V600`/`H4_m720` uncertified (or attach certs), drop "nested", fix $r_{j+1}\cdot w_i$.
5. Fix `GrothendieckKG4.lean` docstrings (note/prove `Sp=0`); strip local paths.

## Prior Art (2026-12-06)

Searched arXiv API, web, and primary TeX (`1011.1754v2`, `2302.04721v4`, `2409.03739v4`, `2609.35399v1`, `2611.22893v1`; Zenodo timed out, OpenAlex HTTP 429). No prior certified $K_G(4)<\pi/2$ found; 2026 upper bounds ([2606.00247v1](https://arxiv.org/abs/2606.00247v1), [2608.11158v2](https://arxiv.org/abs/2608.11158v2), [2609.20074v1](https://arxiv.org/abs/2609.20074v1), [2610.10477v2](https://arxiv.org/abs/2610.10477v2), [2610.24417v1](https://arxiv.org/abs/2610.24417v1), [2611.10961v1](https://arxiv.org/abs/2611.10961v1)) target $K_G$. Bene–Vértesi ([2609.35399v1](https://arxiv.org/abs/2609.35399v1), Table 1) still list Krivine's $1.570796$.

## Replays (`a scratch copy`)

- `claim_check.py`: `0 BANNED, 5 REVIEW`; `cite_check.py`: `15 arXiv, 13 DOIs, 0 NOT FOUND, 0 UNCHECKED`.
- Lean 4.36 (`1.81s`): exit 0, 9 theorems, `[propext, Classical.choice, Quot.sound]`.
- C99 (`6.47s`, 0 warnings): $K_G(4)\le 1.538396971248$ ($\eta\ge 0.993162778209$, res $\le 3.4316\times 10^{-9}$).
- 200-bit Arb (`150.2s`): $K_G(4)\le 1.538396970814$ (res $\le 3.1515\times 10^{-9}$; `m1920`: `1.549229497804`, `16.9s`; `m2520`: `1.540494952999`, `52.8s`).
- 55-digit mpmath (`135.2s`): $K_G(4)\le 1.5383969708136$.
- Mutations: 11 built-in + zero-split/negated-leaf/neg-weight/bad-char rejected; **custom negative-$v_0$ + negated-$A$ exited `0`** on C99 and Arb.


---

## Round 2

# Round-2 Independent Referee Report: `geo4_kg4_h4` ($K_G(4) \le 1.538396970814$)

**Verdict: PUBLISHABLE WITH CHANGES** (two trivial text-only fixes remaining; zero code, Lean, or math blockers)

## Round-1 Disposition

All 5 Round-1 required changes were verified against the revised files in `a scratch copy`:
- **RC1 (Verifiers):** Resolved. `verify_kg4_c99.c`, `verify_kg4_arb.py`, and `verify_kg4_mpmath.py` now assert strict positivity (`v0`, `eta`, `nu2`, `v_cert`, `kg4`), strict `+`/`-` parsing, Cartan/involution/orthoscheme checks, `2*m` pair-map bijection, non-empty BSP children, and reject `--mutate negate_v0` plus independent on-disk negated-$v_0$ / flipped-$A$ certificates.
- **RC2–RC3 (Citations & prior art):** Resolved for `1011.1754v2`, `2611.22893v1` §1, Porto et al. (2026), author order, `1.4996*`/`1.49956`, `quant-ph/0606138v1`, and exact ($1.48579$) vs. numerical-numerator ($1.486092$) lower bounds — except one newly introduced wrong table number below.
- **RC4 (Tables/prose/indexing):** Resolved (`H4_m1920` updated to `1.549229497804` / `2.0354e-5`; uncertified rows split into Table 2; "nested" and "zero-float" removed; $r_{j+1}\cdot w_i$ fixed), except one 1-ULP reciprocal slip below.
- **RC5 (Lean & paths):** Resolved. `cone_split_pos` proves `Sp = 0` unconditionally, `cone_split_neg` is added and proved, docstrings match all 10 theorem names, and local absolute paths are stripped.

## Remaining Issues (`file:line`)

1. **Wrong table number introduced in revision (`PROOF.md:29`, `SELF_CHECK.md:24,54,56`):** Cites `arXiv:2611.22893v1, §4.1, Table 2` for $K_G(4) \ge 1.486092$. Direct check of `2611.22893v1` (`elsarticle` LaTeX source) shows Table 2 (`\label{tab:structured-timing}`, L981) is single-thread runtimes, whereas `\label{Grothendieck_table}` (L1603, §4.1) is **Table 4** (after Table 1 `\label{table_memory}` L605, Table 2 L981, Table 3 `\label{work_steal}` L1543).
2. **1-ULP reciprocal rounding (`PROOF.md:48`):** Table 1 lists `0.6590323545 (1.51737618)` for `H4_m1920`, but $1/0.6590323545 = 1.5173761852\dots$ rounds to `1.51737619`.

## Required Changes (text-only; no code rerun needed)

1. Change `Table 2` → `Table 4` for `arXiv:2611.22893v1` in `PROOF.md:29` and `SELF_CHECK.md:24,54,56`.
2. Change `1.51737618` → `1.51737619` in `PROOF.md:48`.

## Round-2 Scratch Replays (`a scratch copy`)

- `claim_check.py`: `0 BANNED, 4 REVIEW` (all justified). `cite_check.py`: `15 arXiv, 13 DOIs, 0 NOT FOUND, 0 UNCHECKED`.
- `run_all_verifications.sh` (`10m12.6s`, exit 0):
  - Lean 4.36: 10/10 theorems, standard axioms `[propext, Classical.choice, Quot.sound]`.
  - C99 (`-Wall -Wextra -Werror`, 0 warnings): $K_G(4) \le 1.538396971248$ ($\|X-v_0 P\|_2 \le 3.4316\times 10^{-9}$).
  - 200-bit Arb (`118.87s`): $K_G(4) \le 1.538396970814$ ($\|X-v_0 P\|_2 \le 3.1515\times 10^{-9}$).
  - 55-digit mpmath (`109.33s`): $K_G(4) \le 1.5383969708136$.
  - All 17 bundled mutations rejected (exit nonzero).
- Independent on-disk negated-$v_0$ + flipped-$A$ `m1920` certs: rejected (`rc=1`) by C99, Arb, and mpmath.


---

## Round 3

# Round-3 Final Referee Sign-Off: `geo4_kg4_h4` ($K_G(4) \le 1.538396970814$)

**Verdict: PUBLISHABLE**

## Checks Performed (2026-12-06)

- **Diff against Round-2 scratch (`a scratch copy`):** Confirmed both text-only fixes were applied cleanly and no other files changed:
  - `PROOF.md:29` and `SELF_CHECK.md:24,58,60`: `arXiv:2611.22893v1, §4.1, Table 4` (matches `\label{Grothendieck_table}` at L1603).
  - `PROOF.md:48`: `H4_m1920` reciprocal updated to `1.51737619` ($1/0.6590323545 = 1.5173761852\dots$).
  - `lean/`, `verifiers/` (excluding compiled binary), and `certs/`: byte-for-byte identical to the Round-2 verified copy (4-layer suite + 17 mutations + 3 on-disk negative-$v_0$ checks passed).
- **`claim_check.py PROOF.md`:** `0 BANNED, 4 REVIEW` (all 4 verified and justified in `SELF_CHECK.md`).

All Round-1 and Round-2 referee issues are resolved. Ready for public preprint release upon owner approval.
