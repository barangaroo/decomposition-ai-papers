# Independent referee reports (Round 1 and Round 2)

Reports from a separate reviewing agent given the files, not the author's conclusions. Internal file names, scratch paths and internal identifiers are removed or generalised; `paper.md` is now `paper/paper.md` (line numbers refer to the pre-release draft).

## Round 1

**Verdict:** `PUBLISHABLE WITH CHANGES` (not publishable as written; core results in Thms 1, 2, 3, and 4(2)–(3) are salvageable, but proof bugs, wrong decimals, unattributed prior art, verifier leaks, and missing preprint structure require revision and re-refereeing).

## Issues (`file:line`)

1. **False inequality in Thm 3 (`paper.md:145`):** Claims non-adjacent $w\in E_8$ satisfy $\|h_0-w\|_2^2\ge 3$. False: $w=(\tfrac12)^8\in E_8$ (128 half-integer vectors) gives $\|h_0-w\|_2^2=2$; conclusion survives via $25\cdot 2^4=400>57/2$.
2. **Incomplete lower bound in Thm 4(3) (`paper.md:160`):** Showing $\|w-h_0\|_2^2\ge 2$ and $\|h_0\|_{K_\infty^{(24)}}^{12}=940{,}680$ does not prove $\min_{w\in\Lambda_{24}}\|h_0-w\|_{K_\infty^{(24)}}^{12}=940{,}680$. Needs $\mathrm{Co}_0$-equivalence of the 48 neighbors $\pm\sqrt2 e_i$ and parity bound $\|h_0-w\|_2^2\ge 3\Rightarrow 3^6\cdot\tfrac{25515}{2}>940{,}680$.
3. **Wrong decimals (`paper.md:61,62,77`):** $(152/13)^{1/8}=1.3598391156\ldots$ (written `1.3598395010`); $(6968/129)^{1/12}=1.3943652\ldots$ (written `1.394346`).
4. **Thm 2(2) gaps & type error (`paper.md:43–45,129`):** Line 129 falsely claims $\min_j(\psi(w_{F,j})-|\langle w_{F,j},\xi\rangle|)$ is maximized "uniquely" at $\xi=0$ (false whenever $\psi|_F$ is non-constant, e.g. $\psi_4^*$) and omits $\|x-h_F\|=O(\varepsilon)$ and complement separation. Line 44 calls images in $\mathbb{R}^{240}$ and $\mathbb{R}^{135}$ "identical"; neither verifier checks $\operatorname{rank}(\mathrm{ev}_{V_{240}})=84$ (falsely claimed at `verify_cpp.cpp:11`), kernel equality, or $W(E_8)$-irreducibility of $\mathbf{84}\oplus\mathbf{210}$.
5. **Minor proof slips (`paper.md:69,99,139`):** Line 139 calls $x\mapsto(\|x\|_2,\dots)$ a "linear map"; Thm 4 omits convexity/smoothness of $K_c^{(24)}$ (smooth on $\mathbb{R}^d\setminus\{0\}$); line 99 writes $K_\varepsilon$ instead of $Q^{-1}K_\varepsilon$ and omits $C^2$-uniformity of $O(\|u\|^2)$ in $\varepsilon$.
6. **Prior art & format (`paper.md:3,5,30,62,70,179–183`):** Thm 4(1) ($\Lambda_{24}$ shells orthogonal to $\mathcal{H}_{2\ell}$, $2\ell\in\{2,4,6,8,10,14\}$) is Venkov's 1984 theorem, presented unattributed as new. Missing citations to Kallus (2014, 2015), Böröczky (1986), Zong (2008), Venkov (1984), full Conway–Parker–Sloane (1982), `arXiv:2609.22887v1`, and DOI `10.5281/zenodo.24527166`. Contains forbidden internal IDs/paths ([internal id], [internal id], [internal id], [internal id], [internal id]), lacks preprint sections (`WRITING_STANDARD.md` §11), and has 4 `claim_check.py` REVIEW hits (`paper.md:12,45,48,94`).
7. **Verifier leaks & Lean scope (`paper.md:173`, `WeylCusps.lean:82–86`, `verify_py.py:570`, `verify_cpp.cpp:11,461,690`):** Lean has 22 theorems (not 16; 9 print axioms), formalizes no lattices/norms/harmonics (2 universal $\mathbb{Z}$-polynomial bounds + hardcoded arithmetic; line 82 overclaims monotonicity). `verify_cpp.cpp` hard-codes `293` and `6400`, skips the $E_8$ tail bound; `verify_py.py:570` omits `a_rr(2,4,6)=0`; neither checks $c\ge 1/50$. Four corrupted JSON fields passed (`rc=0`) on both verifiers.

## Required Changes

1. Fix `paper.md:145` ($\|h_0-w\|_2^2\ge 2$, $400>57/2$), complete `paper.md:160` ($\mathrm{Co}_0$ + distance-$\sqrt3$ CS bound), fix `paper.md:129` (drop "uniquely", add $O(\varepsilon)$ + complement), and fix `paper.md:99,139` and Thm 4 convexity.
2. Correct decimals at `paper.md:61,62,77`.
3. Reframe Thm 4(1) and $E_8$ 7-design vanishing as recalled facts citing Venkov (1984); cite Kallus (2014, 2015), Böröczky (1986), Zong (2008), Conway–Parker–Sloane (1982), `arXiv:2609.22887v1`, and `10.5281/zenodo.24527166`; add dated prior-work search.
4. Fix `paper.md:43–45`; assert $\operatorname{rank}(\mathrm{ev}_{V_{240}})=84$, kernel equality, `a_rr(2,4,6)=0`, $c\ge 1/50$, BCC/$E_8$ tail bounds, and all JSON fields in both verifiers; fix `verify_cpp.cpp:11`.
5. Rewrite as public preprint (`WRITING_STANDARD.md` §11): strip internal IDs, state exact Lean/verifier scope, fix `WeylCusps.lean:82`, print all axioms, clear `claim_check.py`/`cite_check.py`.

## Prior Art (2026-12-06: arXiv API, web, lab registry; OpenAlex rate-limited, Zenodo 500/504)

- **Venkov (1984)**, *Trudy Mat. Inst. Steklov.* 165, 43–48: proves Thm 4(1) and $E_8$ 7-design vanishing.
- **Kallus (2015)**, [arXiv:1301.5895v3](https://arxiv.org/abs/1301.5895v3) (*DCG* 54, 232–245): $B_2^3$ covering pessimum via $A_3^*$ $V_{24}$ Legendre sum $12 a_{24,24}(\ell)$ (Lemma 1); **Kallus (2014)**, [arXiv:1212.2551v3](https://arxiv.org/abs/1212.2551v3).
- **Böröczky (1986)**, *Studia Sci. Math. Hungar.* 21, 79–89 ($\gamma^*(B_2^3)=\sqrt{5/3}$); **Zong (2008)**, *Adv. Math.* 218, 653–672; **Conway–Parker–Sloane (1982)**, *Proc. R. Soc. Lond. A* 380, 261–290; **Li–Zong (2026)**, [arXiv:2609.22887v1](https://arxiv.org/abs/2609.22887v1) (`1.41413038` confirmed); **Pullagurla (2026)**, [10.5281/zenodo.24527166](https://doi.org/10.5281/zenodo.24527166) (`1.41409673198...`). No prior proof found matching Thms 1, 2(2), 3, or 4(2)–(3).

## Replays (`a scratch directory`, Apple Silicon, Lean `4.36.0`)

- `bash run_all.sh`: `rc=0` (`5m41.54s`; `verify_py.py` `37.93s`, `verify_cpp` `7.41s`, `lean` `0.58s`; 8/8 tamper tests rejected; 9 Lean `#print axioms` standard only).
- **Mutations:** 4/6 corrupted JSON fields (`L8_alcove_K8[1]`, `tail_bound_at_22`, `S_unit_2_to_10[0]`, `bernstein_positive_coeffs[0]`) leaked (`rc=0`) on both verifiers; `sos_roots`, `laplace_cutoff_N0` failed (`rc=1`).
- `claim_check.py`: `0 BANNED, 4 REVIEW` (lines 12,45,48,94). `cite_check.py`: `0 NOT FOUND, 1 UNCHECKED` (`arXiv:2609.22887` SSL error; `v1` confirmed via `curl`).

## Round 2

# Independent Referee Report — Round 2

**Verdict:** `PUBLISHABLE` (all mathematical, verifier, prior-art, and format blockers from Round 1 are resolved; two trivial pre-upload housekeeping notes below require no code edits or re-refereeing).

## Round-1 Resolution Audit

1. **Thm 3 (`paper.md:178`):** Fixed to $\|h_0-w\|_2^2 = 1+\|w\|_2^2-2w_1 \in \mathbb{Z}_{>1} \Rightarrow \ge 2$ and $25\cdot 2^4 = 400 > 57/2$ (verified in Python, C++17, Lean `e8_L8_nonadj_dist2_bound`).
2. **Thm 4(3) (`paper.md:195–199`):** Complete; parity yields $\|h_0-w\|_2^2 \in \mathbb{Z}$, $48$ nearest displacements $\pm\sqrt2 e_k$ (all $24$ axes checked directly in Python & C++17), and $3^6\cdot\tfrac{25515}{2} = \tfrac{18600435}{2} > 940{,}680$ (Lean `leech_L12_dist3_bound`).
3. **Decimals (`paper.md:12,21,52,63,86,87,102,148`):** All rechecked to 50 digits (`1.3598391156`, `1.4140593250`, `1.3943652022`, `1.3990256187`, gaps `-0.054257616`/`-0.054374447`); exact.
4. **Thm 2(2) (`paper.md:67–68,151–166`):** Directional derivative proves $\|u\|_2 = O(\varepsilon)$, complement separation, and non-unique maximizer box. The 4 exact integer Gram/cross-kernel identities (`G_R^2=180 G_R`, `K_FF_16^2=34560 K_FF_16`, `K_FR_4 K_HR_4^T=180 K_FH_16`, `K_FR_4^T K_FH_16=34560 K_HR_4^T`) rigorously prove $\operatorname{rank}_{\mathbb{R}}=84$ and $\ker(\mathrm{ev}_{R_{120}})=\ker(\mathrm{avg}_{\mathcal{F}_{135}})$ (scales $1/180, 1/2160$ checked; independently verified in exact `int64` NumPy).
5. **Convexity & IFT (`paper.md:124–126,174,186`):** Fixed ($Q^{-1}K_\varepsilon$, joint-$C^2$ uniform remainder, valid $\ell_8$/$\ell_{12}$ proofs).
6. **Prior art & format:** Venkov (1984) and Conway–Parker–Sloane (1982) separated as Recalled Facts A–B (unread Venkov disclosed in §5.4); Kallus (2014, 2015), Böröczky (1986), Zong (2008), `arXiv:2609.22887v1`, and `doi:10.5281/zenodo.24527166` cited and confirmed via `curl`; full §1–§7 preprint structure; zero internal IDs in prose.
7. **Verifiers & Lean 4:** `verify_cpp.cpp` builds cleanly with `-Wall -Wextra -Werror`, derives both tail bounds and $E_8$ CS bounds from scratch, checks `a_rr(2,4,6)=0`, $c=1/50$, all 4 Gram identities, all 24 Leech axes, and every JSON field. `WeylCusps.lean` proves 26 theorems (including `e8_Kc_strict_monotone`), prints axioms for all 26 (standard only), and states exact scope.

## Minor Pre-Upload Notes (Non-Blocking)

- `paper.md:178`: Parenthetical says "$128$ half-integer vectors $w=(\tfrac12,\pm\tfrac12^7)\in E_8$"; $64$ have $w_1=\tfrac12$ and $64$ have $w_1=\tfrac32$ (total $128$).
- Add `SELF_CHECK.md` before Zenodo upload for the 2 verbatim-title `claim_check.py` REVIEW hits (`paper.md:249–250`, `"New"`) and manual `curl` checks of the 4 `cite_check.py` local-SSL IDs; optionally rename `` filenames in the release zip.

## Round-2 Replays (`a scratch directory`, Apple Silicon, Lean `4.36.0`)

- `bash run_all.sh`: `rc=0` (`6m56.45s`; Python + C++17 + 14/14 tamper rejections + 26/26 Lean standard axioms).
- **Referee mutations (`a scratch directory`):** 8/8 rejected (`rc=1` on Python & C++17; **0/8 leaks** across all 4 Round-1 leaks plus `h4_rank_f135`, `dist3_cs_lb`, `L8_gamma_c_1_50_pow8`, `S12_u_min`).
- `claim_check.py`: `0 BANNED, 2 REVIEW` (titles only). `cite_check.py`: `0 NOT FOUND, 4 UNCHECKED` (local SSL; all 4 verified via `curl`).
