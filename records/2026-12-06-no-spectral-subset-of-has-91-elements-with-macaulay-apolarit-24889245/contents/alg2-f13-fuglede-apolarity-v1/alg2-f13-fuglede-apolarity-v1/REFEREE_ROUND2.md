> Note added when archiving: `PROOF.md` in this report is the manuscript now archived as `paper/paper.md` (title and some wording changed; line numbers refer to the reviewed draft).

# Independent Referee Report — Round 2 (`alg2_f13_fuglede_apolarity`)

**Verdict: PUBLISHABLE**

## Round-1 Issue Resolution
All five required changes from `REFEREE.md` are cleanly resolved:
1. **Citations (`PROOF.md:27–31,33,108,352–358`):** Fixed Malikiosis's title (*A linear programming approach to Fuglede's conjecture in $\mathbb{Z}_p^3$*, `doi:10.1007/s43670-023-00078-2`), removed unverified PAMS pages for Fallon–Mayeli–Villano (`doi:10.1090/proc/14750`), fixed Ferguson–Iosevich Thm 1.1 ($\mathbb{F}_2^8$) vs Thms 1.3/14.1 ($\mathbb{F}_{11}^3$), Prop 8.6 (*weighted incidence divisibility*), and Lemma 8.5, and added `v1` + `doi:10.1016/j.jfa.2016.10.018` for Aten et al. All 10/10 identifiers (4 arXiv + 6 DOIs) verified HTTP 200 online.
2. **Self-prior-art (`PROOF.md:31,33,35,37,68,73,226,252,291,338,358`):** Internal folder refs replaced by `doi:10.5281/zenodo.24829811`, explicitly crediting Thms 1–3, Thm 6 (with the single-C-implementation caveat for $|E|=26$), Thm 8 (Thm 2(4), Cor 1.1), and Thm 9 (upgraded unconditionally by Thm 3(1)–(2)).
3. **Symmetric V1/V2 hardening:** Both V1 and V2 now independently run the normalized 7-pt $|D|\le5$ classification (9 sets, unique profile), dynamic $\mathrm{PGL}(2,13)$ orbit partition over all $\binom{14}{6}=3{,}003$ 6-subsets (5 orbits: `91, 182, 546, 1092, 1092`), and full $K=8$ uniqueness of $B_{39}$. V1 locks all 314/314 mathematical JSON leaves and rejects float JSON tokens (`parse_float`). Runtime updated accurately (`PROOF.md:332`).
4. **Arithmetic & clarity:** Fixed `8,239,764` and $N_E\ge106$ (`PROOF.md:215`); clarified dual spaces $E\subset V, A\subset V^*$ (`PROOF.md:287`).
5. **Hygiene & Lean:** Internal IDs stripped from `PROOF.md`, `Alg2Lean.lean` (`central_lower_size_divisibility`), `audit_axioms.lean`, `run_all.sh`, V1, and V2; Lean docstrings narrowed literally; author and §11 AI disclosure added.

## Minor Non-Blocking Notes
- Before packaging a public archive, strip a leftover internal-identifier metadata key from `generate_certs.py:1,833,864` and `certs/alg2_certificates.json:2` (sole uncaught metadata key in our 315-leaf test).
- At `PROOF.md:31`, note $m=8$ ($r=5$) comes from Thm 1 / Cor 4(1) of `doi:10.5281/zenodo.24829811` (while $2r^3\le p^2$, Thm 2, covers $m\in\{9..12\}$).

## Round-2 Replays (`/tmp/referee_alg2_r2/`)
- Clean `lake clean && bash run_all.sh`: exit `0`, `86.74s` wall (`62.86s` user); 4 layers, 14/14 V1 tampers, 10/10 V2 tampers (V2 standalone: `0.32s`, 0 `-Werror` warnings), 10/10 Lean theorems clean (`[Classical.choice, Quot.sound, propext]`).
- `claim_check.py`: `0 BANNED, 5 REVIEW` (justified). `cite_check.py --offline`: 4 arXiv + 6 DOIs clean (online Python SSL CA issue unchanged; all 6 DOIs verified HTTP 200 via `curl`).
- R2 adversarial script: 314/314 mathematical JSON leaves caught; float-in-JSON (`13.0`) and CLI `normalized_7pt_d5_count=999` both exited `1`; direct mutations on new V1 and V2 7-pt ($|D|\le6$) and $\mathrm{PGL}(2,13)$ (omitting $\infty$, corrupting sizes) checks all aborted.
