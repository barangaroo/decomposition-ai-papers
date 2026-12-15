> Note added when archiving: `PROOF.md` in this report is the manuscript now archived as `paper/paper.md` (title and some wording changed; line numbers refer to the reviewed draft).

# Independent Referee Report (`alg2_f13_fuglede_apolarity`)

**Verdict: PUBLISHABLE WITH CHANGES**

## Assessment
The core proofs of Theorems 1–4 are mathematically sound: Theorem 1's 5-step $|E|=91$ exclusion in $\mathbb{F}_{13}^3$ (+ Cor 1.1), Theorem 2's char-$p$ apolarity compression ($(D+1)!\not\equiv0\pmod p$) and Macaulay slope-3 lock, Theorem 3's $|E|=39$ 3-layer cyclotomic obstruction ($X^2+X+I_{13}=0$ over $\mathbb{Q}(\zeta_{13})$), $K\le8$, unique $B_{39}$, and $D=5$ moments, and Theorem 4's $|E|=78$ $D=7$ moments hold without loss of generality across every reduction (`S_5`, $14\times14$ orbits, centered quadratics, simultaneous centering of $K=9$ cubics/$K=8$ quartics, $c+n_{13}\le10$, $e\le4M_A-8$). Core Lean 4 (`lean/Alg2Lean.lean`, `v4.36.0`) proves 10 integer/polynomial inequalities (axioms `[Classical.choice, Quot.sound, propext]`), matching `PROOF.md:331`. Release is blocked by citation errors, uncredited published self-prior-art, verifier gaps, and an arithmetic typo.

## Issues (`file:line`)
1. **Citations:** `PROOF.md:350` gives Malikiosis (`arXiv:2212.13592v1`, `doi:10.1007/s43670-023-00078-2`) a conflated title (*On the structure of spectral and tiling subsets of cyclic groups / prime vector spaces*, mixing `arXiv:2005.05800`); true title: *A linear programming approach to Fuglede's conjecture in $\mathbb{Z}_p^3$* (Thm 1.4 verified). `PROOF.md:346` cites Fallon–Mayeli–Villano (`arXiv:1902.02936v2`, `doi:10.1090/proc/14750`) as `Proc. Amer. Math. Soc. 148 (2020), 4719–4732`; Crossref lists online `2019-11-23` with no volume/pages (Cor 3, 5 verified in `v2`). `PROOF.md:30` cites `(Theorem 1.3 and Theorem 14.1)` for $\mathbb{F}_2^8$ and $\mathbb{F}_{11}^3$; in `arXiv:2610.30712v1`, Thm 1.1 is $\mathbb{F}_2^8$ and both Thm 1.3 and 14.1 are $\mathbb{F}_{11}^3$. `PROOF.md:32` misnames Prop 8.6 (*Weighted incidence divisibility*); `PROOF.md:107` cites §13 instead of Lemma 8.5. `PROOF.md:27,345` omits `v1` and `doi:10.1016/j.jfa.2016.10.018` for Aten et al.
2. **Uncredited self-prior-art:** `PROOF.md:32,36` cites internal folders (`fuglede_fp3_release`, `fuglede_f13_3_release`) instead of published `doi:10.5281/zenodo.24829811` (2026-12-06), which already proved $(p+1)\mid12$ / $N_E-2c_E=p^2-5p-2$ (Thm 8; uncredited at `PROOF.md:67,225,251`) and $|U_E\cap L|\le8$ for $|E|=39$ outside 3 layers (Thm 9; uncredited at `PROOF.md:72,290`), and caveats that its $|E|=26$ proof partly uses one C program.
3. **Verifier gaps:** `PROOF.md:147,331` falsely claims `verifier_v1_py.py` runs the normalized 7-pt $|D|\le5$ search (`9` sets): only `generate_certs.py:137-179` does (absent from V1/V2). V1 skips $K=8$ uniqueness and ignores 6 mutated JSON fields; `verifier_v2_cpp.cpp:547-553` hardcodes the 5 $\mathrm{PGL}(2,13)$ orbits without checking completeness (both verified by referee). `PROOF.md:331` claims `<60s` vs `84.2s` wall.
4. **Typo & hygiene:** `PROOF.md:214` prints `8,219,952` and `N_E >= 107` at $c=7,n=3$; exact values are `8,239,764` and `N_E >= 106` ($8{,}239{,}764\cdot105=865{,}175{,}220<871{,}989{,}300$). Note dual spaces ($n_E\in V^*, n_A\in V$) at `PROOF.md:286`. Remove internal IDs (internal identifiers in the manuscript and the Lean file, and a local path), narrow `Alg2Lean.lean:10` docstring, and add author/AI disclosure (`WRITING_STANDARD.md §9,§11`).

## Required Changes
1. Fix citations (`PROOF.md:27,30,32,107,345,346,350`).
2. Replace internal folder refs (`PROOF.md:32,36`) with `doi:10.5281/zenodo.24829811`, crediting Thms 6, 8, 9 (with the size-26 caveat) in Thm 2(4) and Thm 3(2).
3. Add the 7-pt $|D|\le5$ check to V1/V2, $\mathrm{PGL}(2,13)$ orbit completeness to V2, JSON assertions (or exact $K=8$ scope) to V1, and true runtime to `PROOF.md:331`.
4. Fix `8,219,952`/`107` $\to$ `8,239,764`/`106` (`PROOF.md:214`) and clarify dual spaces (`PROOF.md:286`).
5. Strip internal IDs/paths, fix `Alg2Lean.lean:10` docstring, add author/AI disclosure (§11), and rerun `cite_check.py` online.

## Prior Art (2026-12-06)
Searched arXiv, Crossref, Semantic Scholar citers (Aten/FMV/Malikiosis), Zenodo/web (OpenAlex/Zenodo APIs rate-limited/504; checked via web + registry): [arXiv:1509.01090v1](https://arxiv.org/abs/1509.01090), [arXiv:1902.02936v2](https://arxiv.org/abs/1902.02936), [arXiv:2212.13592v1](https://arxiv.org/abs/2212.13592), [arXiv:2411.19201v3](https://arxiv.org/abs/2411.19201), [arXiv:2609.21779v1](https://arxiv.org/abs/2609.21779), [arXiv:2610.30712v1](https://arxiv.org/abs/2610.30712), [doi:10.5281/zenodo.24829811](https://doi.org/10.5281/zenodo.24829811). No prior exclusion of $|E|=91$ in $\mathbb{F}_{13}^3$, char-$p$ Macaulay–apolarity bound, $|E|=39$ 3-layer/$B_{39}$/$D=5$ result, or $|E|=78$ $D=7$ result found.

## Replays (`/tmp/referee_alg2/`)
- `bash run_all.sh`: exit `0`, `84.23s` wall (`57.24s` user); 4 layers + 8+8 tampers passed; identical V1/V2 DFS nodes.
- `lake clean && lake build && lake env lean --run audit_axioms.lean`: exit `0`, `1.04s`, 10/10 clean.
- `claim_check.py`: `0 BANNED, 5 REVIEW`. `cite_check.py`: `0 NOT FOUND, 6 UNCHECKED` (SSL CA error; all 6 verified via arXiv/Crossref).
- `referee_audit.py`: confirmed 9 normalized 7-pt sets and 5 $\mathrm{PGL}(2,13)$ orbits ($\sum=3003$); 6/8 JSON tampers uncaught by V1; 5 planar relaxations (`m91_s13_d10_c5`, `m91_s6_d5_c5`, `m78_s10_d8_c6`, `m39_s7_d6_c3`, `m91_s8_d6_c6`) all yielded counterexamples.
