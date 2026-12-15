# Independent Referee Report — Round 2 (`geo2_weil_7designs`)

**Verdict: PUBLISHABLE** (2026-12-06)

All seven Round-1 blocking findings in `REFEREE.md` are resolved and independently verified in a scratch directory.

## Resolution of Round-1 Findings

1. **$S^6$ $9$-design pairs deduplicated:** `cert_p13_s6_2orbit_9design.json` holds **2** pairwise-distinct pairs (`25` total certified designs across the 5 certificates), matching `PROOF.md:12,18,151`.
2. **C++ homogeneity soundness (`M4`) closed:** `parse_int_poly` (`verify_exact_cpp.cpp:1012-1035`) and `parse_poly_terms` (`verify_exact_python.py:358-369`) enforce `sum(exp)==deg`, `len(exp)==n_vars`, `e>=0`. Both verifiers reject our Round-1 full solved-Krawczyk non-$5$-design exploit (`M4_nonhomog_non7design_s8.json`, $100x_0^3(4-\sum x_i)$) at parse time (`rc=1`).
3. **Theorem 3 completeness proved and verified:** `cert_p13_s6_7design.json` carries an explicit $117$-term ($63+30+24$) exact integer Nullstellensatz identity ($N=14$, $M_{\mathrm{int}}=69947218399895246040116900054991480>0$); both verifiers check it plus $C_3$-invariance (`M7`), proving $V_{\mathbb{P}^3_{\mathbb{C}}}(I_4,I_{6,1},I_{6,2},x_0)=\emptyset$, $0$-dimensionality, and Bézout saturation $48\times 3=144$. Both bijectively match all $8$ Krawczyk boxes to $16$ disjoint sign-change intervals of $P_{48}$ via $e_1(Wx)=(6-e_1)/(1+2e_1)$ ($2$ boxes to $4$ roots of $P_6$ at $p=5$) and verify minimal stabilizer $\langle d(\iota)\rangle$ on all $8$ orbits.
4. **Verifier blind spots (`M1–M7`) closed symmetrically:** Both enforce metadata (`p,d,m,orbit_size,total_points,antipodal_lines,strength`), `deg(Q_24)==24` with nonzero LC, mandatory `P48`/`nullstellensatz_x0_zero`, and all-design separation, strict $C_{t+1}>0$ (C++ exact `__int128` outward-rounded `FixIv` arithmetic audited for floor/ceil/overflow), and pairwise distinctness.
5. **Bounds & proof slips fixed:** Every $\delta,\kappa,\max|\langle u,w\rangle|$ upper bound and $\min C_{t+1}$ lower bound in `PROOF.md` is strictly outward-rounded against fresh verifier output. Theorem 1 (`PROOF.md:100`) and Theorem 2 (`PROOF.md:117-122`) proofs are sound.
6. **Citations & prior work fixed:** All six Round-1 citation errors corrected; Goethals–Seidel (1981, `doi:10.1007/978-1-4612-5648-9_13`, Crossref-verified) credited; $9$-design DGS bounds ($30,420,990$) and prior-work table added (`PROOF.md:43-57`).
7. **Release format & `SELF_CHECK.md`:** Zero local absolute paths or internal IDs across release files; author, affiliation, preprint status, AI disclosure, and `SELF_CHECK.md` complete. *(Packaging reminder: bundle `molien_and_structure.py` with `prove_molien_family_law.py`.)*

## Round-2 Replays (a scratch directory, M5 Max)

- `prove_molien_family_law.py`: `rc=0`, `4.84 s` (`20/20` primes).
- `verify_exact_python.py` (AST: `0` float/numpy/scipy/mpmath tokens): `rc=0`, `21.40 s` (`PASSED ALL CHECKS`).
- `verify_exact_cpp.cpp` (`clang++ -O3 -std=c++17 -Wall -Wextra -Werror`, `0` float tokens): `rc=0`, `97.66 s` (`PASSED ALL CHECKS`).
- `test_tamper.py`: `rc=0`, `111.09 s` (`17/17` rejected by both).
- Round-1 exploits `M1–M6` (incl. full solved-Krawczyk `M4`): `7/7` rejected (`rc=1`) by both.
- `claim_check.py`: `0 BANNED, 4 REVIEW` (justified in `SELF_CHECK.md`). `cite_check.py`: `UNCHECKED: 16` (Python SSL root-CA error; `16/16` verified live via `curl`).
