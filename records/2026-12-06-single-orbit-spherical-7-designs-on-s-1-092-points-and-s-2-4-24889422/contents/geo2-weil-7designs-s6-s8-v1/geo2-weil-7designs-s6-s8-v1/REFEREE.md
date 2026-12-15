# Independent Referee Report — `geo2_weil_7designs`

**Verdict: PUBLISHABLE WITH CHANGES** (2026-12-06)

The core constructions are genuine and independently confirmed: Theorem 1's Molien law matches direct full-group matrices ($p=5,13,17$) and a $p=29$ nonsplit check; all $8$ $S^6$ ($1{,}092$-pt) and $12$ $S^8$ ($2{,}448$-pt) orbits are distinct strict $7$-designs; and the $S^6$ ($2{,}184$-pt) and $S^8$ ($7{,}344$-pt) multi-orbit $9$-designs hold. Blocking mathematical, soundness, and citation defects remain.

## Issues (`file:line`)

1. **Duplicate $S^6$ $9$-design pair** (`PROOF.md:17,131`; `cert_p13_s6_2orbit_9design.json`): Claims "$3$ distinct real pairs", but Pairs #1–#2 generate the **same** $2$-orbit design ($(u_2,v_2)=(\pm W d(2)u_1,\pm W d(4)v_1)$, cosets $40,41$; identical $C_{10}\approx 0.95500$, $\max|\langle u,w\rangle|\approx 0.908044$). Only **2** distinct pairs are certified.
2. **C++ soundness bug** (`verify_exact_cpp.cpp:1004-1014,1168-1280`): `parse_int_poly` omits homogeneity (`sum(exp)==deg`). Adding $100x_0^3(4-\sum_{i=0}^4 x_i)$ to $I_4$ on $S^8$ vanishes on $\Delta_{5,4}$ yet shifts the sphere root to a **non-$5$-design** ($I_4(x^*)=2.538\ne 0$); `./verify_exact_cpp` accepts it (`rc=0`, `M4`).
3. **Theorem 3 completeness gap** (`PROOF.md:113-121`; `verify_exact_python.py:462-563`; `verify_exact_cpp.cpp:1494-1696`): Elimination divides by $x_0,3e_1$ without ruling out $x_0=0,e_1=0,D=0$ or positive-dimensional components. (Independent Gröbner check gives $V(I_4,I_{6,1},I_{6,2},x_0)=\emptyset\subset\mathbb{P}^3_{\mathbb{C}}$, proving $0$-dimensionality and Bézout completeness $4\cdot 6\cdot 6=144$.) Neither verifier links `krawczyk_orbits` to $P_{48}$ or checks stabilizer $\langle d(\iota)\rangle$ on Orbits #2–#8.
4. **Verifier blind spots** (`verify_exact_python.py:858-930`; `verify_exact_cpp.cpp:1500-1502,1908-2125`): Neither asserts pairwise orbit/pair distinctness (`M1`: $12$ copies of Orbit #0 pass both), separation/$C_{t+1}>0$ beyond index `0`, `d==(p+1)/2` (`M2b`), or required `P48_e1_coeffs_asc` (`M6`). C++ also skips `total_points` (`M2`), `Q24!=0` (`M3`), and $C_{t+1}>0$ (`M5`, unimplemented comment line 1948).
5. **Downward-rounded bounds & minor slips**: `PROOF.md:17,125,131-132` reports $\delta\le 4.956\times 10^{-61}$ (exact $4.9563\times 10^{-61}$), $\delta\le 4.875\times 10^{-61}$ ($4.8755\times 10^{-61}$), $\kappa\le 7.126\times 10^{-22}$ ($7.1264\times 10^{-22}$). `PROOF.md:83` misstates $\ell$-cancellation at $k=4$ (cancels per even $h_{2k}$, not between $\mathrm{Sym}^4,\mathrm{Sym}^6$); `PROOF.md:100-103` omits extending $\sigma_r$ to fix $\sqrt{2},i$.
6. **Citation & prior-art defects**: `PROOF.md:37` conflates Nozaki–Sawa Ex. 4.9 ($3$-$(7,\{4,3\},1)$ cubature) with Mohammadpour–Waldron §5 Table ST 36 ($W(E_7)$ $56+126$); `PROOF.md:43` misdescribes Bajnok `1512.02991v1` ($t$-free sets, $t\le 3$), de la Harpe–Pache–Venkov `math/0505510v3` (includes odd $n=23$), and Tanino et al. `2501.11437v2` Remark 4.5 (Mathematica search, weighted designs); `PROOF.md:44` misstates Womersley Table 10 ($S^3$ only); `PROOF.md:17,133` omits Goethals–Seidel (1981) for the $60$-pt $A_5$ $9$-design on $S^2$; §1 omits $9$-design prior work and DGS bounds ($420,990$).
7. **Release format** (`PROOF.md:4-5,113-133,182-193`; `verify_exact_cpp.cpp:2134`; `test_tamper.py:22`): Hardcoded local absolute paths and internal path identifiers; missing author, affiliation, AI disclosure (`WRITING_STANDARD.md §11`).

## Required Changes

1. Update `cert_p13_s6_2orbit_9design.json` and `PROOF.md:17,131` to **2** distinct pairs (or certify a distinct third).
2. Assert `sum(exp)==P.deg` in `verify_exact_cpp.cpp:1004-1014`; add `M4` to `test_tamper.py`.
3. Add $x_0=0$ emptiness + Bézout $144$-point completeness to Theorem 3 and verify in code.
4. Assert pairwise distinctness, separation, $C_{t+1}>0$ on **all** orbits/pairs, metadata (`d,m,total_points,orbit_size,antipodal_lines`), `Q24!=0`, mandatory `P48`, and `p=13` Krawczyk-to-$P_{48}$ matching in both verifiers.
5. Round $\delta,\kappa$ upper bounds upward; fix `PROOF.md:83,100-103`.
6. Fix all six citation errors, credit Goethals–Seidel (1981), add $9$-design prior-work/DGS comparisons, and pass `cite_check.py`.
7. Strip local absolute paths and internal IDs; add author, affiliation, AI disclosure.

## Prior-Art Findings (2026-12-06)

All $14$ arXiv IDs and `doi:10.5802/alco.213` resolve. Primary HTML/TeX confirmed Delchev–Yordanov ([arXiv:2610.12767v1](https://arxiv.org/abs/2610.12767v1), Tables 2–3: $5{,}400$ on $S^6$, $2{,}400$ on $S^8$), Bondarenko–Mitin ([arXiv:2611.26879v1](https://arxiv.org/abs/2611.26879v1), Thm. 1: $p\ge 29$), Xiang ([doi:10.5802/alco.213](https://doi.org/10.5802/alco.213), Thm. 1.1(iii): $S^d,d\ge 7$), and Goethals–Seidel (1981, *The Geometric Vein*, pp. 203–218: $60$-pt $A_5$ $9$-design). No smaller explicit equal-weight $7$-design on $S^6$ or rival Zenodo record (`site:zenodo.org`) was found (OpenAlex/Zenodo APIs returned 429/504).

## Replays (a scratch directory, M5 Max)

- `prove_molien_family_law.py`: `rc=0`, `2.90 s` (`20/20` primes).
- `verify_exact_python.py`: `rc=0`, `16.52 s` (`PASSED ALL CHECKS`).
- `verify_exact_cpp.cpp` (`-O3 -std=c++17 -Wall -Wextra -Werror`, 0 float tokens): `rc=0`, `111.52 s` (`PASSED ALL CHECKS`).
- `test_tamper.py`: `rc=0`, `43.60 s` (`8/8` caught).
- Exploits `M1–M6`: `M1,M2b,M6` escaped both (`rc=0`); `M2,M3,M4` (non-$5$-design), `M5` escaped C++ (`rc=0`).
- `claim_check.py`: `0 BANNED, 3 REVIEW`. `cite_check.py`: `UNCHECKED: 15` (SSL; all $15$ verified via `curl`).
