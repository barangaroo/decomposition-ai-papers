# Prior-work sweep: two-error-ordinary-tensor-rank

Date: 2026-12-14.
Tools: automated prior-work sweep script `prior_work.py` (arXiv API, OpenAlex API, Zenodo via DataCite API), supplemented by direct Zenodo REST API (`zenodo.org/api/records`), GitHub REST API (`api.github.com`), Crossref API (`api.crossref.org`), and web search.
Note: External online API queries were executed on 2026-12-14 and are not offline-reproducible.

## Summary of findings

We searched for prior proofs or constructions overlapping any of the four main theorem groups in this preprint:
1. Two-error ordinary tensor rank thresholds for $D_h(2)$ (monomial $1/h$ vs. general $1/2$ via Chebyshev–Pell recurrence, $h=3$ finite-precision error lower bound), $D_h(n)$, and $\langle 2,2,2\rangle$ ($R_\otimes = 1, 2$ at $\rho = 1/8, 1/4$ and $3 \le R_\otimes \le 4$, $4 \le R_\otimes \le 6 < 7$ at $\rho = 1/2, 3/4$);
2. Composite-denominator simultaneous cut classification for $p = 2^e r$, $p = 2^e 3^f$, and $p = 2^e \cdot 3 \cdot 5$ via block-circulant partial-transpose invariance, recursive totally unimodular Grassmann duality, and the polynomial band class $\mathcal{R}_r(N)$;
3. Dedekind-domain multi-prime rank bounds, semilocal PID + CRT lifting without asymptotic class-group excess, Steinitz product identity $\operatorname{st}(M_Z)\operatorname{st}(N_Z) = [\mathfrak{p}]^{br}[\mathfrak{A}(Z)]$, small-precision $\mathbb{Z}[i]$ vs. $\mathbb{Z}[\sqrt{-5}]$ separation, and coprime multi-prime integer constructions;
4. Fixed-point Ring-MPC fractional-ratio Beaver-triple compression over $\mathbb{Z}/2^m\mathbb{Z}$ with an entry-magnitude lower bound on rank-deficient integer factorizations, and digitally quantized modulo-ADC low-rank anti-aliasing / single-fold rank-collapse witnesses.

No earlier proof or construction covering any of these results was found across arXiv, OpenAlex, Crossref, Zenodo (including open-access Dec 12–14, 2026 records), GitHub (including `openai/math` and `Foundation-0`), or web search.

## Closely related works checked and distinguished

- **OpenAI (2026-12-11), *Arithmetic tensor geometry*** (`github.com/openai/math`, commit `0a7d702`, Theorem 2.1, p. 6): proves the general-$\epsilon$ flattening-rank lower bound for $Y = Z + G + E$. Does not study ordinary tensor rank thresholds for $D_h(n)$ or $\langle 2,2,2\rangle$, simultaneous multi-cut attainment for composite denominators, Dedekind $\mathcal{O}_K$ Steinitz obstructions, Ring-MPC, or quantized modulo-ADCs.
- **Pullagurla (2026-12-12), `doi:10.5281/zenodo.25135691`** (`[P26a]`): our prior record determining one-cut flattening rank in an error window, the limiting law, and simultaneous cut saturation for prime $p$, $p = 2^k$, $a \in \{1, p-1\}$, and $p \le 13$ (six computer-checked matrices at $p \in \{9, 10\}$), plus the $D_3(4)$ Pareto frontier. Leaves open ordinary tensor rank, composite $p \ge 14$, Dedekind domains, coprime $(D, Q)$, and Ring-MPC / modulo-ADC applications. OpenAlex reports 0 citers as of 2026-12-14.
- **Pullagurla (2026-12-06, `doi:10.5281/zenodo.24889274` `[P26b]`; 2026-12-07, `doi:10.5281/zenodo.24910429` `[P26c]`)**: our prior records on De Groote integral equivalence / Steinitz obstructions and PID bilinear multiplication rank of orders (exact arithmetic, without the two-error $(Z, G, E)$ model).
- **Dec 12–14, 2026 Zenodo records mentioning *Arithmetic tensor geometry* or two-error tensor models:**
  - `doi:10.5281/zenodo.25145386` (Wu & Peng, 2026-12-13): *Two-Error Stability for Abelian Code Tensors, Multipartite SLOCC Strong Converses and Rate Separations, and a Sharp Walsh–Hadamard Rank Phase Transition* — studies two-error Gaussian-cut stability for abelian code tensors, SLOCC strong converses, and Walsh–Hadamard rank phase transitions; does not address ordinary tensor rank of $D_h(n)$ or $\langle 2,2,2\rangle$, simultaneous composite cuts, Dedekind $\mathcal{O}_K$ Steinitz obstructions, Ring-MPC, or modulo-ADCs (cited as `[WP26]` in the preprint).
  - `doi:10.5281/zenodo.25161515` (Higuchi, 2026-12-13): arithmetic circuit lower bounds for the square cluster state in Gaussian norm — unrelated.
  - `doi:10.5281/zenodo.25169715` (Kupitz, 2026-12-13): placed tensors vs. non-monotone Boolean DAGs — unrelated.
  - `doi:10.5281/zenodo.25166201` (Tomar, 2026-12-13): Euclidean prices for tensors and graphs (Strassen's asymptotic rank conjecture) — unrelated.
  - `doi:10.5281/zenodo.25156669` (Kojima, 2026-12-13): undergraduate textbook *Introduction to Tensor Geometry* — unrelated.
- **GitHub parallel computational PRs (2026-12-12):**
  - `Foundation-0/math0#91` (2026-12-12) and `Foundation-0/ground0#42` (2026-12-12): compute finite single-cut witnesses for `thm:robust-cut-rank` (e.g., rank-32 shared-index cut at $q = 4$, relative tolerance $1/16$, hitting ranks $32, 16, 11, 8, 7$ for $b = 0, 4, 8, 12, 16$) and a finite verifier dossier `robust-cut-rank-modular-wrap/`. Neither addresses ordinary tensor rank, simultaneous composite cuts, Dedekind $\mathcal{O}_K$ Steinitz obstructions, coprime multi-prime bounds, Ring-MPC, or modulo-ADCs.
  - `openai/math` PRs #1–#8 (latest #8 on 2026-12-12): only the official December 11/12 preprint release.
- **Signal processing / cryptography citers of `[BKR21]` and `[CDE18]` (2024–2026 OpenAlex sweep):**
  - Modulo-ADC works (e.g., Bhandari–Krahmer–Poskitt 2021, Romanov–Ordentlich 2021–2022, Bernardo–Shah–Eldar 2025 `doi:10.1109/tsp.2025.3598420`, Kvich–Eldar 2026, Vaghela–Appaiah–Mulleti 2026, Liang–Wahls 2026) study bandlimited/sparse/lattice recovery and quantized modulo sampling, not exact low-rank matrix aliasing bounds or single-fold rank-collapse witnesses for $I_n$.
  - SPDZ2k / ring-MPC citers (e.g., Zhou 2026 `doi:10.1609/aaai.v40i34.40132` using RMFE packing over $\mathbb{Z}_{2^k}$; Cascudo–Liu 2026; Damgård–Kolby–Orlandi 2026; Li–Liu–Xing 2026) do not use two-error low-rank matrix factorizations $UV \equiv 2^b(I_n - E) \pmod{2^m}$ for fractional-ratio fixed-point Beaver-triple compression or prove the entry-magnitude lower bound $\|B\|_\infty > 2^m - 2^{b+1}$.
- **Classical references verified via Crossref/OpenAlex:**
  - Strassen (1969, `doi:10.1007/BF02165411`): $R_\otimes(\langle 2,2,2\rangle) \le 7$.
  - Winograd (1971, `doi:10.1016/0024-3795(71)90009-7`): $R_\otimes(\langle 2,2,2\rangle) = 7$.
  - Landsberg (2006, `doi:10.1090/S0894-0347-05-00506-0`, OpenAlex 93 citers, 2024–2026 citers checked): $\underline{R}(\langle 2,2,2\rangle) = 7$.
  - Anguas–Dopico–Hollister–Mackey (2023, `doi:10.1016/j.laa.2023.01.023`, OpenAlex 9 citers, all 5 2024–2026 citers checked including `[P26a]`): rational quasi-triangularization of matrix polynomials.

## Channel log (2026-12-14)

### 1. Automated prior-work sweep (`prior_work.py`)
- **Queries run:**
  1. `"Arithmetic tensor geometry"` — arXiv: 0 hits; OpenAlex: 15 hits (none related to two-error tensor rank); Zenodo DataCite: 20 hits (checked Dec 2026 records above).
  2. `"two-error tensor rank"` — arXiv: 0 hits; OpenAlex: 15 hits (Song–Woodruff–Zhong relative-error sketching, Comon–Golub–Lim, de Silva–Lim, etc.; no overlap); Zenodo DataCite: 20 hits (no overlap).
  3. `"two-error flattening rank"` — arXiv: 0 hits; OpenAlex: 15 hits (finds our `[P26a]` `10.5281/zenodo.25135690`, 0 citers; no rival); Zenodo DataCite: 20 hits (finds our `[P26a]`; no rival).
  4. `"modulo ADC low-rank"` — arXiv: 0 hits; OpenAlex: 15 hits (Bhandari–Krahmer–Poskitt 2021, Romanov–Ordentlich 2021–2022, Bernardo–Shah–Eldar 2025, etc.; no overlap); Zenodo DataCite: 1 hit (unrelated).
  5. `"Steinitz class bilinear rank"` — arXiv: 0 hits; OpenAlex: 15 hits (finds our `[P26b]` `10.5281/zenodo.24889273`, 0 citers; no rival); Zenodo DataCite: 2 hits (our `[P26b]`).
  6. `"SPDZ2k matrix multiplication low rank"` — arXiv: 0 hits; Zenodo DataCite: 0 hits; OpenAlex returned HTTP 429 (covered via Crossref fallback below).
- **Source citation graphs checked (OpenAlex `--since 2024`):**
  - `10.5281/zenodo.25135691` (`[P26a]`): 0 citers.
  - `10.1016/j.laa.2023.01.023` (`[ADHM]`): 5 citers since 2024 (`[P26a]`, Dopico–Noferini–Zaballa 2025, Dmytryshyn–Dopico–Van Dooren 2025, De Terán–Dmytryshyn–Dopico 2024, Szymański 2024) — no overlap.
  - `10.1090/S0894-0347-05-00506-0` (`[Lan06]`): 13 citers since 2024 — no overlap.
  - `10.1109/TSP.2020.3041955` (`[BKR21]`): 50+ citers since 2025 checked — no overlap with quantized low-rank matrix aliasing.
  - `10.1007/978-3-319-96881-0_26` (`[CDE18]`): 50+ citers since 2025 checked — no overlap with fractional-ratio two-error Beaver-triple compression.
- **Rate-limited OpenAlex channels & fallbacks:**
  - OpenAlex returned HTTP 429 on `"SPDZ2k matrix multiplication low rank"` and on the 5 `"Later works of first author"` queries (after the first 10+ OpenAlex requests).
  - Polite retry checked Pullagurla's 2025–2026 works cleanly (no overlap beyond `[P26a, P26b, P26c]`).
  - Crossref API (`api.crossref.org/works`) checked `"SPDZ2k matrix multiplication low rank"`, `"two-error ordinary tensor rank"`, `"block-circulant partial transpose rank"`, and `"Steinitz class two-error rank"` — 0 overlapping works.

### 2. Zenodo REST API (`https://zenodo.org/api/records?sort=mostrecent`)
- Checked 6 queries (`"two-error" tensor rank`, `"Arithmetic tensor geometry"`, `"flattening rank" "2-adic"`, `"modulo-ADC" rank`, `"Steinitz" "bilinear" rank`, `two-error ordinary tensor rank`) sorted by `mostrecent` on 2026-12-14.
- Inspected abstracts of all Dec 12–14, 2026 records matching `"Arithmetic tensor geometry"` (`25135691`, `25161515`, `25169715`, `25166201`, `25156669`): zero overlap.

### 3. GitHub REST API (`https://api.github.com`)
- Checked `openai/math` PRs/issues (`#1`–`#8`), `Foundation-0/math0` recent PRs (`#91`–`#106`), `Foundation-0/ground0` recent PRs (`#33`–`#47`), and GitHub issue/PR searches for `"Arithmetic tensor geometry"` (93 hits, top recent hits inspected), `"two-error" "tensor"`, and `org:Foundation-0 ("flattening" OR "tensor rank")` (14 hits inspected).
- Noted parallel single-cut computational PRs `Foundation-0/math0#91` and `Foundation-0/ground0#42` (2026-12-12); zero overlap with our theorems.

### 4. Web search
- Queried `"Arithmetic tensor geometry" OpenAI 2026 "tensor rank" OR "flattening rank"` and `"two-error" "ordinary tensor rank" OR "Steinitz" "modulo-ADC" "SPDZ2k"` on 2026-12-14: no overlapping preprints, blog posts, or repositories found.
