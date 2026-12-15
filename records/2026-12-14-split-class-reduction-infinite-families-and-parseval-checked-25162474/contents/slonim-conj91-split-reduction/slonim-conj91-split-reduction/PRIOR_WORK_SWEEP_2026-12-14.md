# Prior-work sweep: slonim-conj91-split-reduction

Date: 2026-12-14.
Scope: Prior-work and scoop check for the exact split-class multiplicity reduction of Conjecture 9.1 of Slonim (arXiv:2612.02906v2, Section 9.2) on split staircase characters $U^\pm$ of $A_{m(m+1)/2}$, unconditional infinite families (nontrivial $|\chi^\nu(h(\rho_m))| \le 1$, all nontrivial hooks, and all nontrivial $\ell(\nu) \le 4$ or $\nu_1 \le 4$), Parseval-checked verification for nontrivial irreps across $3 \le m \le 13$, and conditional hook-wrapping reduction.

## Reproducibility note

The automated multi-database search and the live online API follow-up queries below (arXiv boolean API, OpenAlex single-work API, Semantic Scholar Graph API, Zenodo REST API, DataCite API, GitHub REST API, and web search) were executed externally on 2026-12-14 and are recorded here as a dated snapshot; they are not offline-reproducible from this archive.

---

## Part 1 — Automated Multi-Database Search (2026-12-14)

Queries run across arXiv (phrase), OpenAlex (search, citers, author later works), and Zenodo (DataCite):
- `'Slonim Saxl Conjecture alternating'`
- `'alternating Saxl conjecture staircase'`
- `'split staircase representation alternating group tensor'`
- `'Kronecker coefficient staircase hook'`
- `'Murnaghan-Nakayama staircase principal hooks'`
- `'universal tensor square alternating group'`
Sources tracked: `2612.02906v2`, `1704.00707v1`, `1209.1768v1`, `1304.0738v2`, `1410.6549v2`.

**Channels that returned HTTP 429 or errors during the initial API pass (closed via manual follow-up in Sections S1--S5 below):**
- OpenAlex keyword searches (6 queries): HTTP 429 Too Many Requests.
- OpenAlex `cites:` and author later works for `2612.02906v2`, `1704.00707v1`, `1209.1768v1`, `1304.0738v2`, `1410.6549v2`: HTTP 429 Too Many Requests (plus `author.id = null` for first author G. Heide of `1209.1768v1`).

**Initial API hits:**
- arXiv phrase searches: 0 hits across all 6 queries.
- Zenodo (DataCite): 30 raw hits; the only relevant records are our own prior Zenodo publication `doi:10.5281/zenodo.25149199` (concept `doi:10.5281/zenodo.25149198`, 2026-12-13, *Universal Tensor Squares for All Alternating Groups Aₙ (n ≥ 5), with a Re-Verification of the Sporadic Simple Groups*), which proves universal tensor squares for $A_n$ ($n \ge 5$) using **non-self-conjugate** Specht module restrictions $\operatorname{Res}_{A_n}^{S_n}(S^{\mu_n})$ ($\mu_n \neq \mu_n'$), not the split staircase representations $U^\pm$ of Conjecture 9.1 of Slonim (2026). All remaining DataCite hits are unrelated physics/ML/social-science records.

---

## Part 2 — Manual Online Follow-Up Closing All Channels (2026-12-14)

### S1. arXiv Boolean API Searches
1. `(all:Saxl AND all:conjecture)` (sorted by submittedDate descending, top 20):
   - `arXiv:2612.02906v2` (2026-12-01 / v2 2026-12-03) *The Saxl conjecture* — Zachary Slonim (source stating Conjecture 9.1; notes computations for $3 \le m \le 10$).
   - `arXiv:2609.01367v1` (2026-09-01) *Common neighbour conjectures for Saxl graphs fail at every base size* — Aluna Rizzoli, Adam R. Thomas (unrelated Saxl graphs of permutation groups).
   - `arXiv:2512.22461v3`, `2512.22459v2`, `2512.22456v2` (Burness–Giudici conjecture on primitive groups — unrelated).
   - `arXiv:2512.15035v2` (2025-12-17) *Staircase Minimality and a Proof of Saxl's Conjecture* — Soong Kyum Lee (symmetric group $S_{N_m}$ only).
   - `arXiv:2511.22856v3` (2025-11-28) *Algebraic Obstructions and the Collapse of Elementary Structure in the Kronecker Problem* — Soong Kyum Lee.
   - `arXiv:2511.03484v3` (2025-11-05) *The problem of deciding the positivity of Kronecker coefficients and Saxl conjecture* — Mahdi Ebrahimi.
   - `arXiv:2409.17540v1` (2024-09-26) *Spin Representations of Finite Coxeter Groups and Generalisations of Saxl's Conjecture* — Yutong Chen, Felix Gu, Will Osborne.
   - `arXiv:2312.09157v3` (2023-12-14 / v3 2025-05-07) *Saxl conjecture and the tensor square of unipotent characters of GL(n,q)* — Emmanuel Letellier, GyeongHyeon Nam.
2. `(all:Kronecker AND all:staircase AND all:alternating)`:
   - `arXiv:1704.00707v1` (2017-04-03) *Critical classes, Kronecker products of spin characters, and the Saxl conjecture* — Christine Bessenrodt.
   - `arXiv:1612.07011v1` (unrelated numerical linear algebra).
3. `(all:Slonim AND all:Saxl)`:
   - `arXiv:2612.02906v2` only (1 hit).
4. Checked `arXiv:2611.11593v1` (Zachary Slonim, *Kronecker coefficients of large degree and Littlewood–Richardson inequalities*, Nov 2026) directly in LaTeX source: 0 occurrences of alternating groups or $A_n$.

### S2. OpenAlex Single-Work Lookups & Semantic Scholar Citation Graph (2024--2026 Citers)
Because OpenAlex returned HTTP 429 on bulk `filter=cites:` and `search=` list endpoints on 2026-12-14, we verified exact citation counts via OpenAlex single-work lookups and retrieved all 2024--2026 citing works via the Semantic Scholar Graph API:
- **Slonim (2026), `arXiv:2612.02906v2`:** OpenAlex `W7242346399`, `cited_by_count = 0` (zero indexed citations as of 2026-12-14).
- **Bessenrodt (2018), `doi:10.5802/alco.18` / `arXiv:1704.00707v1`:** OpenAlex `W2604316676` (11 citations); Semantic Scholar (12 citations, 2 from 2024--2026): `arXiv:2612.02906` (Slonim 2026) and `arXiv:2510.02147` (RoCK blocks of double covers, unrelated to Conjecture 9.1).
- **Heide–Saxl–Tiep–Zalesski (2013), `doi:10.1112/plms/pds062` / `arXiv:1209.1768v1`:** OpenAlex `W1986361427` (55 citations); Semantic Scholar (53 citations, 19 from 2024--2026): includes `arXiv:2612.02906` (Slonim 2026), `arXiv:2609.17319` (Monteiro–Stasinski, $\mathrm{GL}_n(q)$), `arXiv:2512.14381` (dihedral branching coefficients). None except Slonim (`arXiv:2612.02906`) addresses split staircase squares on $A_{N_m}$.
- **Pak–Panova–Vallejo (2016), `doi:10.1016/j.aim.2015.11.002` / `arXiv:1304.0738v2`:** OpenAlex `W2963488997` (43 citations); Semantic Scholar (46 citations, 8 from 2024--2026): `arXiv:2612.02906`, `arXiv:2611.11593`, `arXiv:2610.18377`, `arXiv:2609.17319`, `arXiv:2604.23286`, `arXiv:2511.03484`, `arXiv:2509.11778`, `arXiv:2407.04054`. None except Slonim (`arXiv:2612.02906`) addresses Conjecture 9.1.
- **Pak–Panova (2017), `doi:10.1016/j.jcta.2016.10.004` / `arXiv:1410.7087v3`:** Semantic Scholar (35 citations, 7 from 2024--2026): `arXiv:2612.02906`, `arXiv:2611.11593`, `arXiv:2610.18377`, `arXiv:2610.26878`, `arXiv:2609.23779`, `arXiv:2511.03484`, `arXiv:2511.02312`. Primary source inspected verbatim: proves $g(\mu, \mu, \lambda) \ge |\chi^\lambda(h(\mu))|$ (Theorem 1.1) via $m_{\mu+} - m_{\mu-} = \chi^\lambda(h(\mu))$ (Section 3), without deriving the four-case closed-form $A_n$ multiplicity formulas for $(U^\pm)^{\otimes 2}$ and $U^+ \otimes U^-$ or the strict-inequality equivalence $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$.
- **Ikenmeyer (2015), `doi:10.1016/j.disc.2015.04.027` / `arXiv:1410.6549v2`:** OpenAlex `W1646045684` (27 citations); Semantic Scholar (30 citations, 7 from 2024--2026): `arXiv:2612.02906`, `arXiv:2611.11593`, `arXiv:2511.03484`, `arXiv:2509.11778`, `doi:10.5802/alco.434`, `arXiv:2504.15413`, `arXiv:2407.04054`.
- **Pak–Panova–Yeliussizov (2019), `doi:10.1016/j.jcta.2019.01.008` / `arXiv:1804.04693v2`:** OpenAlex `W2964129751` (41 citations); Semantic Scholar (42 citations, 11 from 2024--2026): none addresses Conjecture 9.1 or split staircase characters of $A_{N_m}$.

### S3. Zenodo REST API Quoted Searches
- `"Slonim"`: 42 records (0 mathematical representation theory records).
- `"Conjecture 9.1"`: 9 records (none related to symmetric/alternating groups or Kronecker coefficients).
- `"Saxl conjecture"` (16 records) and `"Saxl's conjecture"` (1 record) and `"staircase" AND "alternating group"` (2 records): the only relevant record is our own prior publication `doi:10.5281/zenodo.25149199` (non-self-conjugate $A_n$ witnesses for HSTZ). All other hits are Saxl graphs of diagonal permutation groups or unrelated fields.

### S4. GitHub REST API Searches
- Repositories matching `Saxl conjecture` (4 total):
  - `alunik/common-neighbour-conjecture` (Saxl graphs of permutation groups, unrelated).
  - `keithadler/saxl-lean` (updated 2026-12-02): Lean 4 formalization of Saxl's conjecture for symmetric groups $S_{N_m}$ ($m \le 4$ independently, vendoring OpenAI's $S_{N_m}$ proof). Does not address $A_{N_m}$ or Conjecture 9.1.
  - `d3v1nmb/TensorProductAnalysis` (2022, unrelated).
  - `chlee-0/hstz-alternating-groups` (updated 2026-10-17): Lean 4 formalization of HSTZ for $A_n$ ($n \ge 5$) using non-self-conjugate Specht module restrictions ($n \ge 16$) and finite certificates ($5 \le n \le 15$). Does not address split staircase characters $U^\pm$ or Conjecture 9.1.
- Repositories matching `2612.02906`: 0 results.
- Issues/PRs matching `repo:google-deepmind/formal-conjectures Saxl`: 1 open PR (`#7776`, adding the symmetric-group Saxl conjecture statement from OpenAI's preprint; does not mention $A_{N_m}$ or Conjecture 9.1).
- Issues/PRs matching `Slonim Saxl`: 0 results.

### S5. Web Search Summary
Targeted web queries for `"Conjecture 9.1" Slonim "Saxl"`, `"alternating" "Saxl conjecture" staircase`, `"Pak" "Panova" "Yeliussizov" "Saxl" Kronecker staircase`, and `Murnaghan-Nakayama staircase alternating group` returned only `arXiv:2612.02906` itself, general background on Saxl's conjecture for $S_n$, and classical references.

---

## Search Conclusion

While the individual split-class character equations and parity law appearing in Theorem 1 are already established case-by-case in the alternating-group literature—specifically Bessenrodt–Kleshchev (1999, `doi:10.2140/pjm.1999.190.201`, Lemmas 5.3–5.4) for split equalities, Bessenrodt–Behns (2004, `doi:10.1016/j.jalgebra.2004.03.028`, proof of Corollary 3.2, read via the authors' open-access preprint) for the self-constituent multiplicities and $g(\lambda, \lambda, \lambda) \equiv 1 \pmod 4$, Pak–Panova–Vallejo (2016, `arXiv:1304.0738v2`, Lemma 1.3 and Section 9), Pak–Panova (2017, `arXiv:1410.7087v3`, Theorem 1.1, Section 3, and eq. (3.1)), Bessenrodt (2018, `doi:10.5802/alco.18` / `arXiv:1704.00707v1`, Lemma 2.3, Proposition 3.1, Remark 4.5, and Section 4), Homma (2022, `doi:10.15488/11891`, Lemma 17.1) for the explicit unsplit formulas for arbitrary self-conjugate inputs, and Bessenrodt–Bowman (2023, `arXiv:2202.03066v3`, Theorem 6.1 and Corollary 6.2) for the staircase parity law—and our elementary hook-packing bound $r \le \lfloor N / L \rfloor$ is a weaker special case of Fan–Yang–Yu (2013, `doi:10.37236/2991`, Theorem 3.1), we found no prior preprint, paper, Zenodo record, or public repository combining these identities into the strict-inequality criterion $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ for Conjecture 9.1 of Slonim (2026), proving Conjecture 9.1 unconditionally on the infinite families ($|\chi^\nu(h(\rho_m))| \le 1$, all nontrivial hooks, and all nontrivial $\ell(\nu) \le 4$ or $\nu_1 \le 4$), certifying Conjecture 9.1 on all nontrivial irreps beyond $m = 10$ (here $3 \le m \le 13$, up to $A_{91}$), or proving the conditional hook-wrapping reduction `(B)`. Slonim (`arXiv:2612.02906v2`, Theorem 1.1, Main Lemma 1.2, Section 4, Lemmas 4.1–4.4, eq. (4.1), using Brown–van Willigenburg–Zabrocki, `doi:10.2140/pjm.2010.248.31`, Cor. 4.1 / `arXiv:0809.3469v1`, Cor. 5.1) supplies the cyclic polytabloid framework. This is not a claim of priority.
