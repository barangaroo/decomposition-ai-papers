# Prior-work sweep: weyl-wreath-universal-tensor-squares

Date: 2026-12-14. Tool: automated multi-database literature search script supplemented with live online API and web queries executed on 2026-12-14.
Queries: `universal tensor square hyperoctahedral`, `universal tensor square Weyl group`, `universal tensor square wreath product`, `Saxl conjecture hyperoctahedral`, `Saxl conjecture Weyl group`, `tensor square contains every irreducible character wreath`, `tensor square complex reflection group`, `Kronecker coefficients hyperoctahedral group`, plus targeted boolean queries on arXiv, Crossref, Semantic Scholar, Zenodo (DataCite), Hexagon Math, GitHub, and web search.
Sources tracked: `10.1112/plms/pds062` (HSTZ13), `10.1016/j.aim.2015.11.002` (PPV16), `10.1090/btran/70` (BBS21), `10.1016/j.disc.2015.04.027` (Ike15), `10.1007/s10801-016-0700-z` (LS17), `10.1007/s00208-022-02532-3` (Sel24), `arXiv:2409.17540` (CGO24), `arXiv:2609.17319` (MS26), `arXiv:2612.02906` (Slo26).

> **Reproducibility note (external live API queries):** This log records live online API and web queries executed on **2026-12-14** (using Python 3.12.13 / OpenSSL 3.5.6). Because live remote APIs evolve over time and raw JSON payloads are not archived offline, the live query results below are **externally checked on 2026-12-14** rather than offline-reproducible from this archive; exact query endpoints and terms are recorded so any reader can re-query them directly.

---

## 1. Automated Multi-Database Run (2026-12-14)

- **Queries executed:** 8 phrases across arXiv API, OpenAlex, and Zenodo (DataCite), plus 4 source-citation/later-works lookups (`10.1112/plms/pds062`, `10.1016/j.aim.2015.11.002`, `10.1090/btran/70`, `2612.02906`).
- **Automated hits returned:** 40 (all on Zenodo/DataCite; 0 relevant matches on Weyl/wreath universal tensor squares; arXiv exact-phrase queries returned 0 hits on the first 7 queries).
- **Channels that errored during the automated pass (closed via manual follow-up in Sections 2--7 below):**
  - OpenAlex `/works?search=` and `/works?filter=cites:` returned `HTTP 429` (`Insufficient budget` on the shared-IP free daily budget; single work lookups succeeded and confirmed citation counts: `W1986361427` HSTZ13 = 55, `W2963488997` PPV16 = 43, `W4205326399` BBS21 = 15, `W1646045684` Ike15 = 27, `W2270940013` LS17 = 16, `W4311845489` Sel24 = 9, `W7213473469` MS26 = 0, `W7242346399` Slo26 = 0).
  - arXiv API hit `HTTP 429` on the 8th query (`Kronecker coefficients hyperoctahedral group`).

---

## 2. arXiv Direct Search & Full-Text Inspection (2026-12-14)

Direct queries on `https://arxiv.org/search/` (all fields) plus web `site:arxiv.org` queries:

- `"tensor square" hyperoctahedral`: **0 hits**.
- `"tensor square" "Weyl group"`: **0 hits**.
- `"tensor square" "wreath product"`: **1 hit** (`arXiv:2306.00878`, *Fusions of the Tensor Square of a Strongly Regular Graph*, unrelated).
- `"Saxl" "Weyl"`: **0 hits** via exact search; boolean/web search returned **`arXiv:2409.17540v1`** (Y. Chen, F. Gu, and W. Osborne, *Spin Representations of Finite Coxeter Groups and Generalisations of Saxl's Conjecture*, submitted 2024-09-26).
- `"Saxl" hyperoctahedral`: **0 hits**.
- `"Saxl" "wreath product"`: **1 hit** (`arXiv:1003.2272`, *On imprimitive rank 3 permutation groups*, unrelated).
- `"universal tensor square"`: **0 hits**.
- `"tensor square" "complex reflection"`: **0 hits**.

### Full TeX Reading of Closely Related arXiv Preprints

1. **Y. Chen, F. Gu, and W. Osborne (`arXiv:2409.17540v1`, 2024-09-26), *Spin Representations of Finite Coxeter Groups and Generalisations of Saxl's Conjecture*:** Full LaTeX source (`main.tex`, 1,786 lines) downloaded and read verbatim.
   - **What it actually studies:** Formulates Lie-theoretic generalizations of Saxl's conjecture to Weyl groups $W$ and finite Coxeter groups using Pin-cover spin representations and Lusztig families, where $\mathcal{O}$ denotes the unique minimal solvable nilpotent orbit of the associated simple Lie algebra $\mathfrak{g}$ and $d(\mathcal{O})$ its Spaltenstein dual: Conjecture 4.3 takes the tensor square of the **reducible direct sum** over all Lusztig families $F$ with $\mathcal{O} \ge \mathcal{O}_F \ge d(\mathcal{O})$, Conjecture 4.6 takes the square of the direct sum $(\bigoplus_{\sigma \in F} \sigma)^{\otimes 2}$ over the single Lusztig family $F$ attached to $\mathcal{O}_F = \mathcal{O}$ under the self-dual hypothesis $\mathcal{O}_F = d(\mathcal{O}_F)$, and Conjecture 7.5 sums over all good families of a finite Coxeter group $W$ (reducible sums are necessary to cover all of $\operatorname{Irr}(W)$ when $Z(W) \neq \{1\}$, since no single real irreducible character's square can cover characters nontrivial on $Z(W)$).
   - **What it proves:** Verifies Conjecture 4.6 for the exceptional Weyl groups $G_2, F_4, E_6, E_7, E_8$ (Proposition 4.8) and Conjecture 7.5 for non-crystallographic Coxeter groups (Section 7); proves partial exterior-power / $\mathbb{S}_{[(2^r,1^s)]}V$ constituent inclusions for types $C$ and $D$ (Corollaries 4.12--4.14, 4.17, 4.19); characterizes cuspidal families via Pin-cover spin representations (Theorem 5.1); and in **Section 6 (Lemmas 6.1 and 6.3)** shows that *assuming* Saxl's conjecture for type $A$, $\sigma_{(\rho_k,\rho_k)}^{\otimes 2}$ in $W(C_{k(k+1)})$ and $\sigma_{(\rho_k,\rho_{k-1})}^{\otimes 2}$ in $W(D_{k^2})$ cover all characters of the form $(\nu, \varnothing)$ and $(\varnothing, \nu)$ (characters obtained from $S_n$ by inflation for $(\nu, \varnothing)$ and by twisting with $\varepsilon_2$ for $(\varnothing, \nu)$: the extremal sectors $j \in \{0, m\}$ in type $C$, and the single uncoupled sector $j = 0$ in type $D$, where swapped labels coincide).
   - **Distinction from our work:** Does **not** classify or prove single-irreducible-character universal tensor squares for any projective Weyl group ($PB_{2m}, PB_{2m}^+, PD_{2m}, D_{2m+1}$) or wreath quotient $(C_r \wr S_n)/Z$ or $G(r, p, n)/Z$, does not treat intermediate coupled Mackey sectors ($1 \le j \le m - 1$), and does not prove our exact obstructions or infinite families. Properly cited and contrasted in our Introduction.
2. **R. Kundu and P. Ray (`arXiv:2501.04432v1`, 2025-01-08), *A Relationship Between Character Values Of Wreath Products And The Symmetric Group*:** Full TeX read; extends Lübeck--Prasad (2021) and Adin--Roichman to character values of $G \wr S_n$ on diagonal elements $(a,\dots,a;\pi)$ via $r$-quotients of $S_{rn}$. Does not study tensor squares or universal characters.
3. **P. Singla (`arXiv:2509.11778v1`, 2025-09-14), *Introduction to finite Coxeter groups and their representations*:** Full TeX inspected; introductory lecture notes on finite Coxeter groups and their representations; no results on universal tensor squares.
4. **Z. Slonim (`arXiv:2612.02906v2`, 2026-12-03), *The Saxl conjecture*:** Full TeX (`saxl.tex`) read verbatim. Exposition of OpenAI's cyclic-polytabloid proof of Saxl's conjecture for $S_{N_m}$; cites Chen--Gu--Osborne (`arXiv:2409.17540`) in Section 1 for Coxeter-group Lusztig-family generalizations and discusses the alternating group $A_n$ in Section 9.2; no results on $PB_n, B_n^+, D_n, PD_n$, or $(C_r \wr S_n)/Z$.
5. **N. Monteiro and A. Stasinski (`arXiv:2609.17319v1`, 2026-09-15), *A tensor square theorem for characters of $\mathrm{GL}_n(q)$*:** Proves that a single irreducible character of $\mathrm{GL}_n(q)$ has tensor square covering all central-trivial irreducible characters $\operatorname{Irr}(\mathrm{PGL}_n(q))$ (Theorem 3.4); does not treat Weyl groups or wreath products.

---

## 3. Citation-Graph Audit (Semantic Scholar + OpenAlex, 2026-12-14)

Because OpenAlex's search/filter endpoint hit the shared-IP free daily budget (`HTTP 429`), citation graphs were audited directly via **Semantic Scholar Graph API** (`api.semanticscholar.org/graph/v1/paper/.../citations`) alongside OpenAlex work-record checks:

- **Citers of HSTZ13 (`10.1112/plms/pds062`, OpenAlex `W1986361427`, 55 total):** Semantic Scholar returned 50 citers (all 2020--2027 entries inspected: Cossey--Navarro--Tiep 2026, Slonim `2612.02906`, Schroeder `2609.26464`, Monteiro--Stasinski `2609.17319` & `10.1016/j.jpaa.2026.108263`, Dolfi--Tiep--Zeng `2607.01706`, Dietzel--Roelants `2605.30408`, Nam `2605.26963` & `2512.01432`, Lee `2601.01379`, Velmurugan `2512.14381`, Ebrahimi `2511.03484`, Zalesski `2509.24018`, Adin--Roichman--Tsilevich `2509.12904`, Letellier--Nam `10.5802/alco.434`, Piterman--Roelants `2507.17902`, Tiep--Zalesski `2503.11542`, Kundu--Velmurugan `2407.04054`, Ayyer--Dey--Paul `2406.06036`). Zero overlap with projective Weyl or wreath universal tensor squares.
- **Citers of PPV16 (`10.1016/j.aim.2015.11.002`, OpenAlex `W2963488997`, 43 total):** Semantic Scholar returned 46 citers (2021--2026 inspected: Slonim `2612.02906` & `2611.11593`, Ai--Mu--Zhu `2610.18377`, Monteiro--Stasinski `2609.17319`, Campbell `2604.23286`, Ebrahimi `2511.03484`, Singla `2509.11778`, Kundu--Velmurugan `2407.04054`, Zhao `2309.00764`, Bessenrodt--Bowman `10.5802/alco.294`, Panova `2306.17511` & `2305.02553`, Ikenmeyer--Pak--Panova `2207.05423`, Pak--Panova `2207.02561`, Harman--Ryba `2206.13769`, Sellke `2103.11048`). Zero overlap.
- **Citers of CGO24 (`arXiv:2409.17540`):** Semantic Scholar returned 1 citer (`arXiv:2612.02906`, Slonim 2026). Zero overlap.
- **Citers of LS17 (`10.1007/s10801-016-0700-z`) & Sel24 (`10.1007/s00208-022-02532-3`):** Checked via Semantic Scholar (0 and 1 recent citers returned; BBS21 and Ike15 hit the Semantic Scholar burst rate limit and are covered via arXiv, Crossref, Zenodo/DataCite, GitHub, and web search below).

---

## 4. Crossref Bibliographic Sweep (2026-12-14)

Direct `api.crossref.org/works?query=...` across 6 queries:

- `Saxl conjecture hyperoctahedral Weyl group`: Ikenmeyer (2015), Harman--Ryba (2023), Bessenrodt (2018), Li (2021), Bessenrodt--Bowman (2023), Tomlin (hyperoctahedral group algebra decomposition) — **0 hits** on Weyl/wreath universal tensor squares.
- `universal tensor square Weyl group wreath product`: **0 relevant hits**.
- `tensor square contains every irreducible character wreath`: Chimpinde--Hegedus (2018), Zhmud (2010) — **0 relevant hits**.
- `tensor square hyperoctahedral group irreducible character`: Bergeron--Biagioli (2006, *Tensorial Square of the Hyperoctahedral Group Coinvariant Space*, `10.37236/1064`, coinvariant space, not irreducible characters), Lübeck--Prasad (2021, `10.1016/j.jcta.2020.105368`) — **0 relevant hits**.
- `Kronecker coefficients hyperoctahedral wreath product`: Ikenmeyer--Panova (2024), Hu--Jing (2017, spin characters), Mantaci--Reutenauer (1995) — **0 relevant hits**.
- `Marshall Hall additive permutation matrix zero sum`: **0 hits** applying Hall (1952) + Erdős--Ginzburg--Ziv (1961) to wreath tensor squares.
- Exact DOIs verified via Crossref: Hall (1952) `doi:10.1090/s0002-9939-1952-0050579-7`, Shephard--Todd (1954) `doi:10.4153/cjm-1954-028-3`, Stembridge (1989) `doi:10.2140/pjm.1989.140.353`, Carré--Leclerc (1995) `doi:10.1023/a:1022475927626`, Geck--Pfeiffer (2000) `doi:10.1093/oso/9780198502500.001.0001`.

---

## 5. Zenodo (DataCite API) & Hexagon Math Audit (2026-12-14)

- **Zenodo (`api.datacite.org/dois?client-id=cern.zenodo`):**
  - `"tensor square" AND (Weyl OR hyperoctahedral OR wreath OR "complex reflection" OR alternating OR symmetric)`: top 25 inspected. Only representation-theoretic tensor-square records are our own alternating-group preprint (`doi:10.5281/zenodo.25149199`, concept `25149198`, Pullagurla 2026) and Tomás Correia (`doi:10.5281/zenodo.24988302`, *The first-row criterion for full support and Steinberg vanishing in unipotent tensor squares of finite general linear groups*, 2026, $\mathrm{GL}_n(q)$ unipotent characters).
  - `"Saxl" AND (Weyl OR hyperoctahedral OR wreath OR "tensor square" OR Kronecker)`: returns only our alternating-group preprint (`doi:10.5281/zenodo.25149199`) and Peng--Wu (`doi:10.5281/zenodo.25069955`, Lieb's permanental dominance conjecture, unrelated).
  - `"universal tensor square"`: returns only S. Puentes C. (`doi:10.5281/zenodo.23439282`, $S_n$ hook-excess inequality).
  - **0 Zenodo records** on universal tensor squares for $PB_{2m}, B_{2m}, PB_{2m}^+, D_n, PD_n, (C_r \wr S_n)/Z$, or $G(r, p, n)/Z$.
- **Hexagon Math (`hexagonmath.org/api/v1/works`):** Searched `Saxl` (1 hit, Lie bialgebra), `hyperoctahedral` (2 hits, Gram determinants & free fermions), `wreath` (10 hits, quantum symmetries / Lieb permanental / Malle asymptotics), `tensor square` (4 hits, unrelated), `Weyl` (10 hits, unrelated). **0 relevant hits**.

---

## 6. GitHub & Web Search Audit (2026-12-14)

- **GitHub REST API (`api.github.com/search/`):**
  - `"universal tensor square"`, `"Saxl conjecture" wreath OR hyperoctahedral OR Weyl`, `"tensor square" hyperoctahedral OR "wreath product"`: returned `openai/math` ($S_n$ and unipotent $\mathrm{GL}_n(\mathbb{F}_q)$ only; audited locally at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, commit date 2026-12-12), `realopjt/tensor-square-finite-check` ($S_n$, $n \le 64$), `chlee-0/hstz-alternating-groups` (alternating groups $A_n$ only, Lean 4 formalization at commit `4d2bf08feb6582f9ef614132b2c1c0cde49b1cf6`, commit date 2026-10-17, proving `HSTZ.paperWitness_statementA_ge16` and `HSTZ.paperWitness_alternating_ge16` for $n \ge 16$), `d3v1nmb/TensorProductAnalysis` ($S_n$ data), and `google-deepmind/formal-conjectures` PR `#7776` ($S_{N_m}$ Saxl conjecture). **0 repositories or PRs** addressing universal tensor squares of projective Weyl groups or wreath quotients.
- **Web search (`search_web`):** 6 targeted queries covering hyperoctahedral/Weyl/wreath/$G(r,p,n)$/$PB_n$/$PD_n$ universal tensor squares, Saxl conjectures, and symmetric Littlewood--Richardson squares $c^\delta_{\lambda,\lambda} \ge 1$ (identifying Carré--Leclerc 1995 on domino tableaux for $s_\lambda^2$, and Chen--Gu--Osborne `arXiv:2409.17540v1` discussed in Section 2).

---

## 7. Prior-Work Verdict (2026-12-14)

Across arXiv, Semantic Scholar citation graphs (for HSTZ13, PPV16, LS17, Sel24, CGO24, with OpenAlex single-work citation counts; OpenAlex search/citer endpoints returned HTTP 429 on the shared IP budget, and BBS21/Ike15 hit Semantic Scholar's burst limit and were covered via arXiv, Crossref, Zenodo/DataCite, GitHub, and web search), Crossref, Zenodo (DataCite), Hexagon Math, GitHub, and web search on **2026-12-14**, we found **no earlier proof** of our main classifications and theorems on universal tensor squares of single irreducible characters for projective Weyl groups ($PB_{2m}, B_{2m} \to PB_{2m}, PB_{2m}^+, B_{2m}^+ \to PB_{2m}^+, D_{2m} \to PD_{2m}, PD_{4k}, D_{2m+1} \cong PB_{2m+1}$) and projective wreath / complex reflection quotients ($(C_r \wr S_n)/Z$, $G(r, p, n)/Z$). The closest related work is Chen, Gu, and Osborne (`arXiv:2409.17540v1`), which investigates reducible Lusztig-family sums in Weyl and Coxeter groups and is cited and contrasted explicitly. This is not a claim of priority.
