# Prior-Work Sweep: `linear-ryser-all-primes-lean4`

Date: 2026-12-14. Channels: arXiv, OpenAlex, Zenodo (DataCite & REST API), GitHub, and web search.

## 1. Automated Multi-Channel Sweep (2026-12-14)

Queries:
- `Ryser conjecture linear intersecting`
- `linear intersecting r-partite hypergraph`
- `cluster coloring monochromatic clique cover`
- `Ryser conjecture counterexample Lean`
- Source paper: `arXiv:1508.00951`
- Lean namespaces: `RyserCoveringCounterexample`, `RyserOdd`

Automated hits: 11. Channels with errors: 8 (all followed up manually below).

### Channels with errors in automated run
- OpenAlex search/citer/later-works endpoints: `HTTP Error 429: Too Many Requests` (6 queries).
- GitHub GraphQL (`gh` CLI for `RyserCoveringCounterexample` and `RyserOdd`): local TLS certificate trust error on `api.github.com` (2 queries).

### Automated arXiv & Zenodo (DataCite) Hits
- `arXiv:1508.00951v3` (2015-08-05): Nevena Francetic, Sarada Herke, Brendan D. McKay, Ian M. Wanless — *On Ryser's Conjecture for Linear Intersecting Multipartite Hypergraphs* (published *Eur. J. Combin.* 61 (2017), 91–105, `doi:10.1016/j.ejc.2016.10.004`).
- `doi:10.5281/zenodo.24885027` / `24885026` (2026-12-06, Ma, Nanjie): *A Sharp 2-Coordinate Projection Theorem for Linear 5-Partite Hypergraphs with ν(K) ≤ 2, Unconditional Resolution of Linear Ryser's Conjecture at (r, ν) = (5, 2), and Exact Covering Barriers at (5, 3)* — positive result at $r = 5$.
- `doi:10.5281/zenodo.24765058` / `24765057` (2026-12-03, Uyar, Ali): *A Lean 4 Proof of Ryser's Conjecture for Intersecting 6-Partite Hypergraphs and of the Six-Colour Case of Gyárfás's Conjecture* — positive Lean 4 result at $r = 6$.
- `doi:10.5281/zenodo.24643138` / `24643139` (2026, Eriksson, Lluis): Bapat-Sunder conjecture (unrelated).

## 2. Manual Follow-Up Searches (2026-12-14)

Because OpenAlex search/filter endpoints returned HTTP 429 and `gh` encountered a local TLS certificate issue, we performed direct arXiv API queries, direct Zenodo REST API queries, direct arXiv abstract checks, web searches, and verbatim inspection of both OpenAI September 2026 Ryser preprints on 2026-12-14.

### Direct arXiv API Queries (2026-12-14)
- `all:Ryser AND all:linear AND all:hypergraph` (2 hits):
  - `arXiv:1508.00951v3`: Francetic–Herke–McKay–Wanless (2015/2017) — proves $\tau(H) \le r-1$ for linear intersecting $r$-partite hypergraphs for $r \le 9$, disproves Aharoni's stronger conjecture at $r = 13, \nu = 1$, and reports computational results on tight examples at $r \in \{7, 8, 9, 13, 17\}$ (no linear tight example at $r = 7$; $r = 8$ smallest $r$ with a linear tight example not embeddable in a projective plane). Abstract verified verbatim via arXiv API on 2026-12-14.
- `arXiv:2108.01108v1`: A. Vazquez Avila (2021) — *A note on extremal intersecting linear Ryser systems* — studies extremal intersecting $r$-partite linear systems with $\tau = r - 1$, proving $f_l(r) \ge 3(r - 2) + 1$ for even $r \ge 4$ and sufficient conditions for $\tau \le r - 1$. Abstract verified verbatim via arXiv API on 2026-12-14.
  - `arXiv:1409.4833v2`: Aharoni–Barat–Wanless (2014/2016, `doi:10.1007/s00373-015-1575-9`) — studies multipartite hypergraphs achieving equality in Ryser's conjecture; abstract verified verbatim via arXiv API on 2026-12-14.
- `all:Ryser AND all:counterexample` (6 hits): `2612.09665v2` (multiplier conjecture), `2506.21286v2` and `2505.05339v2` (Lovasz matching-reduction conjecture), `2412.15457v2` (Rainbow Arborescence), `2102.00935v2` (Kostka semigroup), `1508.00951v3`.
- `all:Ryser AND all:Lean` (1 hit): `2607.08366v2` (unrelated multiset-sum problem).
- `all:Gyarfas AND all:clique AND all:cover` (1 hit): `2408.04308v1` (multitrack intervals, unrelated).
- Abstracts also verified verbatim via arXiv API on 2026-12-14 for `arXiv:1801.02893v1` (Best–Wanless), `arXiv:1705.09370v1` (Milicevic), and `arXiv:2009.07239v3` (DeBiasio–Kamel–McCourt–Sheats).

### Direct Zenodo REST API Queries (2026-12-14)
Queries `"Ryser" AND "linear"`, `"Ryser" AND "counterexample"`, `"Ryser" AND "Lean"` returned the following relevant 2026 records (metadata fetched and verified):
- `doi:10.5281/zenodo.25095951` (2026-12-11, Towell): *Necessary order bounds for the balanced Ryser construction in Family 162* — proves $q \ge 53$ is necessary for the September 27 balanced construction; does not establish linearity, $p \in \{2, 3\}$, or cluster clique covers.
- `doi:10.5281/zenodo.24885027` (2026-12-06, Ma): positive linear Ryser at $(r, \nu) = (5, 2)$.
- `doi:10.5281/zenodo.24877454` (2026-12-05, Correia): positive bound $\tau \le 6$ for linear intersecting 8-partite 8-uniform hypergraphs with at most 20 edges.
- `doi:10.5281/zenodo.24765058` (2026-12-03, Uyar): Lean 4 positive proof of intersecting Ryser / Gyarfas at $r = 6$.
- `doi:10.5281/zenodo.24615440` (2026-11-28, Zhang): *At least twenty-four edges in a six-partite intersecting Ryser counterexample* — lower bound of at least 24 edges for any 6-partite intersecting counterexample (verified via DataCite API on 2026-12-14).
- `doi:10.5281/zenodo.23177650` (2026-10-06, Liu): Fano-plane counterexample to Conjecture 3.1 of Bishnoi–Das–Morris–Szabo at $(r, t) = (7, 2)$ (non-linear, $t = 2$-intersecting).

### Verbatim Audit of OpenAI September 2026 Preprints & Lean Sources (2026-12-14)
1. **OpenAI (September 23, 2026), *A counterexample to Ryser's covering conjecture*** (`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, `preprints/A-Counterexample-to-Rysers-Covering-Conjecture-September-23-2026/build/paper.tex`):
   - Theorem 1.1 (lines 115–125) proves existence of $s_0$ such that for every prime $s \ge s_0$ with $s \equiv 2 \pmod 3$ and every odd $n \ge n_0(s)$, there is a finite intersecting $(s^n+1)$-partite $(s^n+1)$-uniform hypergraph with $\tau(H) = s^n + 1$.
   - Does **not** state or prove linearity (`|e ∩ f| = 1`); in the proof of Corollary 1.2 (lines 184–185), it explicitly hedges: *"Only one color is chosen even when the two hyperedges meet in several parts."*
   - Requires a base-prime threshold $s \ge s_0$ and $s \equiv 2 \pmod 3$, excluding $p = 2$, $p = 3$, every prime $p \equiv 1 \pmod 3$, and every prime $p \equiv 2 \pmod 3$ below $s_0$.
   - Corollary 1.2 treats general monochromatic tree/component covers, not $P_3$-free cluster-colored complete graphs or monochromatic clique covers.
2. **OpenAI (September 27, 2026), *Balanced counterexamples to Ryser's conjecture at prime orders*** (`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, `preprints/Balanced-Counterexamples-to-Rysers-Conjecture-at-Prime-Orders-September-27-2026/build/paper.tex`):
   - Theorem 1.1 (lines 121–129) constructs balanced intersecting $(q+1)$-partite counterexamples for prime $q \ge q_0$.
   - Merges two parallel lines per direction into a single vertex block (lines 185–186), which breaks linearity: two retained points lying on distinct constituent lines of a merged pair whose joining line is not split share both the merged block and their joining line (`|e ∩ f| >= 2`).

### Web Search Queries (2026-12-14)
Queries `"linear" "Ryser" conjecture counterexample OR hypergraph 2026` and `"cluster" coloring "clique cover" "Ryser" OR "Gyarfas" complete graph` returned only the two September 2026 OpenAI preprints, classical Ryser/Gyarfas/Erdos–Gyarfas–Pyber literature, and general graph clique-cover references.

## 3. Conclusion (2026-12-14)

We found no earlier proof or Lean 4 formalization of:
1. Strict linearity (`|e ∩ f| = 1`) of the placed power-map hypergraph construction, refuting Ryser's conjecture for linear intersecting $r$-partite hypergraphs (Francetic–Herke–McKay–Wanless 2017);
2. Generalized power-map coordinate changes $(x, y) \mapsto (x^e, y)$ ($e \ge 2$) yielding a uniform threshold $Q_0(e)$ over odd prime powers $p^a \ge Q_0(e)$ with $\gcd(e, p^a - 1) = 1$, and the Frobenius specialization $e = p$ removing both the base-prime threshold $s_0$ and the congruence condition $p \equiv 2 \pmod 3$ to cover every prime $p \ge 2$;
3. The exact cubic-map linearity obstruction for $p \equiv 1 \pmod 3$ (`|e_{i,(1,0)} ∩ e_{i,(omega,0)}| >= |k| > 1`);
4. The formalized two-way linear-regime specialization of the standard Ryser–Gyarfas correspondence, yielding $P_3$-free cluster-colored complete graphs with monochromatic clique-cover and component-cover number $r$ across every prime characteristic.

This is not a claim of priority. External online queries recorded above were run on 2026-12-14 and are not offline-reproducible; OpenAlex search/citer endpoints returned HTTP 429 and local GitHub GraphQL TLS failed during the automated sweep.
