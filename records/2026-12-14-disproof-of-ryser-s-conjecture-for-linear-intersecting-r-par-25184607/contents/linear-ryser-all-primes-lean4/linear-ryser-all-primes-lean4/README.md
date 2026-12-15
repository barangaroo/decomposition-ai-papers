# Disproof of Ryser's Conjecture for Linear Intersecting $r$-Partite Hypergraphs in Every Prime Characteristic and Dual $P_3$-Free Cluster-Colored Complete Graphs with Clique-Cover Number $r$ (Lean 4 Verified)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25184607. Preprint, not peer reviewed.

## What this archive contains

Building directly on the finite-field projective framework of OpenAI (September 23, 2026, `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0) and instantiating OpenAI's general-degree deletion-rigidity theorem `LineCover.uniform_linecover_probability`, this archive contains a complete Lean 4 formalization (`lean/LinearRyser/`) and an independent exact-integer Python verification and stress suite (`verify/`) proving:

1. **Master uniform-exponent linear disproof (`LinearRyser.linearEventualPowerOddPrimePowers`, Theorem 2.3):** Instantiating OpenAI's general-$D$ rigidity theorem at arbitrary $e \ge 2$ over odd prime powers $\mathbb{F}_{p^a}$, for every integer $e \ge 2$ there exists $Q_0(e)$ such that for every prime $p$ and odd integer $a \ge 1$ with $\gcd(e, p^a - 1) = 1$ and $p^a \ge Q_0(e)$, there exists $M \ge 3$ such that every odd $m \ge M$ yields a finite linear intersecting ($|e_1 \cap e_2| = 1$) $r$-partite $r$-uniform hypergraph at rank $r = (p^a)^m + 1$ with $\nu(H) = 1$ and $\tau(H) = r$.
2. **All-primes Frobenius disproof (`LinearRyser.linearEventualAllPrimes`, `linearInfiniteRanks_for_every_prime`, Theorem 2.4):** Setting $e = p$ removes the base-prime threshold $s_0$ and the congruence restriction $p \equiv 2 \pmod 3$ at the cost of an existential, non-explicit (very large: $a = 2 Q_0(p) + 1$) odd base-field exponent $a = a(p)$: for every prime $p \ge 2$ (including $p = 2$, $p = 3$, and all $p \equiv 1 \pmod 3$), there exist odd $a \ge 1$ and $M \ge 3$ such that every odd $m \ge M$ gives a linear intersecting counterexample along the rank progression $r = p^{am} + 1$.
3. **Uniform-threshold specializations (`LinearRyser.linearEventualOddPrimePowers_cubic`, `linearEventualOddFailures_and_infinite`, `linearEventualModFiveNonOnePrimes`, `linearEventualPowersOfTwo`, `linearEventualPowersOfThree`, `linearEventualPowersOfSeven`, Theorem 2.5):** Existential linear counterpart to OpenAI's September 23, 2026 Theorem 1.1 ($e = 3$, $a = 1$, $p \equiv 2 \pmod 3$; separately, because `powerMap 3` and OpenAI's `cubeMap` have the same defining body, the linearity lemma `placedPowerHypergraph_linear` at $e = 3$ applies to OpenAI's `placedConfiguration` under the same `havoid`/`hseparate` hypotheses and $\gcd(3, |k| - 1) = 1$ by definitional unfolding, not stated as a separate Lean declaration), uniform $e = 3$ for all odd prime powers $p^a \ge Q_0(3)$ with $p \not\equiv 1 \pmod 3$, $e = 5$ at $a = 1$ for all sufficiently large $p \not\equiv 1 \pmod 5$ (including $p \equiv 4, 7, 13 \pmod{15}$ with $p \equiv 1 \pmod 3$), and explicit $p = 2, 3, 7$ specializations.
4. **Exact cubic-map obstruction for `placedConfiguration` when $p \equiv 1 \pmod 3$ (`LinearRyser.placedCubicHypergraph_not_linear_of_cubeRoot`, Theorem 2.6):** Whenever $p \equiv 1 \pmod 3$, $3 \mid (p^a - 1)$, $x \mapsto x^3$ fails injectivity on $\mathbb{F}_{p^a}$ (so OpenAI's cubic construction is not defined there), and in the specific placement `placedConfiguration`, whenever $G$ is nonempty ($i \in G$), $\omega \neq 1$, $\omega^3 = 1$, and $(1,0), (\omega,0) \in Y$, the distinct edges $e_{i,(1,0)}$ and $e_{i,(\omega,0)}$ share at least $|k| > 1$ vertices, violating `Linear`. This does not rule out other cubic constructions.
5. **Formalized two-way $P_3$-free cluster-coloring reformulation and all-primes clique-cover examples (`LinearRyser.linearExplicitFailureAt_iff_clusterCliqueCoverFailureAt`, `clusterCliqueCover_allPrimes`, Theorems 2.7--2.8):** Formalizing the direct specialization of the standard Ryser--Gyarfas correspondence to linear intersecting hypergraphs, for every $r > 0$, `LinearExplicitFailureAt r` holds if and only if `ClusterCliqueCoverFailureAt r` holds, yielding for every prime $p \ge 2$ (with existential odd $a = a(p)$ and every odd $m \ge M$, $r = p^{am} + 1$) a $P_3$-free cluster $r$-edge-coloring of a finite complete graph coverable by at most $r$ monochromatic cliques yet not coverable by $r - 1$ subsets contained in monochromatic connected components (extending OpenAI's September 23, 2026 Corollary 1.2 refutation of Gyarfas's tree-cover conjecture and its bounded-diameter strengthenings on paper to every rank $r = p^{a(p) m} + 1$ under the restriction that every monochromatic component is a clique).

| Path | Content |
|---|---|
| `paper/` | LaTeX source (`main.tex`) and compiled PDF (`main.pdf`). |
| `lean/LinearRyser.lean`, `lean/LinearRyser/*.lean` | Original Lean 4 formalization (`Definitions.lean`, `PowerGadget.lean`, `PowerConfiguration.lean`, `ClusterDuality.lean`, `CubicObstruction.lean`, `MainTheorems.lean`). |
| `lean/AxiomCheck.lean` | Exhaustive `#print axioms` audit over all 35 exported declarations. |
| `lean/OAI/Combinatorics/Ryser/` | Unmodified verbatim copy of OpenAI's 221 Apache-2.0 Lean 4 modules (`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`). |
| `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` | Pinned Lean `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` build manifests (no `.lake/` build caches included). |
| `lean/NOTICE`, `lean/LICENSE-OAI-APACHE-2.0` | Provenance notice and upstream Apache-2.0 license. |
| `verify/verify.py` | Pure Python 3.9+ stdlib exact-integer verifier (zero floats in mathematical checks, `-B -I` compatible, refuses `-O`): 5 exhaustive curve-line families, 6 multi-group placed instances (15,739 edge pairs, 414,589 triples, round-trips), and exact brute-force $\tau = \mathrm{cc}$ on $\mathrm{PG}(2, q) \setminus \{\mathrm{pt}\}$ ($q = 2, 3$). |
| `verify/stress.py` | Independent stress and mutation suite: discrete-log field recomputation on $\mathbb{F}_8$ and $\mathbb{F}_{27}$, boolean adjacency-matrix squaring, 5 boundary/excluded cases, 10 live mutations, and `-O` refusal on both scripts. |
| `reproduce.sh` | Automated checksum, Python (`--python`), and Lean (`--lean`) replay script. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `axioms.log`, `lean_replay.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log (2026-12-14). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (original code), CC BY 4.0 (original text and logs), Apache-2.0 (unmodified `lean/OAI/Combinatorics/Ryser/`). |

## How to verify

### 1. Checksums and independent Python verification (stdlib only, Python 3.9+)

```bash
shasum -a 256 -c SHA256SUMS
bash reproduce.sh --python
# or manually:
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Expected tail output from `verify.py`:

```text
[VERIFIED] Cumulative across 6 placed instances: total_pairs=15739, total_triples=414589
[VERIFIED] Exact small duality PG(2,2)\{pt}: r=3, |E|=4, tau(H)=2 == cc(K_H, c_H)=2
[VERIFIED] Exact small duality PG(2,3)\{pt}: r=4, |E|=9, tau(H)=3 == cc(K_H, c_H)=3
ALL EXACT FINITE-FIELD, LINEARITY, CLUSTER-COLORING, AND DUALITY CHECKS OK
```

Expected tail output from `stress.py`:

```text
[VERIFIED] Both verify.py and stress.py refuse python -O
ALL STRESS CHECKS COMPLETE: 10/10 MUTATIONS REJECTED
```

Recorded fresh-unzip Python runtimes on Apple M5 Max (18 cores, arm64):
- Python 3.12.13 (`python3 -B -I`): `verify.py` 4.30 s, `stress.py` 0.14 s.
- Python 3.9.6 (`/usr/bin/python3 -B -I`): `verify.py` 6.24 s, `stress.py` 0.28 s.

### 2. Full Lean 4 verification (`leanprover/lean4:v4.34.1`)

```bash
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib oleans for commit d13f23b723b8a846827a245b89c10fc7d3f11612
lake build
lake env leanchecker LinearRyser
lake env lean AxiomCheck.lean
```

Expected result: `lake build` compiles all 2,686 jobs with 0 errors and 0 warnings; `lake env leanchecker LinearRyser` exits with status 0; `lake env lean AxiomCheck.lean` reports subsets of `{propext, Classical.choice, Quot.sound}` only across all 35 exported declarations (zero `sorryAx`, zero `native_decide`, zero custom axioms).

## What the programs do and do not check

- The Lean 4 kernel (`lake build` + `leanchecker`) formally verifies Theorems 2.3--2.8 with standard axioms only (`logs/axioms.log`, `logs/lean_replay.log`). The tree and bounded-diameter consequences noted in Theorem 2.8 are proved on paper from the formalized component-cover lower bound and are not formalized separately.
- The Python scripts (`verify/verify.py`, `verify/stress.py`) independently verify exact finite-field curve-line bounds, strict linearity, three-orientation $P_3$-freeness, two-way cluster duality, boundary obstructions, small-rank $\tau = \mathrm{cc}$ equality, and 10/10 mutations. They do **not** check $\tau(H) = r$ on the large placed instances or verify the asymptotic probabilistic existence of good gadgets or ambient pools at large field orders; those existence and cover-obstruction theorems are verified formally by Lean 4.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
