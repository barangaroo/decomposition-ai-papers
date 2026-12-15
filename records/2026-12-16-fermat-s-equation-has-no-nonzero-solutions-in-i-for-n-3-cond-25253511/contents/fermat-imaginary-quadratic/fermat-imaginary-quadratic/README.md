# Fermat's equation over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt{-7})$ and $\mathbb{Q}(\zeta_3)$, assuming lemmas from two unrefereed OpenAI preprints

Aditya Reddy Pullagurla (decomposition.ai), 16 December 2026. doi:10.5281/zenodo.25253511. Preprint, not peer reviewed.

## What this archive contains

Every result assumes Hypothesis (H*): Theorems 2.1 and 3.3, Proposition 3.4 and Lemma 2.4 of OpenAI, *Absolute spectral height inequalities on the projective line*, Lemmas 4.1 and 6.3 of OpenAI, *Beal's conjecture and primes of order three* (which claims a proof of Beal's conjecture), and the integrality fact from the proof of its Lemma 4.1 (both preprints of 14 December 2026, not peer reviewed, not checked here); and the consequences (2.1), (2.3), Lemma 2.1(2) derived from them in our earlier unrefereed record doi:10.5281/zenodo.25246359. The $\mathbb{Q}(\zeta_3)$ statements also follow from Theorem 1.3 of the Beal preprint and our search.

- **Theorem 1.** $x^n + y^n = z^n$ has no solution in nonzero elements of $\mathbb{Q}(i)$ for $n \ge 3$, of $\mathbb{Q}(\sqrt{-2})$ for $n \ge 4$, of $\mathbb{Q}(\sqrt{-7})$ for $n \ge 3$, $n \ne 4$. Over $\mathbb{Q}(\zeta_3)$, for $n \ge 6$, every solution has $x/z, y/z$ roots of unity.
- **Theorem 2.** No pairwise coprime nonzero solutions of $u x^p + v y^q = w z^r$ (units $u, v, w$; $p, q, r \ge 6$) in $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$, $\mathbb{Z}[(1 + \sqrt{-7})/2]$; in $\mathbb{Z}[\zeta_3]$ only unit solutions.
- **Theorem 3.** No nonzero solutions of $u x^p + v y^q = 1$ ($p, q \ge 5$) in the first three rings; in $\mathbb{Z}[\zeta_3]$ ($p, q \ge 6$) only units.

| Path | Content |
|---|---|
| `paper/` | Markdown source, TikZ source and generator of Figure 1, PDF. |
| `verify/local_nf.py` | Generic certifier: derives the local constants of Lemma 4.2 from $(e, \delta, q)$ and evaluates the height bounds of Proposition 4 in 35-digit interval arithmetic; asserts that every search reaches its bound. This is the computation in the proof of Proposition 4. |
| `verify/certify_nf.py` | Refined certifier (sharper constants, two-frequency bounds); writes `certified_nf.json` (bounds in Table 4, column "Refined", and the constant $\Phi$). |
| `verify/verify_nf.py`, `verify/exactlib.py` | Independent recomputation of $\Phi$ and of every number in `certified_nf.json`. |
| `verify/nf_power_search.cpp` | Main exhaustive search (Table 5), exact 128-bit coordinates and 256-bit norms. |
| `verify/beal_indep.py`, `verify/catalan_indep.py`, `verify/indep_q3.c` | Separately written searches over the same sets. |
| `verify/crosscheck_qi.py` | Brute-force cross-check of the main search at small heights. |
| `verify/run_searches.sh` | Builds the two compiled programs and runs every search of Table 5. |
| `verify/stress.py` | Independent recounts at the full bounds, a rerun of both $\mathbb{Z}[\zeta_3]$ searches at $2^{90}$, positive controls, 6 mutation tests, `python -O` refusals. |
| `logs/` | Logs of every replay command, from a fresh unzip of this archive. |
| `PRIOR_WORK_SWEEP_2026-12-16.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to replay

Requirements: Python 3.9 or later with `mpmath`; `clang++` (C++17, `__int128`) and a C11 compiler (tested with Apple clang on arm64). Assertions must stay enabled; every Python program refuses `python -O`.

```bash
cd verify
bash run_searches.sh 16      # about 25 minutes on 16 threads (Apple M5 Max); writes ../logs/searches.log, ../logs/indep_q3.log
python3 certify_nf.py        # a few seconds; prints ALL CUTOFFS CERTIFIED
python3 verify_nf.py         # a few seconds; prints ALL CUTOFF CHECKS IN verify_nf.py COMPLETED
python3 local_nf.py          # a few seconds; prints ALL INDEPENDENT CUTOFFS COVERED BY THE SEARCHES
python3 stress.py            # about 2 minutes; prints [stress] ALL 21 STRESS CHECKS PASSED (6 of 6 mutations detected)
```

## What is checked and what is not

The programs check the interval inequalities behind the height bounds, the local constants as functions of the ramification index, the different exponent, the residue-field size and the valuation, and the exhaustive searches. They do not check the case analysis of Lemma 4.2, which is proved on paper, nor the cited statements of the OpenAI preprints, which are hypotheses. The cases $n = 3, 4, 5$ of Theorem 1 are cited from published work as stated in Ţurcaş (2018). Nothing is formalised in a proof assistant.

Text and code were produced with substantial help from AI systems; the author directed the work.
