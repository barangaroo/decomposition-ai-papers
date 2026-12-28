# Green's Problem 12 on Möbius-ladder counts holds at density at least 4/39 and in all abelian groups of order at most 800 (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026. Preprint, not peer reviewed.

## What this archive contains

Let $G$ be a finite abelian group of order $N$, $A \subseteq G$ with $m = |A|$, and $L$ the number of $(x, y) \in G^5 \times G^5$ with $x_i + y_{i+d} \in A$ for all $i \in \mathbb{Z}/5$, $d \in \{0, 1, 2\}$. Problem 12 of Ben Green's *100 open problems* (version of 30 January 2026, p. 9) asks whether $m^{15} \le N^5 L$ always. The paper proves:

1. **Theorem 1.** For every finite abelian group $G$ and every $f : G \to [0, 39/4]$ of mean one, $t(f) \ge 1$, where $t(f)$ is the normalized Möbius-ladder density. **Corollary 2:** $m^{15} \le N^5 L$ whenever $39m \ge 4N$ (density at least $4/39 \approx 0.102564$; the strongest earlier threshold we found is $2/19 \approx 0.105263$, a Lean theorem in G. H. Liu's repository `GaryHaoyuLiu/green-12`).
2. **Theorem 3.** For every simple bipartite graph with parts of size $N \le 800$ in which every vertex has degree $m \ge 1$ and $39m < 4N$, the same count inequality holds (strictly, with ratio above $1081/1080$, when $m^5 > N^3$).
3. **Corollary 4.** $m^{15} \le N^5 L$ for every subset of every abelian group of order at most $800$. It rests only on Theorems 1 and 3. The author's earlier record (doi:10.5281/zenodo.25425806) reached order $788$, assuming Liu's $2/19$ theorem for the dense range.

The operator chain follows Liu's proof of $2/19$, with the rung operator and rectangle positivity of Peng and Wu (doi:10.5281/zenodo.25032663) and a quadratic test adapted from C. Davis's project; Section 1.2 of the paper lists what is taken and what is new. The proofs are on paper and were checked by AI referees, not by peer review; the finite certificates are checked by independent exact programs. We found no earlier proof of the inequality below density $2/19$ in all abelian groups, or for all subsets at an order above $788$ (search of 2026-12-26, `PRIOR_WORK_SWEEP_2026-12-26.md`); this is not a claim of priority.

| Path | Content |
|---|---|
| `paper/` | The paper (`green12-density-4-39-order-800.md` and `.pdf`), the Pandoc filter used to build it, and `figures/make_fig1.py`, which draws Figure 1 from the integer definitions of the ranges. |
| `verify/cert_green12_4of39.json` | Exact rational certificate for Theorem 1 (integer pairs only; 62,280 bytes, SHA-256 `e8451a3961d9d014cb6aea7ee7bb373e52707de94ea843c2978eab6addf2bdaf`): 14 intervals, 460 Region-A boxes (255 Mode C, 205 Mode U), 14 Region-B boxes, 649 one-variable Bernstein pieces. |
| `verify/density_check.py` | Program 1 for Theorem 1: identities, small-group checks, every part of the certificate; 11 corrupted certificates rejected. |
| `verify/density_check.cpp`, `verify/run_cpp.sh` | Program 2 for Theorem 1 (C++17, GMP): independent check of the certificate; 3 corrupted certificates rejected. |
| `verify/density_cleanroom.py` | Program 3 for Theorem 1, written separately from the prose of the paper; 11 corruptions rejected. |
| `verify/sparse_bernstein.py` | Theorem 3: integer Bernstein proof of inequality (3.4) for the 6361 sparse pairs; partition of all pairs with $N \le 800$. |
| `verify/sparse_sturm.py` | Theorem 3: independent rational Sturm proof of (3.4). |
| `verify/sparse_limits.py` | The limits of the sparse method stated in Section 3.1. |
| `verify/stress.py` | Stress file: direct counts of $L$, exact checks of the sparse lemmas on small hosts, exact $t(f) \ge 1$ on small groups, recount of the pairs, 6 further mutations. |
| `generator/generate_cert.py` | The search program that produced the certificate (numpy/scipy as an untrusted oracle; not needed for checking). |
| `logs/` | Fresh-unzip replay logs, the `-O` refusal log, the checksum log, and `generator_run.log` (one regeneration, which reproduced the certificate byte for byte). |
| `PRIOR_WORK_SWEEP_2026-12-26.md` | Summary of the dated prior-work search and of the reading of the relevant works. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later (standard library only) with assertions enabled (do not use `-O`); for `run_cpp.sh` a C++17 compiler and GMP (set `GMP_PREFIX` if GMP is not under `/opt/homebrew`). The logs were produced with Python 3.15.3, Apple clang 21.0.0 and GMP 6 on an Apple M5 Max laptop (arm64, macOS).

```bash
cd verify
python3 density_check.py
bash run_cpp.sh
python3 density_cleanroom.py
python3 sparse_bernstein.py && python3 sparse_bernstein.py --base
python3 sparse_sturm.py
python3 sparse_limits.py
python3 stress.py
```

Expected key lines (timings omitted):

```
DENSITY_CHECK_PASS | C*=39/4 (density 4/39) | x in [0, 11/100] U [11/100, 27/125] (14 intervals) | boxes A=460 B=14 | sec2_ivs=649 | cert_sha256=ok | mutants=11/11 killed
DENSITY_CHECK_CPP_PASS | C*=39/4 (density 4/39) | intervals=14 | boxes A=460 B=14 | sec2_ivs=649
DENSITY_CLEANROOM_PASS | C*=39/4 (density 4/39) | x in [0, 11/100] U [11/100, 27/125] (14 intervals) | boxes A=460 (C=255, U=205) B=14 ...
{'empty': 800, 'dense': 287948, 'star': 26091, 'sparse': 6361} rows {1: 719, 2: 2325, 3: 3317} leaves 26031 depth 7
Sturm check: 6361 positive remainders on [0,N/m], including 319 with 789 <= N <= 800.
Orders 789–800 at 2/19: 345 pairs, 14 failures of the fixed test, all covered at 4/39.
stress: all checks passed
```

Each run takes under one minute (observed 0.2–6 s each). The programs check the finite polynomial and covering statements exactly and test the operator inequalities on small cases; the operator inequalities themselves are proved on paper. Regenerating the certificate (optional) needs numpy and scipy: `python3 generator/generate_cert.py` writes `cert_green12_4of39.json` next to the script (about 166 s on one core).
