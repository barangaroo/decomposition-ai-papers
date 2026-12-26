# Twenty-four translates of any subspace of at least 31999/32000 of the full dimension span each irreducible $\mathrm{SL}_3(\mathbb{C})$ representation

*A positive answer to Question 7.8 of Jezernik and Špenko, with covering complexity below 273 for every irreducible module $V(a,b)$*

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026. Preprint, not peer reviewed.

## What this archive contains

**Result (Theorem 1 of the paper).** Let $G=\mathrm{SL}_3(\mathbb C)$ act on its irreducible module $V=V(a,b)$, and let $d(V,U)$ be the least number of $G$-translates of a nonzero subspace $U$ whose sum is $V$. For all integers $a,b\ge0$: if $\dim U\ge\frac{31999}{32000}\dim V$ then $d(V,U)\le 24$, and for subspaces stable under the upper triangular group one list of 24 translates works for all of them. With Proposition 7.1 and Lemma 7.2 of Jezernik and Špenko (arXiv:2609.03882v1) this gives covering complexity $C(V(a,b))<273$. This answers their Question 7.8 (p. 29) positively, with $\theta=31999/32000$ and $C_0=24$. Their Theorem 7.6 and the paragraph after its proof (p. 29) give the better bound $C<16$ for $\mathrm{Sym}^k\mathbb C^3$ and its dual.

**Status.** The proof is on paper (Sections 1–8 of the paper). It was checked in an internal review, not by peer review, and it is not formalized. The scripts in `verify/` check finite identities and exact arithmetic used by the proof; they do not check the proof. No claim is made that the constants are best possible, and no claim of priority is made (search of 26 December 2026, `PRIOR_WORK_SWEEP_2026-12-26.md`).

| Path | Content |
|---|---|
| `paper/` | The paper (`question-7-8-sl3-covering-complexity.md` and `.pdf`), the Pandoc filter used to build it, and `figures/make_figures.py`, which draws Figure 1 (`figures/fig1_weights.pdf`) from the exact weights of $V(20,8)$ and $V(20,18)$. |
| `verify/check.py` | Applies the raising operators $E_{13}$, $E_{23}$ to integral polynomials and checks the order filtration and the scalar (2) of the chart lemma (4620 images; `--base`: 20 images). |
| `verify/independent.py` | Separately written exact checks with finite shears on the six-variable ring: invertibility of the charts, the Casimir scalar of Section 7, the Pascal systems behind (3), the dimension count of Lemma 3. |
| `verify/stress.py` | Stress file: the corrected expansion (4) against the root action, the mutually unbiased bases, the jet matrices of Section 6, the integer roundings and numerical inequalities of Sections 5–8, 5 rejected false variants, and the `-O` refusal of all three scripts. |
| `logs/` | Fresh-unzip replay logs, the `-O` refusal log and the checksum log. |
| `PRIOR_WORK_SWEEP_2026-12-26.md` | Summary of the dated prior-work search and of the reading of the relevant works. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`); standard library only. The replay logs were produced with Python 3.15.3 on Apple Silicon macOS; the scripts also give the same lines with Python 3.9.6.

```bash
cd verify
python3 -B check.py --base && python3 -B check.py
python3 -B independent.py
python3 -B stress.py
```

Expected final lines:

```
all assertions held: 20 integral basis images, order and diagonal action
all assertions held: 4620 integral basis images, order and diagonal action
all assertions held: 33098 Taylor support systems, 216 root charts, 1911 Casimir columns, 784 orbit tests
all assertions held: 81 overlaps, 348 jet rows, 125777 degree pairs, 106974 with an admissible high vector, 15104 Laurent expansions; 5 mutations rejected, 3 optimization refusals
```

Runtime: under 10 seconds per script and under 30 seconds in total on Apple Silicon (Python 3.15.3, single thread; observed 0.02 to 0.9 s per script and under 2 s in total, varying with machine load; exact times are the `real` lines of the replay logs in `logs/`).

## What the programs do and do not check

- Every final line follows assertions; every script refuses `python3 -O`; 5 deliberately false variants are rejected (two `--mutate` runs started by `stress.py`, three inside it).
- The scripts test finite ranges of the parameters. No step of the proof is inferred from them. They do not check the prose of the proof, the representation-theoretic facts of Section 1 or the cited results of Jezernik and Špenko.
- The two repository links in Sections 3 and 7 of the paper (Google DeepMind `formal-papers` at `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, OpenAI `math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`) credit where a Pascal-minor theorem and two of the matrices appear; the proof does not depend on them and the scripts do not read them.

Machine paths in `logs/` are replaced by `<...>`.

## Licences

Code under MIT, text under CC BY 4.0; see `LICENSE`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
