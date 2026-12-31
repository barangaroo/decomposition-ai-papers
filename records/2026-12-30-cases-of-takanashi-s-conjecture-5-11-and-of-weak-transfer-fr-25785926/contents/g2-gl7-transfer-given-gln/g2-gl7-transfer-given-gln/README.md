# Cases of Takanashi's Conjecture 5.11 and of weak transfer from G₂ to GL₇, assuming the Lean library constantterm/gln

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. Preprint, not peer reviewed.

## What this archive contains

The paper proves results about the split exceptional group $G_2$ over an arbitrary number field $F$. Theorem 1 is unconditional. The other results assume the theorems exported by the anonymous, unrefereed Lean 4 library `constantterm/gln` at commit `9924a353b78b2920c20fdf585ae0e302d6206451` (reciprocity, Ramanujan and Sato–Tate for $\mathrm{GL}_n$, and the Arthur form of Satake parameters for split groups). Its independent check at MIT (https://math.mit.edu/~drew/gln/) was not finished: as of 29 December 2026, 15:31 UTC, 5 of 8 independent checks had passed, the comparator check was still running, 2 checks gave no verdict because the export was too large for them, and none had rejected the proof.

- **Theorem 1 (unconditional).** Defining equations of the common semisimple locus $X_{\mathrm{Ad}} \subset \mathrm{GL}_8$ of $\mathrm{Ad}(\mathrm{PGL}_3)$ and $(\mathbf{1}\oplus\mathrm{Std}_7)(G_2)$, and the classification of the irreducible reductive subgroups of $\mathrm{GL}_8$ contained in it: $\mathrm{Ad}(\mathrm{PGL}_3)$ and four finite groups of orders 72, 168, 216 and 360.
- **Theorem 2.** Takanashi's Conjecture 5.11 (arXiv:2612.41393v1) for cuspidal $\Pi$ on $\mathrm{GL}_8$ that are $L$-algebraic or have finite image.
- **Theorem 3.** The weak lift $\Pi$ of Gan, Shin and Takanashi from $G_2$ to $\mathrm{GL}_8$ contains the trivial character, so $\pi$ transfers weakly to $\mathrm{GL}_7$, when $\pi$ is non-tempered at an unramified place outside the exceptional set of the lift; and $\Pi$ is never cuspidal when $\pi$ is $L$-algebraic.
- **Corollaries 4 and 5.** With Chenevier's $G_2$-rigidity theorem (Doc. Math. 24 (2019)): $G_2$-valued parameters, Sato–Tate and $G_2$-valued $\ell$-adic Galois representations when the $\mathrm{GL}_7$ lift is cuspidal; Galois representations for endoscopic and Levi-induced $L$-algebraic $\pi$.

The proofs are written arguments in the paper. The programs check the algebraic and finite-group steps only.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/` | Four exact verification programs (Python), two GAP programs (`census.g`, `xad.g`), and `stress.py`, which runs them all with controls. |
| `logs/` | Output of `stress.py` from a fresh unpacking of this archive. |
| `PRIOR_WORK_SWEEP_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later with `sympy` (for `audit_checks.py`; the other programs use the standard library only) and GAP 4 with the `ctbllib` package. Do not pass `-O` to Python: every program refuses to run.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B stress.py          # about 20 seconds
```

`stress.py` runs the four Python programs, checks that each refuses `python -O`, runs the three `--mutate` controls (each must be rejected), recomputes the defining equations of Theorem 1(1) by an independent expansion and rejects four altered versions, and runs the two GAP programs: `census.g` lists the non-abelian simple groups in GAP's character table library with an irreducible character of degree 4 or 8, and `xad.g` tests the six equations of Theorem 1(1) on every class for every 8-dimensional irreducible character of the finite groups in the proof of Theorem 1(2). Its last line is

```
stress.py: all checks passed
```

| Program | What it checks |
|---|---|
| `micro_test.py` | $G_2$ character ring, $D_4$ triality, the $X_{\mathrm{Ad}}$ identity, the five unipotent orbits and their Satake exponents (Theorem 3(a)), invariance of the 3-form under rational elements of $G_2$. |
| `verifier_a.py` | An octonion multiplication table, the identity $e_3 = e_1^2 - e_1$ on hand-entered character tables of the four finite groups and of $\mathrm{PSL}_2(8)$, $A_9$, $\mathrm{PGL}_2(7)$, the parity step of Theorem 2. (`xad.g` checks all six equations on GAP's tables.) |
| `verifier_b.py` | Cartan matrix and Weyl group, explicit triality, exact matrix realisations of the four finite groups over cyclotomic fields, $\mathfrak{sl}_2$-triples, the nine orbits on $\Lambda^3(\mathbb{Q}^7)$; Checks 7 and 10 (Weyl orbits of Levi subgroups of $\mathrm{PGSO}_8$, Weyl-formula integrals) concern cases not treated in the paper and are not used; of its three `--mutate` controls, one is in Check 10. |
| `audit_checks.py` | The 8-cycle exclusion in Theorem 1, the weight computation in Theorem 2, separation of semisimple classes of $G_2$ by $\mathrm{Std}_7$, orbits on 3-forms, $\mathrm{SO}_4 \subset G_2$. |
| `census.g`, `xad.g` | GAP character-table checks for Theorem 1(2), described above. |

## What is not checked by code

The deductions in the proofs, the external theorems they cite (the papers of Gan–Shin–Takanashi and Takanashi, Chenevier's theorems, Hiss–Malle's classification, which the census only cross-checks on the groups in GAP's library), and the Lean proofs in `constantterm/gln`. The library statement `FontaineMazurTheory.weightsDescend`, used in Theorem 2(i) and hence in Theorem 3(b), is not in the challenge file that the MIT check covers. If a theorem exported by `constantterm/gln` fails, Theorems 2 and 3 and Corollaries 4 and 5 lose their proofs; Theorem 1 does not depend on it. The written arguments were checked by the author and by independent AI referees; they have not been peer reviewed or formalised in a proof assistant.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
