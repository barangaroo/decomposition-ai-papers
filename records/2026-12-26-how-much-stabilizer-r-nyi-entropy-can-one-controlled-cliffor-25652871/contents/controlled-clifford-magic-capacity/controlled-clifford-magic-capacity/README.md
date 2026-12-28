# How much stabilizer Rényi entropy can one controlled-Clifford gate create? A sharp bound at integer orders, none at other orders

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026. Preprint, not peer reviewed.

## What this archive contains

For a Clifford gate $V=\sum_{j=0}^{r-1}|j\rangle\langle j|\otimes U_j$ controlled by an $r$-level register, acting on any number of qudits of any local dimensions, and every pure input (also with a reference system), the paper proves $P_\alpha(\Psi)\le r^{2\alpha-1}P_\alpha(V\Psi)$ for every integer $\alpha\ge2$. So the stabilizer Rényi entropy $M_\alpha$ rises by at most $\frac{2\alpha-1}{\alpha-1}\log r$, whatever the number of targets. For every target dimension $d\ge2$ this value is the exact supremum at $\alpha\in\{2,3,\dots\}$, and the supremum is $+\infty$ at every other $\alpha>0$ (Theorem 2). The ingredients and consequences are: a weighted measurement inequality for any commuting group of Weyl operators (Theorem 1); the norm $\|v\|_{W,2\alpha}=P_\alpha(v)^{1/(4\alpha)}\|v\|_2$ and the sharp 1-Lipschitz continuity of $P_\alpha^{1/(4\alpha)}$ (Theorem 4); bounds for Clifford decompositions, local gates and adaptive protocols, and exact moments of the qudit $\mathrm{CCZ}$ state (Theorem 3); and coset statements for Gowers $U^3$ norms on finite abelian groups (Theorem 5).

**Status.** The proofs are on paper and were checked by AI referees, not by peer review. The case $d\ge3$, non-integer $\alpha>1$ of Theorem 2 uses the proof of Theorem 8 of the author's earlier preprint Zenodo record 25513770 (https://zenodo.org/records/25513770); all other parts are self-contained. Known or elementary parts are marked in the paper: Theorem 1 for qubits and prime $d$ follows by iterating the single-qudit inequality; Theorem 4 at $\alpha=2$ is the triangle inequality of the Gowers $U^3$ norm; Theorem 5(2) follows from the Gowers–Cauchy–Schwarz inequality and $\|\cdot\|_{U^3}\le\|\cdot\|_{L^2}$; Theorem 5(3) follows from the $U^3$ triangle inequality. We found no earlier statement of Theorem 2 (search of 26 December 2026, `PRIOR_WORK_SWEEP_2026-12-26.md`); this is not a claim of priority.

| Path | Content |
|---|---|
| `paper/` | The paper (`controlled-clifford-magic-capacity.md` and `.pdf`), the Pandoc filter used to build it, and `figures/make_fig1.py`, which computes `figures/fig1_data.json` and draws `figures/fig1.pdf`. |
| `verify/micro_test.py` | Quick check with the Python standard library only; `--base` for base cases, `--mutate` for a deliberately false variant that must fail. |
| `verify/verifier_exact.py` | Exact cyclotomic and outward-rounded interval checks; 9 false variants. |
| `verify/verify_cleanroom.py` | Separately written checks of all lemmas and theorems on finite cases; 8 false variants. |
| `verify/stress.py` | Stress file: independent recomputation (literal $U^3$ cube averages, brute-force moments), random tests, boundary and excluded cases, 8 false variants, `-O` refusal of all scripts. |
| `logs/` | Fresh-unzip replay logs, the `-O` refusal log, the checksum log. |
| `PRIOR_WORK_SWEEP_2026-12-26.md` | Summary of the dated prior-work search and of the reading of the relevant works. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`), with `numpy`, `sympy` and `mpmath` (`micro_test.py` needs only the standard library). The logs were produced with Python 3.9.6 with numpy 2.0.2, sympy 1.14.0, mpmath 1.3.0 on Apple Silicon macOS.

```bash
cd verify
python3 micro_test.py && python3 micro_test.py --base
python3 verifier_exact.py
python3 verify_cleanroom.py
python3 stress.py
```

Expected final lines:

```
micro_test finite cases verified: Theorems 1-5 (non-product Weyl subgroup K, exact C_alpha(r;d) phase transition, Clifford-l1 + port + RUS submartingale, exact 1-Lipschitz norm, Gowers U^3 stability & L^2 slice)
micro_test base cases verified: B1-B4 (CCZ_2 exact rationals, Clifford invariance, single-qudit Thm 2, U^3 on Z_2/Z_3/Z_4)
verifier_exact: V1-V5 exact/cyclotomic/interval checks verified, 9/9 false variants rejected
verify_cleanroom: CR1-CR6 verified (phase conventions, Lemma 1, non-splitting/nontrivial-phase Thm 1, permuted/reference Thm 2, full CRT MUBs d=4,6,9, Lemma 4 quadratures, unbounded RUS, exact CCZ d=2..7, Thm 4 norm/1-Lipschitz, non-cyclic/non-splitting Gowers U^3), 8/8 false variants rejected
stress checks done: 622 checks passed, 8 false variants rejected, 4/4 -O refusals verified
```

Runtimes (one thread, shared machine): `micro_test.py` under 30 s; observed under 1 s; `verifier_exact.py` under 1 minute; observed about 2 s; `verify_cleanroom.py` under 5 minutes; observed about 50 s; `stress.py` under 2 minutes; observed about 2 s.

## What the programs do and do not check

Every success line follows assertions; every script refuses `python3 -O`; 25 deliberately false variants are rejected (plus `micro_test.py --mutate`). The programs check finite instances (small numbers of qudits, specific $r$, $d$ and $\alpha$) and exact formulas; they do not check the proofs for general parameters. Machine paths in `logs/` are replaced by `<...>`.

## Licences

Code under MIT, text under CC BY 4.0; see `LICENSE`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
