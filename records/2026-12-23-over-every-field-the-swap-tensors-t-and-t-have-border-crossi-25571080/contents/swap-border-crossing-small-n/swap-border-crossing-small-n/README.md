# Over every field, the swap tensors T₆ and T₉ have border crossing rank at most 12 and 24 (computer-assisted)

Aditya Reddy Pullagurla, decomposition.ai, 2026-12-23. DOI 10.5281/zenodo.25571080. Preprint, not peer reviewed. Licence CC BY 4.0 (see `LICENSE`).

## What is proved

`paper/swap-border-crossing-small-n.pdf` concerns the swap tensor $T_N$, which after relabelling its factors is the matrix $\mathrm{SWAP}_N$ of $x\otimes y\mapsto y\otimes x$ on $\mathbb{F}^N\otimes\mathbb{F}^N$, and its border crossing rank: the least $r+s$ such that $t^d\,\mathrm{SWAP}_N$ is, modulo $t^{d+1}$, a sum of $r$ Kronecker products and $s$ rank-one matrices over $\mathbb{F}[t]$.

* **Theorem 1.** An explicit identity over $\mathbb{Z}[\varepsilon]$ with all coefficients in $\{-1,0,1\}$: six Kronecker products and six rank-one matrices sum to $\varepsilon\,\mathrm{SWAP}_6$ modulo $\varepsilon^2$. So the border crossing rank of $T_6$ is at most 12 over every field (the best earlier bound was 14, E. Green, doi:10.5281/zenodo.24515800).
* **Theorem 2 and Corollaries 2.1–2.3.** A lifting theorem from $\mathrm{SWAP}_p$ to $\mathrm{SWAP}_{p+1}$ (and from $\mathrm{SWAP}_p$, $\mathrm{SWAP}_q$ to $\mathrm{SWAP}_{p+q}$). It gives border crossing rank at most 24 for $T_9$ over every field (earlier 25), $\underline{g}_{2m+1}\bigl(\binom{2m}{2}\bigr)\le 2m+1$ for all $m$ over every field, and $\underline{g}_6(3)\le 11$ in characteristic $\ne 2$.
* **Theorem 3.** Over $\mathbb{C}$, $\|T_N-K-Y\|_F\ge 1$ whenever $K$ has at most $r$ Kronecker terms and $Y$ has rank below an explicit recursive threshold; this gives distance floors of order $N^2/r$ and five finite trade-off bounds above the earlier ones (Table 3 of the paper).
* **Theorem 4.** In E. Green's Borel-fixed incidence framework (doi:10.5281/zenodo.24988778), saturated base fibers with a strict top-row drop and missing slices of rank at least three are not feasible; at $(n,r,s)=(5,3,5)$ this gives a self-contained proof of the exclusion of the fiber $x_{(2,1),(2,1,1,1)}$, which Green's research record (doi:10.5281/zenodo.24984928, Stage 1584) obtained with the same syzygy, and it gives a family of excluded fibers for all $n\ge5$, new for odd $n\ge7$. Its meaning for the dimension-five question rests on Green's unrefereed reduction: 12 of the 21 fibers are excluded by proofs in Green's preprint and here, and Green's research record lists 15 of 21 as conditionally excluded, with six open.

## Reproduce the finite calculations

From the unzipped directory, with Python 3.9 or later and its standard library only:

```sh
shasum -a 256 -c SHA256SUMS
cd verify
python3 -I -B check.py            # about 0.5 s
python3 -I -B check.py --base     # under 0.1 s
python3 -I -B check.py --mutate   # under 0.1 s
python3 -I -B stress.py           # about 0.3 s
```

Times are for one core of an Apple M5 Max with Python 3.15.3. Each program uses exact integer and rational arithmetic, stops with an assertion error if a check fails, and refuses to run under `python3 -O`. The last lines printed are, in order:

```
[EXACT_VERIFICATION_OK] Theorems 1-4, Corollaries 2.1-2.3 and Lemmas 4.1-4.2: all finite checks passed in exact arithmetic.
[BASE_CONTROL_OK] N=2 (1,1), N=3 (1,3) Z[eps]/F_2[eps], r=1 C(N,2) base, and N=4 Euler verified.
[ALL_5_MUTATIONS_REJECTED] Theorem 1: dropped ordinary term; Theorem 2(b): wrong inverse; Theorem 3: false table value; Theorem 4: broken pivot normalization; Lemma 4.1: overlapping frames
[ALL_STRESS_TESTS_OK] independent recomputation passed; 7 mutations rejected; python -O refused by both programs.
```

* `check.py` checks every entry of the identities of Theorem 1 and Corollaries 2.1–2.3 (and over $\mathbb{F}_2[\varepsilon]$), three instances of the construction of Theorem 2(a), the schedules of Theorem 3(b), the recursion and all 40 cells of Table 3, the Euler coefficients of Theorem 3(c), and, for Theorem 4, the exact dimensions of the incidence spaces for all 21 Borel-fixed pairs at $(5,3,5)$ and the syzygy conditions at rational points for $n = 5, 7, 9$. `--base` checks small cases with known answers; `--mutate` checks that 5 corrupted inputs are rejected.
* `stress.py` shares no code with `check.py`. It recomputes the identities by matrix-free evaluation over $\mathbb{Z}[\varepsilon]$ and $\mathbb{F}_p[\varepsilon]$ ($p = 2, 3, 5, 7$) from separate transcriptions, the determinant and adjugate of Corollary 2.3 by the Leibniz formula, Table 3 by an unpruned recursion, and the Theorem 4 conditions at 20 rational points for each $n = 5,\dots,9$; it rejects 7 corrupted inputs and checks the `-O` refusal of both programs.

The programs check finite data only. The general proofs of Theorems 2, 3 and 4 are in the paper.

## Layout

`paper/` holds the Markdown source, the PDF and `figures/` (`make_figure.py` writes `fig1.tex`, the pgfplots source of Figure 1, and `fig1_values.txt` from exact formulas; it also recomputes the $r\le4$ rows of Table 3). To rebuild the PDF run `pandoc swap-border-crossing-small-n.md -o swap-border-crossing-small-n.pdf --pdf-engine=tectonic` inside `paper/`. `logs/` holds the output of a run from a fresh unzip. `PRIOR_WORK_SEARCH_2026-12-23.md` records the literature search. `LICENSE` gives the licence and the attribution of the two inputs transcribed from E. Green's preprints.

Text and code were produced with substantial help from AI systems; the author directed the work.
