# When can many copies replace a catalyst in transforming bipartite pure entangled states? An exact criterion for every finite-dimensional target

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25700254. Preprint, not peer reviewed.

Theorem. Let y be a probability vector of finite length d (the Schmidt probabilities of a bipartite pure target state), with repeated entries and zeros allowed. Let T(y) be the inputs x of the same length d with x⊗c ≺ y⊗c for some catalyst c, and M(y) the inputs with x^{⊗n} ≺ y^{⊗n} for some n. Then T(y) = M(y) if and only if none of at most d(d−1) explicit two-level lists built from y passes a test made of two strict comparisons of extreme entries and strict sign conditions on a difference of power sums in one real exponent. When the sets coincide, every x in T(y) converts with all sufficiently large n; when they differ, a witness is obtained by replacing one block of y with a list of two distinct values. This answers a question of Duan, Feng, Li and Ying (Phys. Rev. A 71, 042319, 2005, Section V). For y_a ∝ (a, 50, 25, 25, 1) with a ≥ 50, the sets coincide for integers 50 ≤ a ≤ 71 and differ for a ≥ 72; for x_a ∝ (a, 39, 39, 12, 11) and real a ≥ 50, the catalyst (3,2)/5 always works, two copies work exactly for 1167/22 ≤ a ≤ 2500/31, and each n ≥ 3 copies exactly for a ≤ 625/7. The dimension d matters: for y = (20, 10, 5, 5) the sets coincide, but after appending a zero the input (20, 8, 8, 2, 2) is reachable with a catalyst and with no number of copies (all weights unnormalized). This pair also contradicts an equivalence stated by Lipka-Bartosik and Korzekwa (Phys. Rev. A 111, 022440, 2025, Section III.A).

## Contents

- `paper/`: the paper (PDF and Markdown source), the script that draws Figure 1 (needs matplotlib; not needed for verification) and a Pandoc filter.
- `verify/`: the programs. Python 3.10 or later, standard library only.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under 30 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

| Command | Line printed after its checks pass |
|---|---|
| `python3 check.py` | `Exact thresholds 1167/22 2500/31 625/7` |
| `python3 verify.py` | `Both target scans and the 20 separate power enclosures agree.` |
| `python3 stress.py` | `Padded target (20,10,5,5,0): catalyst (3,2) works; deficit -n*20^(n-1) at threshold 5*20^(n-1) for n = 1..6.` |

`check.py` builds tensor powers as integer multisets, checks the identity (8) of Lemma 4 through 9 copies on six pairs with tied largest or smallest entries, at one threshold per window, and checks the copy tests of Proposition 6 through 8 copies at 60 exact parameters: the integers 50 to 100 and each stated cutoff with points 1/1000 on either side. The cutoffs come from the proof; the program confirms that the conversions switch exactly there on this grid, and recomputes the integer power table of Corollary 5. `verify.py`, written separately, sorts explicit product lists, checks the catalyst and the copy counts on both sides of each cutoff, scans all twelve tested block choices at a = 71 and 72 (asserting that all are examined), and checks each table entry by integer powers. `stress.py` makes 8 deliberately wrong runs fail (five corrupted formulas or values and three runs under `python3 -O`), checks the identity (8) (not its sign) at two thresholds per eligible tied end of ordered five-entry lists with entries 0 to 5 (536 and 188 tests, counts asserted), and checks the padded-target example. The general statements (Theorem 1, Lemmas 2–4) rest on the proofs in the paper, not on the programs.

## Licence

Text and figures: CC BY 4.0. Code (`verify/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
