# X-107(b) results: Vorobyev's method carried to random k-SAT, k = 4..7

Everything below is conditional on the v1/v2 method being correct. Its general-k form is exactly the
author's `SatKUpper.Criterion.upperBound` (see DERIVATION.md, which checks it term by term). This folder
does not check that the proof is correct. It only evaluates the criterion.

## Table

| k | alpha_k estimate (density law, T) | alpha_k estimate (5 atoms / 3 atoms, T) | certified alpha_k (exact rational, T) | cavity alpha_s (from memory, unverified) | best published rigorous bound (unverified) | source |
|---|---|---|---|---|---|---|
| 4 | 9.93242 (T=256) | 9.93324 (5 atoms, T=128); 9.93453 (3 atoms, T=256) | **9.935** = 1987/200 (T=128), Psi <= -9.54e-5; also 9.94 (Psi <= -3.67e-4) | 9.931 | 10.23 (10.217 also cited) | 10.23: Achlioptas-Peres 2003 table (cs/0305009). 10.217: Dani-Diaz-Hayes-Moore, arXiv:1211.6997, citing "counting locally maximal assignments" (ref [11], not resolved) |
| 5 | 21.11736 (T=256) | 21.12231 (5 atoms, T=128); 21.11907 (3 atoms, T=256) | **21.13** = 2113/100 (T=128), Psi <= -2.21e-4 | 21.117 | 21.33 | Achlioptas-Peres 2003 table |
| 6 | 43.37203 (T=512); 43.37609 (T=256) | 43.37232 (5 atoms, T=512); 43.37695 (3 atoms, T=256) | **43.38** = 4338/100 (T=512), Psi <= -1.146e-4 | 43.37 | none found (2^6 ln2 - (1+ln2)/2 = 43.51 is the asymptotic form of the k=5 and k=7 bounds) | quick search only |
| 7 | 87.86476 (T=512, not converged in law) | 87.86937 (5 atoms, T=512); 87.86853 (same law, T=1024) | **87.875** = 87875/1000 (T=512), Psi <= -4.25e-5 | 87.79 | 87.88 | Achlioptas-Peres 2003 table |

Notes on the estimate columns. They are float/Decimal values, not certified. The density law is
rho(r) ~ r^(a-1) (1-r)^b (1 + c1 r + c2 r^2), optimised by Nelder-Mead from the v2 law. Parameters:
- k=4: a=1.9315, b=1.1868, c1=-1.5452, c2=1.7045
- k=5: a=2.7278, b=2.1759, c1=4.1210, c2=-2.5513
- k=6: a=5.992, b=4.933, c1=0.9864, c2=-1.4139
- k=7: a=43.16, b=41.52, c1=-1.821, c2=0.8505, which hit an optimiser cap. The T=512 re-optimisation for k=6 and k=7 did not finish.

The "5 atoms" laws are equal-mass quantisations of these densities, rounded to multiples of 1/1000.
The 3-point Nelder-Mead runs did not finish on the loaded machine (load average about 95) and were killed.
The 3-atom figures are equal-mass quantisations instead.

## Certified instances (exact rational arithmetic, `certify_k.py`, Python stdlib Fraction/int)

All use equal weights 1/5. Each JSON file stores the exact Fraction upper bound and a dyadic upper bound rounded up to 2^-100.
- k=4, alpha=1987/200, T=128, atoms {152,322,470,622,809}/1000:
  Psi^(4)_128 <= -120969349406918146754721511/2^100 (about -9.543e-5). File: `cert_k4_9.935.json`.
- k=4, alpha=497/50: Psi <= -464820441329939294200111159/2^100 (about -3.667e-4). File: `cert_k4_9.94.json`.
- k=5, alpha=2113/100, T=128, atoms {231,382,489,596,749}/1000:
  Psi <= -279698579973281353405300919/2^100 (about -2.206e-4). File: `cert_k5_21.13.json`.
- k=6, alpha=4338/100, T=512, atoms {304,419,495,571,687}/1000:
  Psi <= -145234140899501961714251666/2^100 (about -1.146e-4). File: `cert_k6_43.38.json`.
- k=7, alpha=87875/1000, T=512, atoms {420,466,494,523,569}/1000:
  Psi <= -53851610188755656036575032/2^100 (about -4.25e-5). File: `cert_k7_87.875.json`.

In every run all lower bounds L_t on mu_t were positive (`num_negative_Lt` = 0). The rigorous bounds
agree with the Decimal estimates to about 1e-15, so the enclosure loss is negligible.

Cross-checks:
1. At k=3, alpha=1067/250 with the v1 law and T=128, the same code reproduces the paper's Section 6 table
   to every printed digit: site -0.7611927541550103, correction +0.7611815516097719, sum -1.1202545e-5.
2. A Monte Carlo run (`mc_check.py`, 2e5 samples, k=4, alpha=9.94) agrees with the moment formula
   mu_t = E(1-A_v)^t within about 1e-3 at t = 1, 2, 5, 10, 20, 50. This is a sanity estimate only.

## Answers

1. **Is the k=4 bound better than the best published rigorous bound?** Yes, if the method is sound.
   The certified value is 9.935, against 10.23 in the Achlioptas-Peres 2003 table (10.217 is also cited
   in arXiv:1211.6997). It is 0.004 above the cavity value 9.931.
   The k=5 bound is 21.13 against 21.33. The k=7 bound is 87.875 against 87.88, a margin of only 0.005.
   For k=6 I found no explicit published bound to compare with.
   The large-k exact threshold of Ding-Sly-Sun applies only for k >= k0, with k0 unspecified, so it gives no number for k = 4..7.
   The published bounds were found by a quick search and are unverified; the original papers
   (Dubois-Boufkhad 1997; Kirousis-Kranakis-Krizanc-Stamatiou 1998) were not opened.
2. **Pattern.** As T grows and the law improves, the optimised alpha_k approaches the 1RSB/SP value
   alpha_s(k) from above at k = 4, 5, 6. This is expected: Psi_infinity is the zero-temperature 1RSB
   (energetic) complexity with iid surveys R.
   **Red flag to check:** the k=6 estimate 43.3720 must not fall below the precise
   Mertens-Mezard-Zecchina value. I have alpha_s(6) only as "43.37" from memory. If MMZ gives 43.3723 or
   more, an upper bound below the conjectured threshold would point to an error in the method or its
   transfer. The literature agent should supply the full digits.
3. **Would SatKUpper accept these certificates as they are?** No: the criterion matches, but the numerical certificate needs new Lean.
   - `Criterion.upperBound (r := k-1)` takes any `CoinLaw t` (a probability measure on Fin t with rates in [0,1)) and any T, and
     concludes `Model.UpperBound k alpha` (floor(alpha n) iid uniform signed k-clauses, distinct variables
     in each clause). My laws fit with t = 5, uniform measure and rational rates.
   - Its premise `value law r alpha T < 0` is a real inequality involving exp and log. SatKUpper's
     numerical bridge (`CertificateBounds.upperBound`) is stated only for the tilted-Beta family.
     The discrete-law numerics (`GridExponential`, `NumericalMoments`, `NumericalLogs`,
     `NumericalEnclosure`) are in v1 `SatUpper`, specialised to r = 2 and the v1 4-label law.
   - The Lean would need:
     (a) a `CoinLaw 5` instance;
     (b) a lemma computing `complementMoment law 3 (2 alpha)` (for k=4, a = k alpha/2 = 2 alpha) from the
         rational nu_j, which `Moments.poisson_moment` already reduces to moments;
     (c) exponential enclosures on [-c, 0] with c about 19.9 for k=4 and about 309 for k=7, outside the
         range the v1 code used;
     (d) a logarithm tail lemma for `EdgeBound.correction` (`Moments.correction_tsum` gives the series);
     (e) a kernel check (`decide +kernel`) of the rational inequality.
     T=128 is enough for k=4 and k=5, the same size as v1. k=6 and k=7 need T=512 with about 1100-bit
     grids, which may be heavy for the kernel (v2 used a polynomial trick to avoid a large-T direct sum).
   No Lean was written or run.

## Files
- `DERIVATION.md`: derivation and term-by-term comparison with the SatKUpper statements.
- `psi_est.py`: Decimal estimator.
- `optimize_discrete.py`, `optimize_density.py`, `quantize.py`, `scan.py`: estimates.
- `certify_k.py`: exact certificate.
- `mc_check.py`: Monte Carlo sanity check.
- `cert_*.json`: exact certificates.
- `runs/*.log`: raw logs.
