# Skeptic notes on ksat_extension (X-107(b))

Scope: try to refute the ksat_extension result. Everything here was run from this folder with
python3.12 -I. Nothing outside this folder was modified.

## 1. Certificates: confirmed independently

`indep_cert.py` is my own certifier. I wrote it from main.tex Sections 5-6, not from certify_k.py.
It differs from the agent's code in these ways:
- The exponential enclosure is the paper's recursion: I_0 = [1+x, 1/(1-x)], then S squarings with outward rounding. The agent used Taylor series.
- It uses larger grids: P = 1200 at T = 128 and P = 2200 at T = 512.
- It gives two-sided intervals: upper bounds on mu_t as well as lower bounds, and lower bounds on the log correction as well as upper bounds.
- The log series is taken to H = 200.

| case | agent dyadic upper bound (x 2^-100) | mine | interval width |
|---|---|---|---|
| k=3 v1 law, 4.268, T=128 | (paper) -1.1202545238e-5 | site -0.76119275415501031, corr +0.76118155160977186, sum -1.120254523843e-5 | 5e-46 |
| k=4, 1987/200, T=128 | -120969349406918146754721511 | identical | 4e-78 |
| k=4, 497/50, T=128 | -464820441329939294200111159 | identical | 4e-78 |
| k=5, 2113/100, T=128 | -279698579973281353405300919 | identical | 5e-102 |
| k=6, 2169/50, T=512 | -145234140899501961714251666 | identical | 1e-173 |
| k=7, 703/8, T=512 | -53851610188755656036575032 | identical | 3e-245 |

All L_t > 0 in every case. The agent's certify_k.py was also rerun on the k=4 case and gave the same JSON.

Line-by-line audit of certify_k.py found the rigour correct:
- the Lagrange remainder bound 2|y|^N/N! holds for |y| <= 1/256;
- the exponential argument is rounded floor for the lower end and ceil for the upper end;
- squarings are rounded floor/ceil;
- L_t takes the lower endpoint where the coefficient is positive and the upper endpoint where it is negative;
- the max(0, .) clamp is used before squaring;
- the geometric log tail z^{H+1}/((H+1)(1-z)) is valid.

P = 700 at T = 128 and P = 1100 at T = 512 are enough. My wider grids agree to more than 70 digits.

The agent's Monte Carlo check (mc_check.py) was rerun. It agrees with the moment formula to within about 3e-4.

## 2. Derivation and Lean: confirmed

The general-k steps in main.tex carry over as the agent says:
- Lemma 3.1 gives the polynomial B^k - kBC^{k-1} + (k-1)C^k = (B-C)^2 * sum_i (i+1) B^{k-2-i} C^i;
- Lemma 4.1 uses Bin(N, 1/k) thinning with weights (k-1)^{N-j};
- each pair (v, s) receives sites at rate k alpha/2, with k-1 coins per site;
- the correction uses k coins.

I read the SatKUpper statements myself:
- `Criterion.value` is negativeMomentSum T (complementMoment law r ((r+1) alpha/2)) + r alpha correction;
- `EdgeBound.correction` is -E log(1 - prod_{j<r+1} rate);
- `SiteProducts.poissonMoment` is exp(a (E mark^j - 1));
- `Criterion.upperBound` maps value < 0 to Model.UpperBound (r+1) alpha;
- Model is legal (injective) clauses with floor(alpha n) clauses;
- CoinLaw is a measure on Fin t with rates in [0, 1).

There is no sorry or axiom in SatKUpper (grep). CertificateBounds.upperBound is stated with TiltedBeta parameters (a, b, tau), which supports the agent's claim that SatKUpper has no discrete-law numerical bridge.

## 3. Literature claims

- **Cavity values: confirmed.** The values 9.931, 21.117, 43.37 and 87.79 match MMZ Table 1; I extracted the text from arXiv cs/0309020 myself. The 7th-order series gives 9.938, 21.118, 43.372 and 87.785 (the series column; the literature agent read the same table). MMZ prints alpha_c(6) only as 43.37.
- **Achlioptas-Peres table: confirmed.** I extracted cs/0305009 myself. The "Upper bound" row reads 4.51, 10.23, 21.33, 87.88 for k = 3, 4, 5, 7, citing [10, 9, 19].
- **10.217 source: resolved.** DDHM arXiv:1211.6997 cite reference [11] for 10.217, and [11] is Dubois-Boufkhad, J. Algorithms 1997. So the best published 4-SAT bound is 10.217, not 10.23. The agent's headline comparison used 10.23 and listed 10.217 only as a second figure.
- **MAIN REFUTATION: the novelty and "best bound" framing is wrong.** Y. R. Pei posted a Zenodo preprint on 2026-11-10 (doi 10.5281/zenodo.24122329; the lab's literature agent has the full text in verify/literature/web/pei_2026_ksat.txt). It carries the same Vorobyev method to k = 4..7 and certifies 9.9325, 21.1175, 43.372 and 87.786. All four are strictly better than the agent's certified 9.935, 21.13, 43.38 and 87.875. The agent missed it.
- **Pei's certificates reproduced.** I checked Pei's laws with my own code:

  | k, alpha, T | Pei's law | my upper bound on Psi | Pei's printed value |
  |---|---|---|---|
  | k=4, 9.9325, T=512 | rho4 | -5.99113e-6 | -5.9911e-6 |
  | k=4, 9.933, T=512 | rho4' | -2.34719e-5 | -2.3471e-5 |
  | k=5, 21.1175, T=512 | rho5 | -6.81484e-6 | -6.8148e-6 |
  | k=6, 43.372, T=512 | rho6 | -3.07699e-6 | -3.0769e-6 |
  | k=7, 87.786, T=1024 | rho7 | see section 5 | |

  So under the same criterion the agent's bounds are not the best achievable, and they are not first.
- **k=7.** Pei certifies 87.786, while the agent's estimate is 87.86476. The agent's k=7 optimisation was badly unconverged, by about 0.08, not marginally. Its claimed 0.005 improvement over 87.88 is real but far from the method's reach.
- **k=6 "red flag": not supported.** The agent worried that 43.37203 might fall below alpha_s(6). MMZ give only 43.37 (series 43.372), and Pei certifies 43.372. No contradiction is visible at the available precision.

## 4. Independence

- The agent's method is the v1 recipe: Taylor exponential, binomial alternating sum, geometric log tail. This is the same family as the author's src/certificate.py (Taylor with remainder). That is acceptable because the task asked for it.
- The k=3 reproduction compares against the author's published table. It is a sanity check, not independence.
- No author code was imported.

## 5. k=7 Pei check (T=1024)
Run: k=7, alpha=87.786, T=1024, Pei's rho7 law, P=3400, S=1400.

Result: Psi lies in [-3.15334642600e-6, -3.15334642600e-6]. The interval width is 7e-246, and every L_t > 0. This matches Pei's printed -3.1533e-6.

So in every case k=4..7, the same functional certifies a value below the agent's certified alpha.
