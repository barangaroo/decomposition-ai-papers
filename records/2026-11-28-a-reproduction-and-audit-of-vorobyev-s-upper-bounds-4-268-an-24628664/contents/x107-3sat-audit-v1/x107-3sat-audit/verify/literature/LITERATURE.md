# X-107 literature and status check: Vorobyev, random 3-SAT upper bound 4.268 / 4.266785

Checked 2026-11-28. Every entry gives the source, the link and what was actually read.
Tags: **[FT]** full text (or the relevant sections) read from a local copy in `web/`; **[ABS]** abstract or landing page only;
**[API]** machine metadata (Zenodo, GitHub, OpenAlex, Semantic Scholar, arXiv API); **[SNIP]** search-engine snippet only;
**[MEM]** from memory, not checked. Local copies of the downloaded texts are in `web/`. They are untrusted data, and no
downloaded code was run.

## 0. Bottom line for the orchestrator

1. **No independent referee-style verification exists.** There are no citing papers in OpenAlex or Semantic Scholar
   (0 and 0). There are no HN, MathOverflow, cstheory or math.SE threads after 2026-09-01, and no GitHub issues, PRs or forks.
   The repo has 1 star. The one substantive outside engagement is **Yan Ru Pei's Zenodo preprint (10 Nov 2026)**. It extends
   the v1 method to k = 4..7, and its programs **re-derive the v1 number** with separately written code:
   Psi_128 <= -1.12025452384297593e-5 at alpha = 4.268, T = 128 (Pei Table 2 and §3). That checks the certificate
   arithmetic, not the reduction. Pei calls the general-k reduction "routine" and it is **not** formally verified.
   Pei also reports a float-only five-atom crossing for k = 3 at about 4.26679 (T = 1024).
2. **v2 (4.266785) exists publicly only as GitHub releases.** v2.0.0 was published 2026-10-19T22:47:41Z and v2.0.1 on
   2026-10-20T09:36:38Z. arXiv has only v1 (6 Oct 2026). **Zenodo concept 23120100 has exactly one version** (23120101,
   v1.0.0, 2026-10-03; 38 views and 6 downloads). The one outside mention of v2 is Pei [22], which states that the
   release "further certifies 4.266785". MathWorld's pages (updated 25 Nov 2026) cite only 4.268.
3. **Novelty is the certification, not the number.** Three earlier sources already said the 1RSB/cavity value would be a
   rigorous upper bound. Franz–Leone (2002) said so explicitly, conditional on an overlap-positivity hypothesis for odd K, and
   applied it to the MPZ value 4.256. Talagrand (2011 book; reported via Pei and Panchenko) and Lelarge–Oulamara (2018) made
   the interpolation bound unconditional for k-SAT for every k. Nobody evaluated the functional rigorously for 3-SAT:
   - Franz–Leone give no certified number.
   - Lelarge–Oulamara compute numbers only for independent sets in random regular graphs.
   - The Achlioptas–Menchaca-Méndez ICALP 2012 paper gives no explicit k-SAT number. Its explicit result is for the
     (2+p)-SAT mixture.
   - Menchaca-Méndez's 2013 thesis reports a non-rigorous RS population-dynamics evaluation of about 4.69 (4.67 "with care")
     for 3-SAT. The thesis says it could not find a 1RSB-type energetic trial that beats its single-parameter bounds.
   - The OpenAI "Computing the Random 3-SAT Threshold" (27 Sep 2026) proves that upper certificates exist at every density
     above alpha_3, but gives no number. It still cites 4.4898 as the upper bound.
4. **No competing 3-SAT upper bound below 4.4898 was found** other than Vorobyev. One non-rigorous claim is in tension with
   the cavity value: Lundow–Markström (PRE 2019) argue from Monte Carlo, under a monotonicity assumption, that
   alpha_3 <= 4.262. This is **not** a contradiction for Vorobyev, because an upper bound above the true value is
   still valid. It does mean "4.2668 is essentially tight" should not be asserted.
5. **The threshold landscape changed in Sep–Nov 2026:**
   - Carenini (ECCC TR26-229, 5 Oct 2026) and OpenAI (25 Sep 2026; computability 27 Sep 2026) claim that a limiting
     threshold exists for every k >= 3.
   - Gamarnik wrote an exposition (arXiv 2611.10139, 6 Nov 2026).
   - Panchenko claims the Mézard–Parisi formula for random K-SAT at positive temperature (arXiv 2610.39545, 29 Oct 2026).

   So the v1 introduction's sentence that existence of the limit "is still open for random 3-SAT" (main.tex l.66) was
   already contradicted by public preprints when v1 appeared. Carenini was public 5 Oct and v1 was posted 6 Oct.

## 1. Who cites, discusses or reproduces arXiv:2610.10599 / github.com/yamelton/sat-upper-4268

| Item | Date | Link | What it says | Read |
|---|---|---|---|---|
| arXiv:2610.10599 v1, Vorobyev (only version; cs.DM, math.PR; "16 pages, 1 figure") | 6 Oct 2026 22:08 UTC | https://arxiv.org/abs/2610.10599 | The paper itself. §"LLM contribution" (main.tex l.759-766) says language models "drove the research", including the argument, the Lean and code, and the manuscript. It says "We do not claim an independent human verification of every step." | [ABS] page + [FT] local source |
| GitHub yamelton/sat-upper-4268 | created 2026-10-03; last push 2026-10-20 | https://github.com/yamelton/sat-upper-4268 | Releases: v1.0.0 2026-10-03T09:19Z, v2.0.0 2026-10-19T22:47Z, v2.0.1 2026-10-20T09:36Z. 1 star, 0 forks, 0 watchers, 0 issues/PRs. README now titled 4.266785. | [API] |
| Zenodo 23120101 (concept 23120100) | 2026-10-03 | https://zenodo.org/records/23120101 | "Lean formalization of the random 3-SAT upper bound 4.268", v1.0.0. **Only version** (versions API total = 1). Stats: 38 views, 6 downloads. No v2 deposit. | [API] `web/zenodo_*.json` |
| **Y. R. Pei, "Upper bounds on the random k-SAT threshold for k = 4,5,6,7 from exact interpolation certificates"**, Zenodo preprint 10.5281/zenodo.24122329 (record 24122330); code 10.5281/zenodo.24122327 | 2026-11-10 (created 2026-11-11T00:45Z) | https://zenodo.org/records/24122330 (also listed on alphaxiv with a non-numeric id "2611.random-ksat-exact-interpolation-bounds"; **not on arXiv**: arXiv API search found nothing) | Ports Vorobyev §§2-7 to general k. Certified bounds: k=4 9.9325, k=5 21.1175, k=6 43.372, k=7 87.786. Reproduces Vorobyev's k=3 row (4.268, T=128, -1.1202e-5). Cites the v2 release as "further certifies 4.266785". Uses three separate programs; no Lean. | [FT] `web/pei_2026_ksat.txt` |
| MathWorld "Satisfiability Problem" and "Random k-SAT" | last updated 25 Nov 2026 | https://mathworld.wolfram.com/SatisfiabilityProblem.html, https://mathworld.wolfram.com/Randomk-SAT.html | Cites Vorobyev (2026) 4.268 as an upper bound and notes the LLM statement. Also cites Carenini, OpenAI and Gamarnik. No mention of v2. | [ABS] via WebFetch summary |
| ResearchGate 415467955 | Oct 2026 | https://www.researchgate.net/publication/415467955 | Index listing. One search summary says its abstract text looks garbled (mentions 4.64, 4.596). Not inspected. | [SNIP] |
| scholarbro mirror | ? | https://mail.scholarbro.com/p/320453-... | Index mirror | [SNIP] |
| OpenAlex W7221102324 | - | api.openalex.org | cited_by_count 0; `filter=cites:` returns 0 | [API] |
| Semantic Scholar | - | api.semanticscholar.org | citations list empty (`data: []`) | [API] |
| Hacker News (Algolia), MathOverflow/cstheory/math.SE (API, since 2026-09-01) | - | - | No hits | [API] |
| Reddit, X/Twitter | - | - | **Not checked**: the Reddit JSON API returned an HTML wall and X is not accessible. Web searches turned up no threads. | [SNIP] |
| Author's sibling repos: sat-lower-3671741 (7 Oct 2026, claims alpha_3 > 3.671741 via AHMU spatial coupling + OpenAI Prop. 4.6), sat-lower-3700 (7 Oct 2026, claims alpha_3 >= 3.700001, "not Lean verified"), sat-constant-threshold (6 Oct 2026, threshold existence; README 404) | Oct 2026 | https://github.com/yamelton | Context: the same author also claims lower bounds above 3.52. Both depend on the OpenAI preprint. | [FT] READMEs |

**Has anyone independently verified it?** No full verification was found. Partial: Pei re-derives the v1 numerical
certificate value with separate code and re-uses the reduction for general k. Neither the reduction nor the Lean
formalization has an outside check in public.
**Has v2 been announced?** Only through GitHub releases (19-20 Oct 2026), with a mention in Pei's preprint. There is no arXiv v2,
no Zenodo version and no talk found.

## 2. Cavity (1RSB / survey propagation) thresholds alpha_s(k)

Source: Mertens–Mézard–Zecchina, "Threshold values of random K-SAT from the cavity method", RSA 28(3):340-373, 2006
(OpenAlex lists 2005), DOI 10.1002/rsa.20090. arXiv cs/0309020: v1 12 Sep 2003, v2 24 Feb 2005. **[FT]** of arXiv v2,
Table 1 (p.22) and eq. (43).

| K | alpha_c pop. dynamics (bold in Table 1) | 7th-order series alpha_c^(7) | error bar |
|---|---|---|---|
| 3 | 4.267; refined **4.26675 +- 0.00015** (eq. 43) | 4.307 | eq. 43 error = 2 sigma of run-to-run spread at fixed N, T |
| 4 | 9.931 | 9.938 | none printed for alpha_c |
| 5 | 21.117 | 21.118 | none printed |
| 6 | 43.37 | 43.372 | none printed |
| 7 | 87.79 | 87.785 | none printed |

(Table 1 also gives alpha_d, alpha_s (stability) and lower-order series. For K = 3 those are alpha_d = 3.927 +- 0.004 and
alpha_s = 4.15.) Note: in MMZ "alpha_s" is the 1RSB **stability** point. The SAT threshold is **alpha_c**.

- Earlier values: MPZ Science 2002 gave 4.256 (quoted in Franz–Leone [FT]). Mézard–Zecchina 2002 gave 4.267 [MEM].
- No later refinement of alpha_c(3) was found by search. Pei's float crossing of about 4.26679 is his own number, not
  a cavity computation.
- Lundow–Markström, PRE 99, 022106 (2019), arXiv 1712.04888: non-rigorous Monte Carlo; alpha_3 <= 4.262 under a
  monotonicity assumption [ABS].
- Exact comparison (decimal, exact): the v2 value 4.266785 is inside [4.26660, 4.26690], 0.000035 above the centre.
  The v1 value 4.268 is 0.0011 above the top of the interval.

**Ding–Sly–Sun**, "Proof of the satisfiability conjecture for large k", arXiv 1411.0650 (v1 3 Nov 2014, v3 15 Apr 2021),
Ann. of Math. 196(1):1-388 (2022) (journal ref taken from Pei's bibliography). Proves the threshold exists and equals the 1RSB
prediction **for all k >= k0, an absolute constant that is not explicit**. It does not cover k = 3..7 [ABS].

## 3. Strongest rigorous upper bounds on alpha_k, k = 3..7 (as of 28 Nov 2026)

Models: unless noted, the uniform model has m = floor(alpha n) clauses, each on k distinct variables with fair signs. The
classical papers sample clauses uniformly from the 2^k C(n,k) proper clauses, with or without replacement [MEM per paper].
At linear density, the two variants differ by O(1) repeated clauses w.h.p., so the upper bounds transfer [MEM, standard].
Vorobyev and Pei use iid clauses with replacement; Pei states his theorem also holds without repeats.

| k | best published rigorous (peer-reviewed) | best claimed (preprint, 2026) | sources and notes |
|---|---|---|---|
| 3 | **4.4898**: Díaz–Kirousis–Mitsche–Pérez-Giménez, FSTTCS 2008 (LIPIcs 2:163-174), arXiv 0807.3600; journal TCS 410:2920-2934 (2009), DOI 10.1016/j.tcs.2009.02.020 [ABS + API] | **4.268** (Vorobyev arXiv v1, Lean); **4.266785** (Vorobyev GitHub v2, Lean, no manuscript) | Earlier chain: 5.191 first moment; 4.667 KKKS 1998; 4.596 JSV 2000; 4.571 KKSVZ 2001; 4.506 Dubois–Boufkhad–Mandler 2000 [MEM / v1 bibliography]. Conditional: 4.453 (Maneva–Sinclair 2008, under a clustering hypothesis) [ABS]. |
| 4 | **10.217**: Dubois–Boufkhad, J. Algorithms 24 (1997), as quoted by Dani–Díaz–Hayes–Moore arXiv 1211.6997 p.6 [FT of DDHM; DB itself not read]. The Achlioptas–Peres JAMS 2004 table gives 10.23 [FT of the table]. | **9.9325** (Pei, Zenodo) | Pei derives 10.23/21.33/87.88 as rounded roots of the KKKS-type local-maximum first-moment condition. |
| 5 | **21.33** (Achlioptas–Peres table, attributed to earlier work) [FT table] | **21.1175** (Pei) | |
| 6 | none published that Pei found. Pei evaluates the KKKS-type condition at 43.5082 (his number, "not a published bound"); the first moment gives ~44.014 | **43.372** (Pei) | I did not find any other k = 6 bound. |
| 7 | **87.88** (Achlioptas–Peres table) | **87.786** (Pei) | Pei's k=7 value sits between the MMZ series 87.785 and population 87.79, so it is tightly consistent. |

Other upper-bound work checked:
- Coja-Oghlan–Panagiotou: asymptotic results ("Going after the k-SAT threshold", STOC 2013; The asymptotic k-SAT
  threshold, Adv. Math. 2016) [MEM]. These give no small-k numbers.
- Achlioptas–Menchaca-Méndez energetic interpolation: no explicit k-SAT numbers (see §4).
- 2025-2026: arXiv API searches on "satisfiability threshold", "random k-SAT", and "3-SAT AND threshold" found only
  Vorobyev for a k-SAT upper bound. The other hits are XORSAT, quantum k-SAT, rings and so on.

## 4. Did the interpolation literature already compute numerical k-SAT upper bounds?

| Work | Numerical k-SAT bound? | Read |
|---|---|---|
| Franz–Leone, J. Stat. Phys. 111 (2003), cond-mat/0208280 (v1 14 Aug 2002) | **No certified number.** States that the 1RSB solution of MPZ (alpha_c = 4.256) "is an upper bound to the true threshold", conditional on overlap positivity for odd K. | [FT] `web/fl.txt` l.1190-1195 |
| Panchenko–Talagrand, PTRF 130 (2004), math/0405357 | Even p only; no k-SAT numerics [MEM; not read] | not read |
| Talagrand, Mean Field Models for Spin Glasses (2011) | Observed that the FL bound holds for k-SAT for every k (per Pei §1.3 and Panchenko 2610.39545) | not read (secondary) |
| Lelarge–Oulamara, J. Stat. Phys. 173 (2018), arXiv 1708.02457 (v2 17 Jan 2018) | **No k-SAT numbers.** Its only numerical table (Table 1) is alpha_RS and alpha^(1) upper bounds for the maximum independent set in random d-regular graphs. Its condition (4) covers k-SAT (per Pei). | [FT] `web/lo.txt` |
| Achlioptas–Menchaca-Méndez, ICALP 2012, LNCS 7391:1-12 | **No explicit k-SAT threshold number.** Gives the formula E[min(Poi, Poi)] - ... for a single-parameter trial (sec. 7) without evaluating it for k-SAT. The explicit result is a (1-eps)n 2-clause + (1+eps)n 3-clause mixture, unsat for eps = 1e-4. | [FT] `web/amm_energetic.txt` |
| Menchaca-Méndez PhD thesis, UCSC 2013 | Non-rigorous RS entropic-interpolation population dynamics for 3-SAT gives about 4.69 (4.67 "by a more careful numerical computation"). It proves the 2+3 mixture bound Delta > 1.0001. It says it "could not find a convex combination that would give better bounds". No rigorous k-SAT number. | [FT] `web/mm_thesis.txt` l.2170-2192, 3120-3200 |
| OpenAI, "Computing the Random 3-SAT Threshold" (27 Sep 2026) | Proves that rational upper certificates exist at every density above alpha_3 (finite hierarchical trials, FL/PT tradition). **No explicit number**; cites 4.4898 as the upper bound. | [FT] `web/openai_computing_3sat_threshold.txt` |
| Panchenko, "The Mézard–Parisi formula", arXiv 2610.39545 (29 Oct 2026) | Matching lower bound, so the MP formula holds for random K-SAT, K >= 2, at positive temperature. No threshold numbers. Does not mention Vorobyev in the portion read. | [ABS] + partial HTML |

**Verdict on novelty.**
- The conceptual statement "the 1RSB value is an upper bound" is about 20 years old: conditional in 2002, unconditional by
  2011/2018.
- A rigorous numerical certificate below 4.4898 did not exist before Vorobyev, as far as this search reaches.
- Vorobyev's contribution is therefore (a) a zero-temperature energetic functional with a finite-atom or continuous trial law
  that can be evaluated exactly, (b) the exact certificate, and (c) the Lean formalization. The number itself (about
  4.2667-4.268) was expected.
- Caveat: Panchenko–Talagrand 2004 and Talagrand's book were not read, so an earlier numerical evaluation there cannot be ruled
  out absolutely. None of the 2026 papers that survey this history (OpenAI, Pei, Panchenko) mentions one.

## 5. Competing 2026 work and AI-lab repositories

- **No other 3-SAT upper bound below 4.4898** was found on arXiv, ECCC, Zenodo or the web.
- **OpenAI math repo** (github.com/openai/math, CONTENTS.md read [FT]): family **235** "Limiting random SAT thresholds,
  sharp variance and computability". It contains:
  - "A Limiting Satisfiability Threshold for Every Fixed Clause Size" (25 Sep 2026)
  - "Variance of the Random k-SAT Hitting Time" (27 Sep 2026)
  - "Computing the Random 3-SAT Threshold" (27 Sep 2026)
  - "Linear Variance of the Random 3-SAT Hitting Time" (5 Oct 2026)

  It credits Carenini with priority. Lean doc 235 formalizes existence and computability with **no numerical k=3 bound**.
  Family 221 (Mézard–Parisi for even-arity diluted models) is not about k-SAT thresholds. Family 102 uses 3SAT only as a
  reduction source.
- **Carenini**, ECCC TR26-229 (5 Oct 2026): polynomial scaling window O(n^{1/2+1/k}), giving threshold existence for all
  k >= 3. Also ECCC TR26-145 and arXiv 2609.26222 "The Scaling Window of Random k-SAT" give O(n/log n) [ABS/SNIP].
- **Gamarnik**, arXiv 2611.10139 (6 Nov 2026): exposition of the OpenAI proof. No mention of Vorobyev or of any numbers [ABS + HTML].
- **DeepMind / AlphaEvolve / AlphaProof**: nothing on SAT thresholds found. The AlphaEvolve TCS work is MAX-k-CUT gadgets [SNIP].
- **Anthropic**: nothing found.

## 6. Likely referees or interested people (public roles only)

- **Dimitris Achlioptas** and **Ricardo Menchaca-Méndez**: energetic interpolation, which v1 names as its closest predecessor.
  Achlioptas also wrote the Achlioptas–Peres bounds table.
- **Dmitry Panchenko**: PT bounds and the 2026 Mézard–Parisi formula for K-SAT. He is the natural expert on whether the
  zero-temperature functional is valid.
- **Marc Lelarge** (and **Mendes Oulamara**): combinatorial interpolation covering k-SAT; Vorobyev cites their condition (4) and eq. (30).
- **Silvio Franz** (and **Michele Leone**): the original replica bounds; they predicted that the 1RSB value is an upper bound.
- **Josep Díaz, Lefteris Kirousis, Dieter Mitsche, Xavier Pérez-Giménez**: holders of the 4.4898 record.
- **Stephan Mertens, Marc Mézard, Riccardo Zecchina**: the cavity values the bound is compared against.
- **Federico Ricci-Tersenghi, Guilhem Semerjian**: cavity and population-dynamics numerics [MEM].
- **Per Håkan Lundow, Klas Markström**: the 4.262 Monte Carlo claim. A rigorous 4.2668 is relevant to their conjecture of a
  critical k_c.
- **Nike Sun, Allan Sly, Jian Ding**: the large-k proof, whose upper-bound half uses interpolation.
- **Amin Coja-Oghlan, Konstantinos Panagiotou**: k-SAT threshold asymptotics; Coja-Oghlan has active 2026 random-CSP work.
- **David Gamarnik**: interpolation (Bayati–Gamarnik–Tetali), and the 2026 exposition of the threshold conjecture.
- **Gaia Carenini**: the 2026 threshold existence result.
- **Yan Ru Pei**: the only outside person known to have re-run the v1 certificate. A natural consumer of v2.
- **Youngtak Sohn, Will Perkins, Danny Nam**: rigorous 1RSB for random regular NAE-SAT and related models [MEM].
- Lean/mathlib reviewers of formal probability, for the Lean side.

## 7. Corrections to the task context

- "MMZ 4.26675 +- 0.00015": **confirmed**, arXiv v2, eq. (43). The error is 2 sigma of run-to-run spread, not a
  systematic bound. Journal year: RSA vol. 28 (2006); OpenAlex lists 2005 (online).
- "previous published rigorous upper bound 4.4898 (DKMP 2009)": **confirmed**. Conference version FSTTCS 2008; journal TCS 2009.
- v1 paper statement "Whether a_n converges ... is still open for random 3-SAT" (main.tex l.66): outdated by Carenini
  (ECCC, 5 Oct 2026) and OpenAI (25 Sep 2026), both public before v1 (6 Oct). Both are unrefereed claims.
- In MMZ notation, "alpha_s" is the stability point (4.15 for K=3). The SAT threshold is alpha_c.
