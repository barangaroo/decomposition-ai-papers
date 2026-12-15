# Skeptic review of verify/literature (X-107), 2026-11-28

Scope: tried to refute each main claim of LITERATURE.md and the agent's JSON. Method: re-ran public API queries myself
(raw outputs in `api/`), re-read the saved local texts at the cited lines, downloaded and read the Achlioptas-Peres
paper (`dl_ap/ap.pdf`, `ap.txt`), and did the numeric comparisons in exact arithmetic (`fm.py`). The literature agent
ran no code of its own beyond pdf2txt.py, so there was nothing else to re-run.

## Confirmed (could not refute)

- arXiv 2610.10599 has only v1, submitted 2026-10-06T22:08:39Z (arXiv API + abs page).
- Zenodo concept 23120100: versions API total = 1 (23120101, v1.0.0). No v2 deposit.
- GitHub releases: v1.0.0 2026-10-03T09:19:33Z, v2.0.0 2026-10-19T22:47:41Z, v2.0.1 2026-10-20T09:36:38Z;
  1 star, 0 forks, 0 issues/PRs in any state (I also queried state=all and the forks list).
- OpenAlex W7221102324: cited_by_count 0, `filter=cites:` count 0.
- Semantic Scholar: the agent's own saved `web/s2.json` is an HTTP 429 error, not a result. So its evidence file does
  not support the claim. My retry: the paper endpoint also returned 429, but the citations endpoint returned
  `{"offset":0,"data":[]}`. The claim survives on my evidence, not on theirs.
- HN Algolia: the only hits for "2610.10599" or "3-SAT 4.268" are unrelated (2011 and 2021). MathOverflow API: none.
- MMZ Table 1 and eq. (43) match the local text exactly. alpha_c(3) = 4.26675 +- 0.00015, where the error is
  2 sigma of the run-to-run spread. alpha_s is the stability point. Fig. 4 gives a single K = 4 run at 9.9324.
- 4.266785 - 4.26675 = 7/200000 exactly, inside the interval. 4.268 - 4.26690 = 11/10000.
- Pei preprint (Zenodo 24122330, 2026-11-10): the values, the k=3 reproduction digits, the "three programs that share no
  code", "not formally verified", the 4.26679 float crossing, and the citation of the v2 release all match the text.
- Franz-Leone l.1190-1195: says MPZ's 4.256 is an upper bound under an extra overlap-positivity hypothesis. Matches.
- AMM ICALP 2012 §7: gives the formula E[min(Poi,Poi)] without a k-SAT number. The explicit result is the 2+3 mixture
  with eps = 1e-4. Matches.
- Menchaca-Mendez thesis: gives 4.69, and 4.67 in a footnote, from Monte Carlo population dynamics. It says "To get
  rigorous bounds, we must compute the expectations explicitly". It also says it found no convex combination with
  better bounds. Matches, and it is non-rigorous.
- LO Table 1 covers independent sets only. Condition (4) "p is even or f_p >= 0" matches.
- DDHM p.6 quotes "10.217 based on counting locally maximal assignments [11 = Dubois-Boufkhad]". Matches.
- Carenini ECCC TR26-229: dated 5 Oct 2026 on the ECCC page. Gamarnik 2611.10139: 2026-11-06. Panchenko 2610.39545:
  2026-10-29. DKMP 0807.3600 abstract: 4.4898. Lundow-Markstrom abstract: <= 4.262 under a monotonicity assumption.
  DSS abstract: k >= k0. All match.
- OpenAI "Computing" paper: cites 4.4898 and gives no numeric upper certificate (grep for 4.x/5.x values).
- v1 main.tex l.66: "still open for random 3-SAT". Matches. The "independent human verification" quote is at l.775,
  not l.759-766, a minor location slip.
- Achlioptas-Peres table (I downloaded and read it): upper bounds 4.51, 10.23, 21.33, 87.88 for k = 3, 4, 5, 7,
  citing [9] Dubois-Boufkhad 1997, [10] DBM 2000 and [19] KKKS. There is no k = 6 column. The agent marked this [FT],
  but no local copy was in web/. The values are nonetheless right.

## Refuted or weakened

1. **"k = 6: none published."** This is false as stated. The Franco-Paull (1983) first-moment bound is published for
   every k, and AP cite it. At k = 6 it gives r* = ln2/ln(64/63) = 44.0139... (Decimal, 60 digits). LITERATURE.md even
   quotes ~44.014 and still says "none published". Also, Dubois-Boufkhad 1997 is titled "A general upper bound for
   ... random r-SAT", so it very likely gives a k = 6 value, but nobody read it. Correct statement: the best published
   k = 6 bound is at most 44.014 (first moment), and possibly lower via DB 1997 or KKKS (unread).
2. **"Strongest rigorous bounds k = 5: 21.33, k = 7: 87.88."** These are unconfirmed as the *strongest*. At k = 4, AP's
   table has 10.23 while DDHM quotes DB 1997 at 10.217, so AP's table does not reflect DB's refined count. DB's method
   could therefore beat 21.33 and 87.88 too. Nobody read DB. "Best published" for k = 4, 5, 7 should be marked secondary
   and unverified.
3. **Independence of the §3 table.** The agent's k = 4..7 prior-bound column reproduces Pei's Table 1 almost word for
   word: 10.217 "as quoted in [5]", 10.23/21.33/87.88 from [2], k = 6 "none located", and the 43.508 remark. Pei
   writes that he "did not read [8] beyond the value quoted in [5]". The literature agent shares that blind spot, so
   this is one secondary chain, not two checks.
4. **Pei as an "independent" check of v1.** Pei's Program 1 is described as "the direct port of [21, §6]". All three of
   his programs evaluate the same functional (1.1), which is Vorobyev's (16) and (20) written for k literals. Pei then
   compares digit by digit with Vorobyev's printed values. The agent's wording "partial independent check of the
   arithmetic only" is acceptable, but it should say: same method and same functional, different code. It confirms the
   evaluation, not the functional or the reduction. Pei's numbers were not re-run by anyone in this audit.
5. **"Lelarge-Oulamara made the bound unconditional for k-SAT."** §0 states this as fact. LO never mentions k-SAT in
   its hypotheses; the coverage is Pei's inference from condition (4). LO also works at positive temperature with
   bounded theta (|theta| <= kappa), so the zero-temperature use needs a limit. §4 marks this "(per Pei)"; §0 does not.
   This is a soft overstatement.
6. **Cavity-consistency nuance the agent glossed over.** At k = 5, Pei's 21.1175 is 1/2000 below the MMZ 7th-order
   series value 21.118. At k = 7, 87.786 is 1/250 below the population value 87.79. Neither has an error bar, so there
   is no contradiction. But "tightly consistent" understates that two certified values sit below one of the two cavity
   estimates. A precise cavity value above them would mean an error in Pei, or a failure of 1RSB.
7. **Search gap (minor).** MathWorld cites paperformalizer.org, a site that formalizes AI-generated papers. The agent
   did not check it. I checked the index: 18 papers, none by Vorobyev and none on the 3-SAT upper bound. No change to
   the conclusion.

## Not done by me
- Reddit and X were not searched (same limits as the agent).
- DB 1997, KKKS 1998, PT 2004 and Talagrand 2011 were not read.
- Pei's code was not run.
- The alphaxiv listing and the ResearchGate entry were not checked.
