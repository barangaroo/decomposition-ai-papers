# Prior-work search for version 3, 24 December 2026

Question: upper bounds for $H_4^s$, the largest number of smaller positive homothets needed to
cover a centrally symmetric convex body in $\mathbb{R}^4$ (by Boltyanski's theorem, also the number
of directions needed to illuminate its boundary), and bounds stated with opposite pairs of directions.

## 1. Automated searches

Queries (each sent to every channel below):

1. Hadwiger covering centrally symmetric convex bodies R^4
2. illuminating directions centrally symmetric convex bodies dimension four
3. illumination number symmetric convex body four dimensions
4. H_4^s Hadwiger covering
5. opposite pairs illumination convex body

Channels: arXiv API; OpenAlex (works matching each query, works citing arXiv:2404.00547 and works
citing doi:10.5281/zenodo.24620286, and later works of the first author of each); TheoremSearch
(theorem statements); zbMATH Open; Zenodo (records API); GitHub (repositories, forks, pull
requests, issues and code).

Failed or degraded channels, stated plainly: the OpenAlex queries were answered through the
Crossref fallback (OpenAlex did not return results within its rate limit), so citation lists and
author lists come from Crossref; no author record was found for the Zenodo record
doi:10.5281/zenodo.24620286. No channel returned an error.

Relevant hits and verdicts:

| Hit | Channel | Verdict |
|---|---|---|
| Xiang, *Thirty illuminating directions for centrally symmetric convex bodies in dimension four*, doi:10.5281/zenodo.25138401 | Zenodo | Proves $H_4^s \le 30$ (fifteen opposite pairs). Smaller than 46. Cited in the paper. |
| `andriyprm/illumination22` | GitHub | Repository of the 22-direction note (hexagon:2612.03105v1). Smaller than 46. Cited in the paper. |
| Arman, Bondarenko, Prymak, *On Hadwiger's covering problem in small dimensions*, doi:10.4153/S0008439525000384; erratum doi:10.4153/S0008439526101957 | OpenAlex citers, zbMATH | Peer-reviewed bound $H_4^s \le 72$; the erratum corrects an author name and an e-mail address only. Cited. |
| Prymak, Shepelska, *On the Hadwiger covering problem in low dimensions* (2020) | zbMATH | $H_4 \le 96$ for all convex bodies. Cited. |
| Lassak (1984); Sun, Vritsiou (2025); Arman, Kaire, Prymak (cap bodies) | zbMATH, TheoremSearch | Special classes or dimension three. Cited where used. |
| Other hits (packing, covering functionals, blocking numbers, unrelated Zenodo records) | all | Not about $H_4^s$. |

The automated queries did not return Prymak's 32-direction preprint (Hexagon) or the
28-direction record of Peng and Wu. They were found by the searches in Section 2.

## 2. Searches by hand

- Hexagon catalogue (hexagonmath.org/search), queries "illumination", "illuminating", "Hadwiger",
  "opposite directions", "centrally symmetric convex". Relevant: hexagon:2612.00234v1 (Prymak, 32
  directions, dated 2 December 2026), hexagon:2612.01867v1 (Xiang, 30, dated 13 December 2026),
  hexagon:2612.03105v1 (22 directions, dated 16 December 2026; listed under Andriy Prymak, whose
  title-page note says ChatGPT generated it and he curates it without claiming authorship). Not relevant:
  hexagon:2612.01032v1 (finite boundary sets and prescribed cube corners), hexagon:2612.04218v1
  (mirror rooms), and works on complex bodies.
- Zenodo title searches "illuminating AND directions", "illumination AND symmetric",
  "Hadwiger AND covering", "Hadwiger AND illumination", "illuminated AND pairs". Relevant:
  Peng and Wu, *Twenty-Eight Illuminating Directions ...*, doi:10.5281/zenodo.25142738 (version
  1.1.0; version 1.0.0 doi:10.5281/zenodo.25139110), 13 December 2026, 28 directions; Xiang
  (above); Uyar, doi:10.5281/zenodo.24852143, 5 December 2026, $H_4 \le 92$ for all convex bodies;
  this record's versions 1 and 2.
- Zenodo record of Pieck: concept doi:10.5281/zenodo.24619922 with versions v1.0
  (doi:10.5281/zenodo.24619923) and v1.1 (doi:10.5281/zenodo.24620286), both 28 November 2026,
  $H_4^s \le 60$.
- Zenodo record of Peng and Wu, doi:10.5281/zenodo.24898215 (version 3.0.0, 6 December 2026):
  bounds 30, 28 and 26 under additional hypotheses; states (p. 2) that the general bound given by
  these results and Prymak's is still thirty-two.
- GitHub repository searches "hadwiger covering 4d", "illumination 4d", "illuminating directions",
  "illumination centrally symmetric", "hadwiger 4d symmetric". Relevant:
  `zxcipo753/hadwiger-covering-4d-symmetric-28` (Peng and Wu, created 13 December 2026),
  `xccElephant/illumination-4d-cs` (Xiang, created 12 December 2026 UTC).
- Reference lists read: Prymak (hexagon:2612.00234v1), Xiang (hexagon:2612.01867v1), Peng and Wu
  (doi:10.5281/zenodo.25142738), the 22-direction note (hexagon:2612.03105v1). They cite no bound
  below 22.

## 3. Verdict

The bound 46 of this record is not the best known bound: Prymak's 32 (dated 2 December 2026)
appeared on Hexagon at 18:15 UTC on 2 December 2026, about five hours before version 1 of this record
(Zenodo, 23:01 UTC the same day), and 30, 28 and 22 followed. Version 3 states
this in the abstract, Section 2 and Table 1. We found no bound below 22. The method of this record
(John position with a fixed $I_h$-invariant set of 46 directions, and the Lean formalisation) is
kept for its own sake. This is a report of our searches, not a claim of priority.
