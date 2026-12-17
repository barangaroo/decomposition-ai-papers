# Prior-work sweep: chi-rn-updates-2026-12

Date: 2026-12-16.

## Targets checked

1. $\chi(\mathbb{R}^{12}) \le 367{,}416 = 56 \cdot 3^8$ (prior best known to us: $400{,}221 = 61 \cdot 3^8$, Pullagurla, Zenodo `10.5281/zenodo.24533701`, 2026-11-25; earlier $3^{12} = 531{,}441$, Arman–Bondarenko–Prymak–Radchenko 2024, `10.37236/11794`, and Ivanov–Glushkova, `arXiv:2609.20436`).
2. $\chi(\mathbb{R}^9, [1, 2]) \le 327{,}680 = 5 \cdot 16^4$ (prior best known to us: $393{,}216 = 6 \cdot 16^4$, Pullagurla, Zenodo `10.5281/zenodo.24533701`, 2026-11-25).
3. $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 331{,}776 = 16 \cdot 12^4$ (prior best known to us: $371{,}293 = 13^5$, Pullagurla, Zenodo `10.5281/zenodo.24533701`, 2026-11-25).
4. $\chi(\mathbb{R}^{10}, [1, 2]) \le 1{,}638{,}400 = 25 \cdot 16^4$ (prior best known to us: $2{,}818{,}048 = 43 \cdot 16^4$, Pullagurla, Zenodo `10.5281/zenodo.24533701`, 2026-11-25).

## Channels searched (2026-12-16)

Note: direct automated HTTPS API queries encountered local TLS certificate errors (`CERTIFICATE_VERIFY_FAILED`); each channel was therefore checked via web search and direct inspection of the cited repositories and preprints on 2026-12-16.

1. **Ryan Ding's repository `https://github.com/RyanFDing/math-bounds-2026` (releases `v1.2.0` and `v1.3.0`, Zenodo `10.5281/zenodo.25033718`, December 2026)** — inspected directly (`README.md`, `SUMMARY.md`, `chromatic/chi14/SPEC14.md`, `reviews/review2/`):
   - Reports $\chi(\mathbb{R}^{10}) \le 21{,}609$ (superseding Pullagurla's $31{,}213$, `10.5281/zenodo.24524903`), $\chi(\mathbb{R}^{11}) \le 115{,}248$ (superseding $137{,}781$), and $\chi(\mathbb{R}^{14}) \le 3{,}720{,}087$ (superseding $4{,}251{,}528$); these three bounds are cited from Ding's repository and not re-verified inside this archive.
   - Contains **no** bound on $\chi(\mathbb{R}^{12})$ and **no** bounds on $\chi(\mathbb{R}^d, [1, \ell])$ for $\ell > 1$.
   - Introduces the two-layer deep-hole displacement lemma (Lemma C) and strip lemma (Lemma D) in `chromatic/chi14/SPEC14.md`, and applies exact Delaunay cell enumeration + volume-identity verification in dimension 10; we credit Ryan Ding explicitly for these methods.

2. **arXiv / OpenAlex / Zenodo / GitHub / web searches (2026-12-16):**
   - Queries (including `site:openalex.org "chromatic number" "Euclidean" 2025 OR 2026` and `"openalex" OR "citing" "Ivanov" "Glushkova" "chromatic number"`): `"chromatic number" "R^12" OR "12-dimensional" "400221" OR "367416" OR "Ryan Ding" OR "Ivanov" "Glushkova"`; `"chromatic number" "forbidden interval" "[1, 2]" OR "[1, 3/2]" "R^9" OR "R^10" "2026"`; `site:zenodo.org "chromatic number" "R^12" OR "400221" OR "393216" OR "371293" OR "2818048" OR "Ryan Ding"`; `site:github.com "chromatic number" "R^12" OR "chi(R^12)" OR "RyanFDing" OR "math-bounds-2026"`; `"Ivanov" "Glushkova" "chromatic number" 2026`; `"2609.20436" OR "Pullagurla" "chromatic number" 2026`.
   - OpenAlex & arXiv hits: Ivanov–Glushkova (`arXiv:2609.20436`, September 2026, bounds in $\mathbb{R}^4, \mathbb{R}^5, \mathbb{R}^7, \mathbb{R}^9, \mathbb{R}^{10}$, exact widths $\ell < \sqrt{7/6}$ for $n \in \{4, 6, 8, 24\}$ and $\ell < \sqrt{3/2}$ in dimension 12); Pullagurla's November 2026 Zenodo records (`10.5281/zenodo.24521413`, `24521608`, `24523816`, `24524903`, `24526911`, `24533701`); Davies (`arXiv:2610.12301`, measurable obstructions and lower bounds).
   - No earlier proof or claim was found improving $\chi(\mathbb{R}^{12}) \le 400{,}221$, $\chi(\mathbb{R}^9, [1, 2]) \le 393{,}216$, $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 371{,}293$, or $\chi(\mathbb{R}^{10}, [1, 2]) \le 2{,}818{,}048$.

This search is dated 2026-12-16 and is not a claim of priority.
