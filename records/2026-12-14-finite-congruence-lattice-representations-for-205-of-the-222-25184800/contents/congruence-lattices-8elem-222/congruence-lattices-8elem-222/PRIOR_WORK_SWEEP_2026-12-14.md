# Prior Work Search Log: 8-Element Finite Congruence Lattices

**Date:** 2026-12-14  
**Problem:** Classification of all 222 non-isomorphic 8-element finite lattices (OEIS A006966: 1, 1, 1, 2, 5, 15, 53, 222) with respect to the finite lattice representation problem (FLRP): determining which 8-element finite lattices are isomorphic to the congruence lattice $\operatorname{Con}(\mathcal{A})$ of a finite algebra $\mathcal{A}$ (and hence whether the minimum size $|L_0|$ of a non-representable finite lattice satisfies $|L_0| \ge 9$ or $|L_0| = 8$).

---

## 1. Live Search Scope and Channels (2026-12-14)

On 2026-12-14 we searched arXiv, OpenAlex (including forward citations of arXiv:1204.4305v3 and subsequent publications of William DeMeo), Zenodo (DataCite), GitHub, and the web (`universalalgebra.org/flrp/status/`, `proofatlas.ai`, Google Scholar / web index) using `06_LAB/tools/prior_work.py` and targeted manual queries:

- Queries run via `prior_work.py`:
  1. `"8-element congruence lattices"`
  2. `"eight-element lattice congruence"`
  3. `"Palfy Pudlak 8-element"`
  4. `"finite lattice representation problem"`
  5. `"DeMeo congruence lattice"`
  6. `"Lupini congruence lattice"`
  - Source tracking: `--source 1204.4305` (OpenAlex citers and later works of William DeMeo).
  - Channel errors reported by `prior_work.py`: two arXiv queries (`"DeMeo congruence lattice"` timed out; `"Lupini congruence lattice"` returned HTTP 429). Both were checked manually via web search restricted to `site:arxiv.org` on 2026-12-14, returning no 2026 arXiv paper closing the 8-element lattices.
- Additional manual web/Zenodo/site queries on 2026-12-14:
  - `site:universalalgebra.org "222" OR "Chenxiao Tian" OR "eight-element" OR "L_7"` (fetched live page `https://universalalgebra.org/flrp/status/`)
  - `site:zenodo.org "congruence lattice" OR "Palfy-Pudlak" OR "Lupini" lattice 2026`
  - `"congruence lattice" "8-element" OR "eight-element" OR "222" Palfy Pudlak DeMeo Lupini 2026`
  - `"2610.33305" OR "Congruence lattices of 2-valued unary algebras" Dorman Horvath`
  - `site:proofatlas.ai "congruence" OR "lattice" OR "Palfy" OR "eight-element" OR "222"`

**Priority statement:** We found no prior classification or complete representation census of the 222 eight-element finite lattices in arXiv, OpenAlex, Zenodo, GitHub, or the web as of 2026-12-14; this is not a claim of priority.

---

## 2. Verified Baseline Literature

1. **Pálfy and Pudlák (1980).** Péter P. Pálfy and Pavel Pudlák, *"Congruence lattices of finite algebras and intervals in subgroup lattices of finite groups"*, *Algebra Universalis* **11** (1980), 22–27, doi:10.1007/BF02483080 (as cited in DeMeo 2012, arXiv:1204.4305v3; full text not read). Established that every finite lattice is isomorphic to the congruence lattice of a finite algebra if and only if every finite lattice is isomorphic to an interval in the subgroup lattice of a finite group.
2. **Pudlák and Tůma (1980).** Pavel Pudlák and Jiří Tůma, *"Every finite lattice can be embedded in a finite partition lattice"*, *Algebra Universalis* **10** (1980), 74–95, doi:10.1007/BF02482893 (as cited in DeMeo 2012, arXiv:1204.4305v3; full text not read). Showed that every finite lattice embeds into the equivalence lattice $\mathrm{Eq}(A)$ of a finite set $A$.
3. **McKenzie (1984).** Ralph McKenzie, *"A new product of algebras and a type reduction theorem"*, *Algebra Universalis* **18** (1984), 29–69, doi:10.1007/BF01182247 (as cited in DeMeo 2012, arXiv:1204.4305v3; full text not read). Proved closure of finite representable lattices under ordinal sums.
4. **Kurzweil (1985) and Netter (1986).** Hans Kurzweil, *"Endliche Gruppen mit vielen Untergruppen"*, *J. Reine Angew. Math.* **356** (1985), 140–160, doi:10.1515/crll.1985.356.140, and Raimund Netter, *"Eine Bemerkung zu Kongruenzverbänden"*, preprint (1986) (both as cited in DeMeo 2012, arXiv:1204.4305v3, Section 2.2; full texts not read). Introduced the subdirect-power duality construction showing closure under order duals (see DeMeo 2012, arXiv:1204.4305v3, Theorem 2.2.2, printed p. 13 / PDF p. 23, and our self-contained proof in Section 3.5 of `paper/main.tex`).
5. **Tůma (1986).** Jiří Tůma, *"Some finite congruence lattices. I"*, *Czechoslovak Math. J.* **36(111)** (1986), 298–330 (as cited in DeMeo 2012, arXiv:1204.4305v3; full text not read). Established closure of finite representable lattices under finite direct products.
6. **Snow (2000).** John W. Snow, *"A constructive approach to the finite congruence lattice representation problem"*, *Algebra Universalis* **43** (2000), 279–293, doi:10.1007/s000120050159 (as cited in DeMeo 2012, arXiv:1204.4305v3, Lemma 2.3.1, printed p. 14 / PDF p. 24; full text not read). Proved the separation criterion for representing a $0$-$1$ sublattice of a representable lattice by adjoining 2-valued unary operations, including 2-component bounded parallel sums $L_1 \mp L_2$ of bounded representable lattices and representability of finite lattices of width at most 2. Our computational audit verified directly that 2-component bounded parallel sums cover 5 of the 65 non-classical 8-element lattices with disconnected interiors, and do not cover horizontal sums with non-bounded components or with three or more components.
7. **DeMeo (2012, 2013).** William J. DeMeo, *"Congruence lattices of finite algebras"*, Ph.D. thesis, University of Hawaii (2012), arXiv:1204.4305v3 (full LaTeX source read); see also *"Expansions of finite algebras and their congruence lattices"*, *Algebra Universalis* **69** (2013), 257–278, doi:10.1007/s00012-013-0226-3 (full text of journal version not read; thesis version read in full). Reduced the representation problem for all 53 finite lattices of order 7 to a single open lattice $L_7$ (Theorem 6.1.1, printed p. 54 / PDF p. 64), gave Freese's 16-element overalgebra for $L_9$ (Example 7.3.1, printed p. 72 / PDF p. 82), and proved the Lampe–DeMeo overalgebra theorems (Theorems 7.3.6 and 7.3.8, printed pp. 85 and 90 / PDF pp. 95 and 100).
8. **Seven-element frontier closure and negative-solution preprints (2026).**
   - **OpenAI (2026a, 2026b)**, *"Finite congruence lattices: characterization and undecidability"* (preprint, September 24, 2026, not peer reviewed; `github.com/openai/math`, Section 3, Proposition 3.2 and Theorem 3.4) and companion preprint *"A negative solution to the finite lattice representation problem"* (September 24, 2026, not peer reviewed; doi:10.83295/dgpk-emax). Proves $[\mathrm{PGL}_2(\mathbb{F}_2), \mathrm{PGL}_2(\mathbb{F}_{64})] \cong L_7$, establishing that every finite lattice of order at most 7 is representable, and claims a negative solution to FLRP and undecidability via large affine-geometry test lattices (leaving the 8-element census open).
   - **Chenxiao Tian (2026)**, *"The Exceptional Seven-Element Lattice as a Subgroup Interval in $\mathrm{PSL}_2(64)$"* (preprint, September 2026, as reported on William DeMeo's status page `https://universalalgebra.org/flrp/status/`, checked 2026-12-14; full text not read): independently proved the same subgroup interval ($\mathrm{PSL}_2(\mathbb{F}_{64}) = \mathrm{PGL}_2(\mathbb{F}_{64})$ in characteristic 2, with the same 43,680-element coset action), with a second representation in $\mathrm{Sp}_6(2)$ reported on the status page. DeMeo's status page states as of 2026-12-14: *"The census frontier is now the 222 lattices with eight elements, and the smallest height-two lattice with no known representation is $M_{16}$."*
   - Note: to keep our result unconditional and self-contained without relying on unrefereed preprints, our verifier independently certifies all 53 seven-element lattices directly from scratch, including an exhaustive verification of $L_7 \cong [\mathrm{PGL}_2(\mathbb{F}_2), \mathrm{PGL}_2(\mathbb{F}_{64})]$.
9. **Lupini (2026).** Martino Lupini, *"An eight-element parachute lattice and its dual: finite representations with two unary operations"*, Zenodo preprint (2026-10-02, not peer reviewed), doi:10.5281/zenodo.23105032. Represented 2 of the 222 eight-element lattices: in Lupini's orientation, the dual parachute lattice $\Lambda^{\mathrm{op}}$ (our canonical `id = 8`, 4 atoms and 2 coatoms) is realized directly as the subgroup interval $[D_6, \mathrm{PSL}_2(\mathbb{F}_{343})]$, and the parachute lattice $\Lambda$ itself (our canonical `id = 83`, 2 atoms and 4 coatoms) follows by Kurzweil's diagonal duality construction, with explicit 2-unary algebras in both orientations.
10. **Dormán, Kátai-Urbán, Horváth, and Waldhauser (2026).** Miklós Dormán, Kamilla Kátai-Urbán, Eszter K. Horváth, and Tamás Waldhauser, *"Congruence lattices of $2$-valued unary algebras"*, arXiv:2610.33305v1 (October 2026, abstract read; full text not read). Classifies 2-valued-unary representability for finite lattices of order at most 7; does not classify general finite-algebra representability of the 222 eight-element lattices.
11. **He (2026).** Zixuan He, *"Normal-subgroup representable lattices are not closed under quotients"*, Zenodo preprint (2026), doi:10.5281/zenodo.25144491. Concerns normal-subgroup lattices, a strictly narrower class than finite algebra congruence lattices.

---

## 3. Summary Comparison to Strongest Known Baseline

- **Author's tally of prior published/preprint coverage of the 222 eight-element lattices (as of 2026-12-14; not a count published elsewhere):** Classical reductions plus $|L| \le 7$ lifting (116 lattices: 15 distributive, 45 unique atom, 35 unique coatom, 1 affine plane $M_6$, 15 width at most 2, and 5 two-component bounded parallel sums) plus Lupini's 2 eight-element lattices (doi:10.5281/zenodo.23105032), totalling 118 / 222 lattices, leaving 104 eight-element lattices unclassified in the public literature known to us.
- **Note on unread full texts:** Pálfy and Pudlák (1980), Pudlák and Tůma (1980), McKenzie (1984), Kurzweil (1985), Netter (1986), Tůma (1986), Snow (2000), the journal version DeMeo (2013), Tian (2026), and Dormán et al. (2026) were not read in full; DeMeo's 2012 thesis (arXiv:1204.4305v3) and OpenAI (2026a) Section 3 were read directly. Every constructive theorem used in our verification pipeline (Birkhoff distributive unary algebras, finite direct products, Snow separation and ordinal-sum lifting, coset-action subgroup intervals, Kurzweil–Netter subdirect-power duality, Lampe–DeMeo Overalgebra II with filter-ideal coatom doubling, affine planes $M_{q+1}$, and Dickson classifications for $L_7$ and $\Lambda^{\mathrm{op}}$) is proved self-contained in Section 3 of `paper/main.tex` and verified on concrete finite instances by `verify/verify.py` and `verify/stress.py`.
