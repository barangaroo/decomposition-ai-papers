# Quantum Wielandt Bounds, Multiplicative-Index Sharpness, and Exact Primitivity Indices in Low Dimensions (Lean 4 and Computer-Assisted)

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-07 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24914421.svg)](https://doi.org/10.5281/zenodo.24914421)

- **Read:** [quantum-wielandt-primitivity-indices.pdf](quantum-wielandt-primitivity-indices.pdf) · [web page](https://decomposition.ai/papers/quantum-wielandt-primitivity-indices/) · [Zenodo record](https://zenodo.org/records/24914421)
- **Cite:** [doi:10.5281/zenodo.24914421](https://doi.org/10.5281/zenodo.24914421) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** quantum Wielandt inequality, primitive quantum channels, primitivity index, injectivity index, multiplicative domain, bistochastic channels, Lean 4

## Abstract

We study the primitivity index $q(\Phi)$ of primitive maps on $M_D(\mathbb{C})$, the injectivity index $w(S)$ of matrix subspaces and the multiplicative index $\kappa(\Phi)$. Preprint, not peer reviewed.

- **Theorem 1.** The qubit map $\phi_2(X)=A_2^*XA_2+B_2^*XB_2$ is primitive, unital and completely positive with $q(\phi_2)=3>2(2-1)^2$, which contradicts Theorems A and B of Ekblad (Linear Algebra Appl. 731, 2026). The same qubit map appears in Vats (Zenodo, doi:10.5281/zenodo.24737246, Proposition 6.1). We locate the gap in the proof of Ekblad's Corollary 3.4 (a trace step valid only for the tracial state), show that Corollary 3.6 fails in every $D\ge 2$, and prove $q_{\mathrm{bistoch}}(2)=2<q_{\mathrm{CPTP}}(2)=q_{2\text{-pos}}(2)=q_{\mathrm{Schwarz}}(2)=w(2)=3<q_{\mathrm{pos}}(2)=4$.
- **Theorem 2.** For every $D\ge2$, an explicit two-Kraus channel $\mathcal{E}_D$ (also in Vats, Theorem 4.1, building on Yu, doi:10.5281/zenodo.24562446) has $q=i=D^2-D+1$, with closed-form faithful fixed state $\varrho_D=(2D-1)^{-1}(I_D+A_D)(I_D+A_D)^*$.
- **Theorem 3.** For every $D\ge 2$, an explicit primitive bistochastic channel has $\kappa=2D-2$, so the bound $\kappa\le 2D-2$ of Jaques–Rahaman (2018) and Rahaman (2020) is attained.
- **Theorem 4.** For every primitive bistochastic channel, the spans $S^k$ of Kraus words grow strictly until they fill $M_D$, giving $q(\Phi)\le w(\Phi)\le D^2-\dim S+1$; non-bistochastic examples at $D=4,5$ show bistochasticity is needed. Explicit completely singular primitive bistochastic channels exist for every $D\ge 3$.
- **Theorem 5.** $q_{\mathrm{bistoch}}(3)=5$, and $w(3)=7$ for primitive subspaces of $M_3(\mathbb{C})$ (computer-assisted determinant certificates); $q_{\mathrm{CPTP}}(3)=7$ is due to Vats.
- **Theorem 6.** $q(\Phi)\le 10$ for every primitive bistochastic Schwarz map on $M_4(\mathbb{C})$, so $8\le q_{\mathrm{bistoch}}(4)\le 10$.

**Background.** Sanz, Pérez-García, Wolf and Cirac (2010) introduced the quantum Wielandt inequality; Michałek–Shitov (2019) and Shitov (Ann. Henri Poincaré, 2026) bound $w(D)$; Aubrun–Bai (2024) computed $q_{\mathrm{pos}}(2)$ and $q_{\mathrm{CPTP}}(2)$. The unreviewed Zenodo preprints of Yu (26 Nov 2026) and Vats (2–3 Dec 2026) precede this work for the qubit counterexample, the family $\mathcal{E}_D$, $q_{\mathrm{CPTP}}(3)=7$ and $q_{\mathrm{bistoch}}(4)\ge 8$. A search of arXiv, OpenAlex, Crossref, Zenodo and the web on 7 December 2026 found no earlier proof of the other results. This is not a claim of priority.

**Verification.** Two Lean 4 projects (Mathlib; 20 theorems, no `sorry`, standard axioms only) formalize Theorem 1 Parts 1–2 at $D=2$, the all-$D$ statements of Theorems 2 and 3 (positivity and multiplicative-domain parts), and Theorems 4A–4B. Two exact-arithmetic Python verifiers (`verify_t3_sympy.py`, and `verify_t3_cleanroom_stdlib.py` using the standard library only) check the remaining computations with 10 mutation tests each; both exit $0$ in under $10$ s.

**Scope and limits.** Theorem 1 for $D\ge3$ and Part 3, primitivity of the bistochastic families, Theorem 4C and Theorems 5–6 are proved on paper with computer checks of the finite steps, not in Lean. The exact value of $q_{\mathrm{bistoch}}(4)$ and $O(D^2)$ bounds for 2-positive and Schwarz maps in $D\ge3$ remain open.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [quantum-wielandt-primitivity-indices-v1.zip](quantum-wielandt-primitivity-indices-v1.zip) | 326,539 | `a3a9f5b1141ca2828c241ff09a99e67a` |
| [quantum-wielandt-primitivity-indices.pdf](quantum-wielandt-primitivity-indices.pdf) | 220,370 | `a102d9aec35ff643a9c7d65e3037dbe9` |

## How to cite

```bibtex
@misc{pullagurla_quantum_wielandt_primitivity_indices,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Quantum Wielandt Bounds, Multiplicative-Index Sharpness, and Exact Primitivity Indices in Low Dimensions (Lean 4 and Computer-Assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24914421},
  url          = {https://doi.org/10.5281/zenodo.24914421}
}
```
