# Sharp Gaussian-mass maximality of ℤⁿ for integral unimodular lattices of rank n ≤ 51 and even unimodular lattices of rank 56 (computer-assisted)

**DOI:** [10.5281/zenodo.24885574](https://doi.org/10.5281/zenodo.24885574)  
**Zenodo record:** https://zenodo.org/records/24885574  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-06  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [rsd-unimodular-rank51-v1.zip](rsd-unimodular-rank51-v1.zip) (221,358 bytes, md5 `baaadb114c7959f8cb36de5c917b8ad7`)
- [rsd-unimodular-rank51.pdf](rsd-unimodular-rank51.pdf) (148,541 bytes, md5 `63ccc5c83d98138207f7ecd982d524af`)

## Description

Preprint, not peer reviewed; computer-assisted. For every positive-definite integral unimodular lattice $L\subset\mathbb{R}^n$ of rank $1\le n\le 51$ and every $t>0$, $\Theta_L(t)\le\Theta_{\mathbb{Z}^n}(t)$, with equality for some $t>0$ iff $L\cong\mathbb{Z}^n$ (Theorem 3). We also prove $\Theta_L(t)<\Theta_{\mathbb{Z}^{48}}(t)$ for every even unimodular lattice of rank $48$ (Theorem 2, standalone) and $\Theta_L(t)<\Theta_{\mathbb{Z}^{56}}(t)$ for every even unimodular lattice of rank $56$ (Theorem 4), and a $D_r$-gluing reduction (Theorem 1).
Background. Kominers (arXiv:2606.01347v1) proved the inequality for integral unimodular lattices of rank $n\le 32$ and for even unimodular lattices of rank $40$ (Section 7 of that paper treats rank $48$). Uygun claims ranks $33\le n\le 44$ in unrefereed Zenodo records (doi:10.5281/zenodo.24602692, 24602654); Shi–Dai–Solé (arXiv:2611.19749v3) treat extremal Type I/II lattices and selected ensembles. Our ranks $45\le n\le 51$ and the rank-$56$ case go beyond these as far as we found; searches of arXiv, OpenAlex, Zenodo and the web dated 6 December 2026 found no earlier proof. This is not a claim of priority.
Method. Splitting off root sublattices $D_r$ and $E_8$ gives a lower-rank unimodular lattice; theta-series coefficient constraints from modular forms of weight $n/2$ and two-piece rational identities with a single pivot, checked over $\mathbb{Q}$ with Sturm counts, close each rank.
Verification. From the archive root, python3 verify_unimodular_proof.py (requires SymPy; about $1.2$ s) and python3 referee/independent_verify.py (standard library only; about $0.3$ s, with built-in and scratch mutation tests rejected) re-check the certificates in odd_33_51_certificates.json and the even-rank arguments; test_explicit_lattices.py compares explicit lattices at 50 digits. Logs are in logs/.
Scope and limits. Theorems 3 and 4 rely on results of Kominers (arXiv:2606.01347v1: Theorem 1.1, Proposition 5.1 and several lemmas), which is itself unrefereed; Theorem 2 is standalone. The method fails at $n=52$. Integral unimodular lattices only; the case of general (non-integral) lattices is not addressed. The rank-reduction and modular-form arguments are paper proofs, reviewed by one independent AI referee, not a human referee. Prepared with substantial help from AI assistants (Claude, Anthropic); the author directed the work.
