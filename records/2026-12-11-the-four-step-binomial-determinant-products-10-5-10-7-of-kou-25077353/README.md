# The four-step binomial determinant products (10.5)–(10.7) of Koutschan, Krattenthaler and Schlosser, by octahedral harmonics (computer-assisted)

**DOI:** [10.5281/zenodo.25077353](https://doi.org/10.5281/zenodo.25077353)  
**Zenodo record:** https://zenodo.org/records/25077353  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-11  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [kks-four-step-products.pdf](kks-four-step-products.pdf) (131,731 bytes, md5 `ac2cf93a77667ac823e740fc7caccad9`)
- [kks-four-step-products.zip](kks-four-step-products.zip) (167,176 bytes, md5 `4610e7980c683fe8b34890e1cf45b688`)

## Description

Computer-assisted proof; preprint, not peer reviewed. Let $G_{\alpha,\beta,\gamma,\delta}(n)=\det_{0\le i,j
Background. The conjecture is stated in C. Koutschan, C. Krattenthaler and M. J. Schlosser, J. Symbolic Comput. 127 (2025) 102352 (arXiv:2401.08481v1, Conjecture 23). Chen, Chern and Yoshida (arXiv:2507.15665v2, Theorem 5.1) proved (10.8) and (10.9). Lean 4 proofs of the shift identities (10.10)–(10.12) of the same conjecture are public in the trureturing repository (October 2026); we did not check them. For one of the two characters used here, the determinant of the underlying Fischer inner product is, up to a power of two, the reciprocal of the determinant in a theorem of Dunkl (arXiv:math/0207122v1, Section 3, Theorem 3); we compared the two formulas for $2\le n\le40$. Searches of arXiv, OpenAlex (including the works citing the source), Zenodo, GitHub and the web on 11 December 2026 found no earlier proof of (10.5), (10.6) or (10.7); on that day they were listed as open problems by the Lean4Human project. This is not a claim of priority.
Method. A binomial Vandermonde factor is removed from each determinant. The remaining small determinant is a block of Krawtchouk coefficients, and it is a block of the projection onto a character space of the octahedral group acting on binary forms. Its determinant is the reciprocal of a Gram determinant, computed by restricting ternary harmonic polynomials to the null cone; the radial decomposition follows Dunkl. The resulting factorial product is compared with the conjectured gamma products by induction on $n$ in steps of four.
Verification. The reductions and the Gram determinant formula are proved on paper. The last step is computer-assisted: twenty symbolic step identities and the base cases $n\le16$ are verified by harmonic_product_check.py and are not written out. The archive also contains exact-arithmetic tests: the five determinants against the printed products for $n\le24$, the Gram formula against direct Gram determinants, 220 comparisons tying the encoded step to the Gram formula, and mutation tests. The checks are assert statements, so the programs must not be run with Python's optimisation flag. Run bash reproduce.sh (Python 3 with SymPy; about 16 s on an Apple M5 Max).
Scope and limits. The twenty step identities exist only as a program and its output. A corollary of (10.7)–(10.9) gives closed forms for thirteen further determinants; it is conditional on (10.10)–(10.12), whose Lean proofs we did not check, and nine of the thirteen already followed from earlier work. A 1981 paper of Dunkl on cube-group harmonics and Krawtchouk polynomials (Math. Z. 177) was not read. Numbers of the sources were read in the arXiv versions. The proof is not formalised and has not been checked by a specialist; it was reviewed by a separate AI system.
