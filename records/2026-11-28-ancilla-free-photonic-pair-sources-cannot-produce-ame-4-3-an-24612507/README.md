# Ancilla-free photonic pair sources cannot produce |AME(4,3)⟩, and complex weights do not raise the three-photon GHZ ceilings

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24612507.svg)](https://doi.org/10.5281/zenodo.24612507)

- **Read:** [x46-photonic-ame43-hypergraph-ghz.pdf](x46-photonic-ame43-hypergraph-ghz.pdf) · [web page](https://decomposition.ai/papers/x46-photonic-ame43-hypergraph-ghz/) · [Zenodo record](https://zenodo.org/records/24612507)
- **Cite:** [doi:10.5281/zenodo.24612507](https://doi.org/10.5281/zenodo.24612507) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** quantum optics, photonic quantum experiments, perfect matchings, absolutely maximally entangled states, AME(4,3), GHZ states, hypergraphs, rigid hypergraphs, border rank, Lean 4, computer-assisted proof, SAT, RUP

## Abstract

In the graph model of linear-optical experiments with photon-pair sources, a four-photon experiment without ancillas or heralding is a weighted, edge-coloured $K_4$, and the produced state is a sum over its three perfect matchings.

- No such experiment produces the four-qutrit AME state $|\mathrm{AME}(4,3)\rangle$, nor any state in its local $\mathrm{GL}_3^{\otimes 4}$ orbit, over any integral domain of weights (in particular over $\mathbb{C}$). The proof contracts the state at the three edges of a triangle in $K_4$.
- Nonnegative weights also fail on $K_6$ (two heralds). Four heralded ancillas ($K_8$, $105$ perfect matchings) realize $|\mathrm{AME}(4,3)\rangle$ exactly with weights in $\mathbb{Q}(\zeta_8)$, and a $(3+1)$-photon hypergraph source realizes it with weights in $\{0,1\}$.
- Three Dicke-type states lie in the closure of the $K_4$ model but not in the model, and $|\mathrm{AME}(4,3)\rangle$ has fidelity at least $2/3$ with the closure.
- For three-photon sources, complex weights do not raise Li and Liu's nonnegative ceilings $g_3(3)=6$ and $f_3(9)=13$ for monochromatic hyperedges. For polychromatic tripartite sources $g_3^{\mathbb{C}}(m)\le m^2$, exact at $m=2$.
- A computer-assisted search shows $g_3(4)=6$, closing Li and Liu's range $6\le g_3(4)\le 8$.

Parts are checked in Lean 4 (no sorry, no native_decide, standard axioms only), the rest by two independently written exact verifiers (Python and C++) and a RUP certificate; the paper states which part is checked how. The Lean no-go assumes $2\ne 0$ (characteristic $2$ is covered by the written proof), and the bound $g_3(4)\le 6$ rests on two independent exhaustive searches, not on Lean.

What this does not show: exact production only (whether $|\mathrm{AME}(4,3)\rangle$ lies in the closure of the $K_4$ model is open; that $2/3$ is sharp is a conjecture); $K_6$ over $\mathbb{C}$ is open; for polychromatic sources only $6\le g_3^{\mathbb{C},\mathrm{M2}}(3)\le 9$.

How to verify: run `sh run_all.sh` in the zip (Python 3 standard library and a C++17 compiler; Lean optional). The four verifiers took 264 s on an Apple M5 Max.

Changes in v2 (paper only; certificates, verifiers, Lean project and logs unchanged): corrected the prior-work attribution of arXiv:2611.26300, which proves the GHZ no-go for even $N\ge 4$ and $D\ge N$ (v1 credited it with the general case); removed an unsupported claim that the PyTheus AME setups use ancillas; added the sections "How to verify" and "What this paper does not show"; shortened the abstract.

Files: the paper (PDF) and a zip with the LaTeX source, certificates, both verifiers for each part, the RUP proof, the Lean project, a script that re-runs everything, and logs.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [x46-photonic-ame43-hypergraph-ghz-v2.zip](x46-photonic-ame43-hypergraph-ghz-v2.zip) | 240,436 | `a70d2d666718afa13a368ee903996a47` |
| [x46-photonic-ame43-hypergraph-ghz.pdf](x46-photonic-ame43-hypergraph-ghz.pdf) | 132,772 | `d557b4f0f255820c317560c48b5a7a16` |

## How to cite

```bibtex
@misc{pullagurla_x46_photonic_ame43_hypergraph_ghz,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Ancilla-free photonic pair sources cannot produce |AME(4,3)⟩, and complex weights do not raise the three-photon GHZ ceilings},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24612507},
  url          = {https://doi.org/10.5281/zenodo.24612507}
}
```
