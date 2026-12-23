# Eight stabilizer states are necessary and sufficient to match the remaining flattening ranks of Diao's sixteen-party tensor after every merger

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25566280.svg)](https://doi.org/10.5281/zenodo.25566280)

- **Read:** [stabilizer-states-after-mergers.pdf](stabilizer-states-after-mergers.pdf) · [web page](https://decomposition.ai/papers/stabilizer-states-after-mergers/) · [Zenodo record](https://zenodo.org/records/25566280)
- **Cite:** [doi:10.5281/zenodo.25566280](https://doi.org/10.5281/zenodo.25566280) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** stabilizer states, flattening rank, tensor cut rank, Pauli stabilizer, entropy inequalities, subgroup codes, separating systems, multipartite entanglement

## Abstract

We prove that exactly eight pure complex Pauli stabilizer states, chosen in advance, are needed so that for every strict coarsening of Zibo Diao's sixteen-party tensor $C_*$ one of them matches every flattening rank $\log_2\operatorname{rank} M_{S\mid S^c}$ across the cuts $S$ that are unions of blocks. Seven never suffice, for arbitrary finite abelian local alphabets, even if every such log rank may be off by less than $\log_2(33/32)$ bits. The member used may depend on the partition. A corollary about Euclidean spectral prices is conditional on Theorem A and Lemma 4.1 of Diao's unrefereed preprint; the main theorem does not use them. Preprint, not peer reviewed.

**Background.** Diao (Hexagon 2612.01834v1, 14 December 2026, unrefereed) constructed $C_*$, showed that no stabilizer state matches all of its cuts (Lemma 4.3 and the proof of Theorem B), and gave eight binary codes that cover every strict coarsening (Theorem C and §6). He proved that eight is the minimum among his eighteen candidate codes and stated that the optimal number among arbitrary stabilizer realizations remains open. We found no earlier lower bound over arbitrary stabilizer states for this question (arXiv, OpenAlex including works citing Khazaei arXiv:2608.09543 and Song–Cao arXiv:2610.18905, Zenodo, GitHub including Diao's repository, Hexagon, zbMATH Open and TheoremSearch; searched 2026-12-23). This is not a claim of priority.

**Method.** For each competing state, one set of at most three labels separates every pair whose merger the state covers. This follows from submodularity, Diao's balanced inequality $\Lambda(s)\ge0$ for stabilizer cut profiles, $\Lambda(h)=-1$ for the target, and 476 indexed rank identities of the target (469 distinct equations) on the 13 large terms of $\Lambda$. A count of membership words then forces eight sets. We reprove Diao's inequality with sums of subgroups and the Pálfy–Szabó six-cross containment; the larger tolerance $\log_2(33/32)$ comes from integrality of stabilizer log ranks on the side of each cut avoiding the merged pair. For a wider class of subgroup-sum profiles the bound holds below $1/70$ bit. The upper bound is Diao's construction, given explicitly.

**Verification.** Four Python programs in exact integer arithmetic (standard library, under 10 s in total on an Apple M5 Max): `check.py` counts kernel intersections in the group of order 2,048 and checks the target values, the identities and coverage of all 120 pair mergers; `stress.py`, an independent transcription using binary row reduction, regenerates the codes and checks 26,236 ordered merger cases and rejects 17 corruptions; `rows.py` builds the coset matrices and checks all 589,824 log ranks directly; `paper_data.py` checks the paper's tables and figure against the program inputs. All refuse `python3 -O`. Lean 4.34.1 with mathlib proves the subgroup inequality, the counting lemma and their combination for the concrete signed terms from explicit hypotheses on the target; `#print axioms` lists only propext, Classical.choice and Quot.sound.

**Scope and limits.** The result concerns this one tensor and pure stabilizer states; we make no claim about the largest tolerance, local-unitary equivalence, mixed states or postselection. The stabilizer reduction, the integrality step and the construction are proved on paper and not formalised; the proofs were read by AI reviewers, not by a human referee. The kernel data are transcribed from Diao's paper (CC BY 4.0) and his supplementary proofs (revision d6b81c6) with attribution.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [stabilizer-states-after-mergers.pdf](stabilizer-states-after-mergers.pdf) | 110,421 | `f30740dcefa7798f7c7162a9589cd89b` |
| [stabilizer-states-after-mergers.zip](stabilizer-states-after-mergers.zip) | 159,277 | `b70fb5191e57c931fe7cefac586d7ab3` |

## How to cite

```bibtex
@misc{pullagurla_stabilizer_states_after_mergers,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Eight stabilizer states are necessary and sufficient to match the remaining flattening ranks of Diao's sixteen-party tensor after every merger},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25566280},
  url          = {https://doi.org/10.5281/zenodo.25566280}
}
```
