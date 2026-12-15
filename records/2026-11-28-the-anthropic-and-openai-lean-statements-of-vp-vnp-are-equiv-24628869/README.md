# The Anthropic and OpenAI Lean statements of VP ≠ VNP are equivalent: a kernel-checked bridge

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24628869.svg)](https://doi.org/10.5281/zenodo.24628869)

- **Read:** [vp-vnp-statement-bridge.pdf](vp-vnp-statement-bridge.pdf) · [web page](https://decomposition.ai/papers/vp-vnp-statement-bridge/) · [Zenodo record](https://zenodo.org/records/24628869)
- **Cite:** [doi:10.5281/zenodo.24628869](https://doi.org/10.5281/zenodo.24628869) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Formal Verification · Formal Audits & Bridges
- **Keywords:** VP vs VNP, algebraic complexity, Valiant's classes, Lean 4, formal verification, independent verification, Mathlib

## Abstract

On 23–24 November 2026 Anthropic (`anthropics/formal-math`, folder `vp-vnp`) and OpenAI (`openai/math`) each published a Lean 4 proof that $\mathsf{VP} \neq \mathsf{VNP}$. The two use different definitions of arithmetic circuits, $\mathsf{VP}$ and $\mathsf{VNP}$, and differently worded headline statements. Against byte-identical copies of both statement files (Lean v4.33.1, Mathlib `0df444a`, Anthropic's pin) this record proves in Lean:

- **Same classes.** For every field $F$ and every family with finite variable sets, OpenAI's `IsVP` and `IsVNP` agree with Anthropic's `VP F` and `VNP F`. Gate counts: $s$ Anthropic gates give $s$ OpenAI gates, and $s$ OpenAI gates give at most $5s+1$ Anthropic gates.
- **Same headline.** Anthropic's `Statement.Separation` ($\mathsf{VP}\,F \subsetneq \mathsf{VNP}\,F$ for every field) holds iff OpenAI's `vp_ne_vnp` statement holds ($\mathrm{IsVP} \neq \mathrm{IsVNP}$ for every field, on families whose $n$-th variable set is $\mathrm{Fin}\,n \times \mathrm{Bool}$). The direction to OpenAI's statement uses a standard padding argument.
- **Composed with Anthropic's proof.** With Anthropic's development built unmodified (324 files), OpenAI's statement, exactly as OpenAI states it, is proved from Anthropic's `Solution.separation`.

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. On a port to Lean v4.35.0-rc2, con-ron accepted $20{,}364$ declarations and NanoDa checked $21{,}619$ with no errors.

Prior work: the class equivalences were proved earlier in MoralityLabAI/EvalMath (CPF-02, 24–25 November 2026, gate bound $4s+2$). A search on 28 November 2026 (GitHub, cslib-frontier, the Palomar registry, arXiv, three blogs; Lean Zulip and X not reached) found no earlier Lean proof relating the two headline statements.

How to verify: `package/reproduce.sh` (about 4.5 min with Mathlib built), and `lake build` in `compose/` (about 6 min).

What this does not show: it does not prove $\mathsf{VP} \neq \mathsf{VNP}$; it relates the two statements, and the composed result inherits anything wrong with Anthropic's proof. OpenAI's proof was not rebuilt, and OpenAI's statement was elaborated on Anthropic's pin, not on OpenAI's. The composed result was checked by the Lean kernel only. The quantitative lower bounds and the approximate classes are not compared.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [vp-vnp-statement-bridge.pdf](vp-vnp-statement-bridge.pdf) | 74,793 | `e0e71ece9c8a089fb54e6a94837e8941` |
| [vp-vnp-statement-bridge-v1.zip](vp-vnp-statement-bridge-v1.zip) | 1,233,214 | `2665819cebb7bd42920cd5c0d702a617` |

## How to cite

```bibtex
@misc{pullagurla_vp_vnp_statement_bridge,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The Anthropic and OpenAI Lean statements of VP ≠ VNP are equivalent: a kernel-checked bridge},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24628869},
  url          = {https://doi.org/10.5281/zenodo.24628869}
}
```
