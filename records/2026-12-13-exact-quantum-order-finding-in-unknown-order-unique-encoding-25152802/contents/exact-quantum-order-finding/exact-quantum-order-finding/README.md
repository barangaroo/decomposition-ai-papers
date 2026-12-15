# Exact Quantum Order Finding in Unknown-Order Unique-Encoding Finite Black-Box Groups over a Fixed Finite Gate Set with $O(n^2)$ Queries

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-13. doi:10.5281/zenodo.25152802. Preprint, not peer reviewed.

## What this archive contains

The paper proves that for every integer $n \ge 1$ ($n' = n + 1 \ge 2$), every finite group $G$ (abelian or non-abelian) with an injective $n$-bit encoding $\iota : G \hookrightarrow \{0, 1\}^n$ and a strictly uncontrolled reversible XOR multiplication oracle $O_{\mathrm{mul}}$, and every element $a \in G$ of unknown order $r = \operatorname{ord}_G(a) \le 2^n$, there exists a polynomial-time uniform family of pure unitary quantum circuits over the fixed 20-gate finite alphabet $\mathcal{G} = \{\mathrm{NOT}, \mathrm{CNOT}, \mathrm{Toffoli}, H, S\}$ (plus inverses and singly controlled versions) augmented with $O_{\mathrm{mul}}$ that, on classical read-only inputs $(e, \tilde{a}) = (\iota(1_G), \iota(a))$, outputs $r$ with probability identically $1$ in $O(n^2)$ uncontrolled queries to $O_{\mathrm{mul}}$ (all strictly inside $\iota(\langle a \rangle)^2$, including readout) and $\operatorname{poly}(n)$ gates and qubits, without an inversion oracle $O_{\mathrm{inv}}$ or any supplied multiple of $r$ (Theorem 1). As immediate consequences, Bennett uncomputation produces a zero-garbage, phase-$(+1)$ order unitary $V_{\mathrm{ord}}$, and for any finite abelian black-box group $G = \langle g_1, \dots, g_k \rangle$ with unique $n$-bit encodings, a uniform circuit family over $\mathcal{G} \cup \{O_{\mathrm{mul}}\}$ outputs with probability identically $1$, in $O(k n^2)$ queries and $\operatorname{poly}(n, k)$ gates and qubits, the exact group exponent $\exp(G)$, the prime divisor set $\mathcal{P}$ of $\exp(G)$, and a generating set for every Sylow $p$-subgroup $G_p$ ($p \in \mathcal{P}$) (Corollary 2; outputs generating sets, not $|G_p|$ or cyclic invariant factors).

Theorem 1, Corollary 2, Lemmas 3--4, and Propositions 5--6 are proved analytically on paper on top of OpenAI's exact quantum integer factoring primitives (manuscript dated September 25, 2026; Valency registration doi:10.83295/w2wa-tavg at commit `adc7f124`; audited in `openai/math` commit `0a7d702ba`, December 12, 2026, Lean `v4.34.1`, Apache-2.0). Two standalone Python 3 standard-library scripts provide auxiliary exact-arithmetic verification (zero floating-point operations anywhere in either script, refusing execution under `python3 -O`) across 1,946 core assertions, 3,407 recomputation assertions, 100 boundary/excluded checks, and 14/14 rejected adversarial mutations (Computational result 7).

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and compiled PDF. |
| `verify/verify.py` | Main auxiliary exact-arithmetic verifier (1,946 assertions across `T1`--`T6`: exact 3-mode interference on non-cyclic $E(\mathbb{F}_{17})$, $S_5$, $\mathbb{Z}_{16}$, $\mathbb{Z}_{31}$; non-tautological coin-threshold equalization across all 63 nonzero orders $r = 1..63$ at $n' = 6$, $r = 2^n$ boundaries, primorials $210, 2310$, and exact rational lower bounds for $510510$; toy 3-qubit $\mathbb{Q}(\sqrt{2})$ Bennett guard and `totientFoldNat` scan; polygonal non-isometry at $Q = 256$; trapped uncontrolled Bennett powering on non-abelian $S_4$ across 1,280 runs; Corollary 2 on $\mathbb{Z}_{12} \times \mathbb{Z}_{18} \times \mathbb{Z}_5$). |
| `verify/stress.py` | Self-contained recomputation, boundary/excluded-case, and mutation stress suite (compatible with `python3 -I`, zero floats): 3,407 recomputation assertions (literal vs $O(1)$-piece progression sums, `totientFoldNat` vs coprime counting for $d = 1..200$, exact rational 3-mode parameter bounds on $S$, $c$, $\rho$, and $U - P \in [32/Q, 97/Q]$, retentions, and algebraic identity $m_1 + m_2 + m_3 = \lambda(r)$ across all 94 reduced $(n', r, j)$ triples at $n' \in \{2, 3, 4\}$, `Fraction` inclusion-exclusion doubling cross-checked against direct $1 - (1 - s_1)^K$ and rational Lemma 5.1 equalization across all 56 orders for $n' \in \{2, 3, 4, 5\}$, exact `IsOrder` on $S_4$, closed-form polygonal norms, fixed-schedule Corollary 2 on $\{1\}$ and $\mathbb{Z}_8 \times \mathbb{Z}_4 \times \mathbb{Z}_9 \times \mathbb{Z}_7$), 100 boundary/excluded assertions (primorials $p_1\#..p_9\# = 223{,}092{,}870$, $n = 1$ vs $n = 0$, $r = 2^n$ overflow, unguarded $d = 0, 1$ leakage, 3-pass $S_4$ domain invariance at $b \in \{1, 2, 3, 6\}$), and 14/14 rejected adversarial mutations. |
| `lean_audit/` | Standalone Lean 4 audit driver (`check_quantum_factoring.lean`), verbatim `#print`/`#check`/`#print axioms` log (`axioms.log`), `leanchecker` replay log (`leanchecker_qfact.log`), and scope summary (`README.md`) for the external upstream `OAI.ExactQuantumFactoring` declarations (`openai/math` commit `0a7d702ba`, December 12, 2026). |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `optimized_refused.log`, `checksums.log`) with local machine paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-13.md` | Dated prior-work search log (arXiv API, Zenodo REST API, DataCite API, GitHub Search API, Aqora, Hexagon, Palomar, web search, and direct inspection of OpenAI [OAI26] and Kang [Kan26] on 2026-12-13). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT License (original code) and CC BY 4.0 (original text and logs). |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -I verify.py
python3 -I stress.py
python3 -O verify.py   # must exit nonzero with RuntimeError
python3 -O stress.py   # must exit nonzero with RuntimeError
```

Expected key output lines:

```text
all core verification checks completed with 0 failures (total=1946: T1=477, T2=70, T3=95, T4=4, T5=1280, T6=20)
all stress checks completed with 0 failures (recomputation=3407, boundaries=100, mutations_rejected=14/14)
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`): `verify.py` under 2 s, `stress.py` under 25 s.

## What the programs do and do not check

All mathematical computations and decimal bounds in `verify/verify.py` and `verify/stress.py` use exclusively arbitrary-precision Python `int`, `fractions.Fraction`, and exact $\mathbb{Q}(\sqrt{2})$ arithmetic (zero floating-point operations). Every verification summary line is printed only after assertions pass, both scripts run cleanly under `python3 -I` and refuse execution under `python3 -O`, and 14 adversarial mutations are asserted to fail with `AssertionError`. The programs provide auxiliary verification of the algebraic laws, coin-threshold equalizations, trapped powering circuit, and finite instances; they do not simulate the full width-$\ge 128$ factoring circuit `finalCircuit` and do not replace a formal Lean 4 proof of Theorem 1 or Corollary 2. No Lean 4 formalization of our new black-box/unknown-$r$ bridge is included.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
