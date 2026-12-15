# Independent Referee Report (Round 2) — `alg4_class_group_rank`

**Date:** 2026-12-06  
**Verdict:** **PUBLISHABLE**

All five Round-1 blockers from `REFEREE.md` are resolved. Independent review of every revised proof, Lean statement, citation, and verifier check confirms no mathematical, formalization, or verification leaks remain.

## Verification of Round-1 Blockers

1. **Lean 4 (`lean/Alg4Lean.lean:154-175`):** Resolved. Added `ohAdd`, removed scratch comments, and proved the explicit Bézout inclusion `2(-1-i)+(1+\sqrt{-5})(i+\phi-i\phi)=1+i`, completing $\mathfrak{p}_2\mathcal{O}_H=(1+i)\mathcal{O}_H$. Mutating the Bézout witness (M7) fails Lean typechecking at line 175.
2. **Classical attribution (`PROOF.md:16,180-189`):** Resolved. Former Theorem 4A is reframed as cited classical **Lemma 5.1** (Alder–Strassen 1981; Bürgisser–Clausen–Shokrollahi 1997, Ch. 17.2; Bläser–Mayer–Shringi 2023, Lemma 5), with "unital" added and $1+I\subseteq 1+J\subseteq A^\times$ fixed.
3. **Self-containment & proof gaps (`PROOF.md:41-160`):** Resolved. Inlined **Lemma 2.1** (Amitsur–Levitzki + Shirshov + Cayley–Hamilton over any DVR) is self-contained and airtight. Theorem 1A separates $\mathcal{O}_{K,\mathfrak{p}}$/$\mathrm{GL}(K)$ and $\widehat{\mathcal{O}}_{K,\mathfrak{p}}$/$\mathrm{GL}(K_\mathfrak{p})$. General-$m$ ($m\ge 2$) proofs of Theorem 1B and Theorem 1C (Parts 1–2) are complete and valid. Theorem 2A states $\mathcal{H}[T^{-1}]$ and proves $\|b_1\|_2^2 \le \frac{1}{\sqrt{2}(\delta-1/4)^{3/2}}\operatorname{Nrd}(a) < 2\operatorname{Nrd}(a)$ for $\delta > 3/4$. Howell–Lafon's `(2i, 1+i, 1)` matches `certs/alg4_certificates.json`.
4. **Citations & format (`PROOF.md:28-33,208-259`, `SELF_CHECK.md`):** Resolved. Fixed de Groote (1978a Part I vs 1978b Part II), cited Lysikov (`arXiv:1206.5501v2`) and Makarov (1977), stripped internal paths, and added References + AI disclosure. All `10/10` DOIs verified live via `doi.org` (`2/2` arXiv IDs verified).
5. **Verifiers (`verifier_v1_py.py`, `verifier_v2_cpp.cpp`):** Resolved symmetrically across V1 and V2 (Thm 1B–1C ideal/order generation, raw `source` cross-checks, spurious- and null-transform prime checks, non-abelian $D_4$/$Q_8$ checks, direct $\mathbb{F}_2[G]/J^3$ reconstruction, and `12/12` tampers).

## Replays and Adversarial Mutations (`a scratch directory`)

- **Clean `bash run_all.sh` (deleted `.lake`):** `PASS` in `9.16 s` wall (`V1: 3.28 s`, `V2: 0.894 s`, `Lean 7/7` clean, standard axioms only, `12/12` tampers rejected in both).
- **`claim_check.py`:** `0 BANNED, 5 REVIEW` (all 5 justified in `SELF_CHECK.md`). **`cite_check.py --offline`:** `2` arXiv IDs, `10` DOIs parsed cleanly.
- **Independent mutations (all rejected):** **M1** (zero `B_D["T"]` & witness) → `V1=1, V2=1`; **M2** (trivialize Thm 1B) → `V1=1, V2=1`; **M3** (prime `101` in `seed_4`) → `V1=1, V2=1`; **M5** (uncertified prime `13` on null-transform `seed_2`) → `V1=1, V2=1` (and rejected with `check_source=False`); **M6** (break Thm 1C generation of $\mathcal{A}$) → `V1=1, V2=1`; **M7** (corrupt Lean Bézout witness) → `lake build rc=1`.

## Non-Blocking Packaging Notes (for Zenodo zip)

- Remove the stray `(§7.3)` self-reference in `PROOF.md:213`, strip the internal project label from the header comment of `lean/Alg4Lean.lean`, and bundle `source_schemes.json` inside the standalone release archive so `run_all.sh` runs self-contained.
