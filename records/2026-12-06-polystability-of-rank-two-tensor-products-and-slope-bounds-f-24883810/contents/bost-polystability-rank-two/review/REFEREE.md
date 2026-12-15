# Independent Referee Reports

Two independent adversarial referee passes were executed by fresh subagents with no shared context (using `06_LAB/templates/release/REFEREE_BRIEF.md`).

---

## Pass 1 — Independent Mathematical Referee (`82947d21-48c3-47ef-afaf-e16447747310`, 2026-12-06)

**Verdict: PUBLISHABLE WITH CHANGES**

Theorems 1, 2, 4, 5, and Proposition 3.1 are mathematically sound, and no prior work matches or beats Theorems 1–5. However, **Theorem 3's proof had a fatal logical fallacy in Step 2** (`notes/paper.md:269`): from $\mu_{\max}(\overline{L}_\xi \otimes \overline{F}) < \mu(\overline{W})$ and semistability of $\overline{W}$, the draft deduced $W_K \cap (L_{\xi,K} \otimes F_K) = \{0\}$, which is invalid because proper subbundles of a semistable bundle always have slope $\le \mu(\overline{W})$.

**Required changes (all applied before Pass 2):**
1. Replaced Theorem 3 Steps 2–3 with the unified $d_r \ge 1$ weighted-discriminant proof eliminating linear factors ($p \ge 1$) directly via $\widehat{\deg}(\overline{\mathcal{L}}) = 2 N L \sum_{r=1}^p m_r^2 (\mu(\overline{L}_r) - \mu(\overline{E})) < 0$, and extended Check D in both verifiers to $d_r \ge 1$.
2. Fixed mathematical/expositional precision at Theorem 1(1) ("nonzero" $\overline{U}$), Theorem 1(3) (semilinear Galois action), Theorem 2(2) ($n = 1$ convention $\mu_{\max}^{\mathrm{prop}} = -\infty$), Proposition 3.1(2) (explicit definition of $\overline{L}(u_0)$ and $\sigma^*(\overline{L}(u_0))$), Theorem 3 Step 3 (local $\mathcal{O}'$-generators $u_{i,\mathfrak{p}}$ vs global $K'$-lines $L_{i,K'}$), Theorem 3(3) ("unramified at all finite primes"), Lemma 4.1(2) ($e'_6 = e_6 + v$ and $e''_6 = e'_6 + c e_5$), Theorem 4 $r=6, J_4=0$ (exterior-power filtration quotient $\overline{F}_2/\overline{F}_3 \cong (\bigwedge^2 \overline{V}) \otimes \overline{Q}$), and Theorem 5(3) (explicitly noting Pei Proposition 4 Case 2 uses only $(H_{<5})$).
3. Corrected Bost–Chen (`arXiv:1203.0216v1`) citations to §1.2–1.3 and Proposition 1.2, credited Coulangeon (`arXiv:2206.00331v1`, Corollary 4.3), added Pei Lemma 14 and Proposition 17, and removed the lab-internal venv path from Section 4.
4. Computed `M_iso` directly from `c4` in both verifiers (removing hardcoded matrix) and corrected `verify_sympy.py` docstrings.

---

## Pass 2 — Second-Pass Independent Referee (`6ae02137-2bcf-4a21-b214-4d94ab5285fe`, 2026-12-06)

### Pass 2 Initial Review: **PUBLISHABLE WITH CHANGES**
Verified the unified $d_r \ge 1$ proof of Theorem 3 across all corner cases ($t = p = 1$, mixed linear/nonlinear, $p = 0, d \ge 3$, $p = 0, d = 2$, non-principal $L_r$, $\mathfrak{p} \mid 2$), all revised proofs and citations against source PDFs, and both verifiers. Flagged 3 remaining micro-issues:
1. `notes/paper.md:336`: $\mathcal{O}' := \mathcal{O}_{K'} \otimes_{\mathcal{O}_K} \mathcal{O}_{\mathfrak{p}}$ (localization) is a semilocal Dedekind domain (hence a semilocal PID), not a finite product of DVRs.
2. `notes/paper.md:388`: sign typo in Lemma 4.1(2) ($-2(e_0+v)\wedge u_2 \wedge \xi_1 = 0$, not $+2$).
3. `verify_sympy.py`, `verify_pure.py`, `notes/paper.md:524`: stale `n <= 12` comments and deduplication of `gen_profiles` from 1,966 degree-ordered tuples to 606 distinct unordered multisets for $1 \le n \le 10$.

### Pass 2 Final Verification (after applying all 3 micro-fixes): **FINAL VERDICT: PUBLISHABLE**
All three fixes verified directly in the files and replayed cleanly:
- `verify/verify_sympy.py`: all 4 checks verified (`606 distinct profiles`) in `2.71s`; `--mutate`: 4/4 caught in `0.18s`.
- `verify/verify_pure.py`: all 4 checks verified (`606 distinct profiles`) in `0.07s`; `--mutate`: 4/4 caught in `0.01s`.
- `claim_check.py`: `0 BANNED, 12 REVIEW` (all benign).
- `cite_check.py`: `0 NOT FOUND, 0 UNCHECKED` (7 arXiv IDs and 4 DOIs all `OK`).
- No remaining issues found. Ready for release.
