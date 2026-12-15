# Independent Adversarial Referee Report (`toric-delsarte-hodge-tate-dec06`, 6 December 2026)

**Verdict (Round 1):** `PUBLISHABLE WITH CHANGES` (all 6 required fixes applied in revision below).

The core geometric engine—Theorems 1–3 (characteristic-free Toric–Fermat Transversality via $\widetilde{C}^T$ injectivity + R. A. Goward Jr.'s codimension-2 smooth toric principalization + Manin's blow-up formula + strong induction on ambient toric dimension)—was audited as mathematically sound, with no prior literature found establishing Chow-motivic closure into $\langle h(J(C_m)), \mathbb{Q}(-1)\rangle^{\otimes,\oplus,\mathrm{summ}}$ for arbitrary smooth $(n+2)$-monomial toric hypersurfaces in all characteristics $p \nmid m$.

### Required fixes from Round 1 (all addressed in revised `PROOF.md`, `ToricFermatBridge.lean`, and `verify_toric_delsarte.py`)

1. **Theorem 4(3) Conjecture $B$:** Rewritten for all $0 \le i \le d_Y = \sum_\alpha n_\alpha$ (both even and odd degrees) using $(L^{d_Y - i})^{-1} \in H^{2i}_{\text{ét}}(\bar{Y}_0 \times \bar{Y}_0, \mathbb{Q}_\ell(i))^{G_q}$, explicitly citing Deligne (Weil II, 1980), justifying descent of $L$ via $\mathrm{NS}(Y_{0,\overline{\mathbb{F}}_p}) \xrightarrow{\sim} \mathrm{NS}(Y_K)$ (finite generation & invariance under extensions of algebraically closed fields for smooth projective varieties), enlarging $\mathbb{F}_q$ so $\pi_i, p_j, q_j$ are defined over $\mathbb{F}_q$, and projecting $\Lambda \mapsto \pi_i \circ \Lambda \circ \pi_{2d_Y - i}$.
2. **Proposition 4.1(1) vs Lean:** Proved $d \mid m$ and $B^\circ \mathbf{1} = (m/d)\mathbf{1}$ directly in both prose and `ToricFermatBridge.lean` (`delsarte_d_dvd_m_and_rowSum`, `delsarte_shift_homogeneous`).
3. **Theorem 3(2):** Fixed via Poincaré reducibility ($J(C_M) \sim J(C_{m_\alpha}) \times B$ for $m_\alpha \mid M$, handling $M \le 2$ explicitly where $C_M \cong \mathbb{P}^1$ and $\mathcal{M}_M(k) = \langle \mathbb{Q}(-1) \rangle$).
4. **Minor proof slips:** Patched Theorem 1(2) ($V(\tau) \subseteq V(\tau')$ for all $\tau' \preceq \tau$ including $\{0\}$), Theorem 2 ($W_{t-1} \cap C_t \ne \emptyset \implies 1 \le d' \le a - 2$, automatically vacuous for $a = 2$), Theorem 3 (explicit lift of torus automorphism $\tau_\alpha$ to $Y_s$), and Theorem 4(1b) (self-contained GHC transfer using Hironaka resolution and Deligne mixed Hodge strictness).
5. **Exponent table & docstring:** Reported both $m_A = \exp(\mathbb{Z}^{n+2}/A^T\mathbb{Z}^{n+2})$ and the sharp toric exponent $m(X) = \exp(M/M')$ in `verify_toric_delsarte.py` and `PROOF.md` §6.2; fixed docstring count (`6` $\to$ `8`).
6. **Citations, title, and hygiene:** Corrected `R. A. Goward, Jr.`, `Manin 1968, §9`, added `Scholl 1994`, `Koblitz–Rohrlich 1978`, `Deligne 1980` (Weil II), cited `Kleiman 1968`, added "Conditional" qualification in the title, stripped internal paths/IDs from the paper body, and replaced banned verbs (`resolves`/`resolving`) so `claim_check.py` passes with 0 BANNED.

### Independent replay & mutation results (Round 1)
- Lean 4.36.0 (`ToricFermatBridge.lean`): exit 0, standard axioms only, 0 `sorryAx` / `native_decide`.
- Python verifier (`verify_toric_delsarte.py`): exit 0 in `1.68s`, 8/8 cases passed, 0 floats.
- Mutation tests (scratch copies): (a) singular Klein cubic matrix $\to$ exit 1 (`AssertionError: singular on chart z_0=1`); (b) non-unimodular blow-up $2 v_1 + v_2$ $\to$ exit 1 (`AssertionError: Cone 0 not unimodular: det=2`).
