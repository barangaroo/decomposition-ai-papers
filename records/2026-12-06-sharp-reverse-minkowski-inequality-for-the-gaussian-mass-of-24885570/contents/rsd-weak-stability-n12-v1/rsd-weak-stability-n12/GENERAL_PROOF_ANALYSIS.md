# Target 2(a) Technical Assessment: General-Rank Proof Routes for the Regev–Stephens-Davidowitz Gaussian Mass Conjecture

**Date:** 2026-12-06  
**Scope:** Internal technical dossier for Target 2(a) (all-dimension proof strategies for $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ on general stable lattices $L \in \mathcal{S}_n$, all $t > 0$).  
**Main positive theorem proved in this campaign:** `PROOF_N5_N12.md` — unconditional exact proof of $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ (equality iff $L \cong \mathbb{Z}^n$) for all general (non-integral) weakly stable lattices through dimension $n \le 12$ (`406` exact rational linear-SOS leaves, independently dual-verified in `4.21s` and `3.26s`), plus three all-$n$ analytic theorems (Theorems 2–3 and Proposition 4). *(Note: the parallel `proof-n3` track proved $5 \le n \le 8$ via 1D radial Laguerre + rank-1 Hessian; our 2D axisymmetric rank-2-stability + dual-layer method proves $1 \le n \le 12$ self-contained with exact rational certificates for $5 \le n \le 12$.)*

---

## 1. Line-by-Line Dissection of Letwin–Reis–Rothvoss (`arXiv:2610.29238v2`)

Letwin, Reis, and Rothvoss (`2610.29238v2`) prove the existence of an $\alpha$-strongly log-concave probability density $f : \mathbb{R}^n \to (0, \infty)$ whose projection modulo $\Lambda$ is uniform on $\mathbb{R}^n / \Lambda$ whenever $\Lambda^*$ is weakly stable, with $\alpha = 2\pi / e \approx 2.31145$ (Theorem 1.1), and deduce the Reverse Minkowski theorem at the optimal asymptotic scale $s = \Theta(1/\sqrt{\log n})$ via Milman's spectral comparison theorem on $\mathbb{R}^n / \Lambda$ (Corollary 4.4, Theorem 1.7).

### Where the exact constant-$1$ slack enters (and why it cannot be tightened to $\Theta_{\mathbb{Z}^n}(t)$)

There are **four** distinct, quantitative losses in the LRR pipeline, the last two of which are **structural** (cannot be eliminated even with an optimal curvature $\alpha$):

1. **Curvature loss in the inductive Gaussian-lift construction ($\alpha = 2\pi/e = 2.31145$ vs. optimal Gaussian lift $\alpha_{\mathrm{opt}}(\mathbb{Z}) = 3.5503$ vs. theoretical converse ceiling $\alpha_{\max}(\mathbb{Z}) = 2\pi = 6.28319$):**
   - For the 1D lift $f_A(x) = \frac{e^{-\pi x^2 / a}}{\sum_{k \in \mathbb{Z}} e^{-\pi(x+k)^2/a}}$, Lemma 3.3 gives $\nabla^2(-\log f_A)(x) \ge \frac{4\pi^2}{a^2}\operatorname{Var}(D_{\mathbb{Z}, \sqrt{a}})$.
   - Maximizing $\frac{4\pi^2}{a^2}\operatorname{Var}(D_{\mathbb{Z}, \sqrt{a}})$ over $a > 0$ numerically yields $\max_a = 3.5503$ (at $a \approx 0.720$), compared to LRR's universal bound $2\pi/e \approx 2.3115$.
   - Even replacing the Gaussian kernel by an arbitrary $\alpha$-strongly log-concave periodic lift $f$ is hard-capped by the converse of Theorem 1.1: $\sqrt{2\pi/\alpha}\,\mathbb{Z}$ must be weakly stable, forcing $\alpha \le 2\pi \approx 6.2832$.
2. **Sharp gap between $\alpha \le 2\pi$ and the actual torus spectral gap $\lambda_1(\mathbb{R}/\mathbb{Z}) = 4\pi^2 \approx 39.478$:**
   - The Laplacian on the flat torus $\mathbb{R}^n / \Lambda$ has eigenvalues $4\pi^2 \|y\|^2$ ($y \in \Lambda^*$). For $\Lambda = \mathbb{Z}$, the first nonzero eigenvalue is $4\pi^2 \approx 39.4784$.
   - By Bakry–Émery / Milman's theorem, an $\alpha$-strongly log-concave lift with $\alpha \le 2\pi$ can only certify $\lambda_1(\mathbb{R}^n / \Lambda) \ge \alpha \le 2\pi$, losing at least a factor of $2\pi \approx 6.283$ on the fundamental eigenvalue alone!
3. **Linear (Ornstein–Uhlenbeck) vs. quadratic (flat-torus) Weyl spectrum (Milman's theorem):**
   - Milman's spectral comparison compares the torus Laplacian $-\Delta_{\mathbb{R}^n / \Lambda}$ (whose eigenvalues grow **quadratically**, $4\pi^2 \|y\|^2$, $y \in \Lambda^*$) against the Ornstein–Uhlenbeck generator of the Gaussian $N(0, \alpha^{-1} I_n)$ (whose eigenvalues grow **linearly**, $\alpha (k_1 + \dots + k_n)$ for $k \in \mathbb{Z}_{\ge 0}^n$).
   - Summing $e^{-t \lambda_k}$ over the OU spectrum produces $(1 - e^{-\alpha t})^{-n}$ (diverging as $(\alpha t)^{-n}$ as $t \to 0$) instead of the quadratic theta series $\Theta_{\mathbb{Z}^n}(t) = \vartheta_3(e^{-\pi t})^n$ (which behaves as $t^{-n/2}$ as $t \to 0$). No sharpening of $\alpha$ can close a power-law exponent gap ($t^{-n}$ vs. $t^{-n/2}$).
4. **What LRR *does* yield cleanly at criticality (Theorem 3 of `PROOF_N5_N12.md`):**
   - Applying LRR Lemmas 3.1–3.3 directly to the canonical Gaussian lift $f_L$ at any unit-covolume critical point $L \in \mathrm{SL}_n(\mathbb{R})$ of $\Theta_{\cdot}(t)$ avoids Milman completely and yields the exact CGF identity $\Theta_L(t) = \int_{\mathbb{R}^n} (\mathbb{E}[\cosh(2\pi t \langle X, x\rangle)])^{-1}\,dx$, the universal bound $\Theta_L(t) \le \min((t\beta)^{-n/2}, (1-\beta)^{-n/2}) \le (1 + 1/t)^{n/2}$, and automatic sublattice-determinant bounds $\det(M) \ge ((1-\beta)/t)^{\operatorname{rk}(M)/2}$ without assuming stability. However, at $t = 1$ this gives $2^{n/2} = (1.4142)^n$ versus $\Theta_{\mathbb{Z}^n}(1) = (1.0864)^n$ because the quadratic lower bound $-\log f_L(x) \ge -\log f_L(0) + \pi t\beta \|x\|^2$ ignores the quartic and higher cumulants of $\log \mathbb{E}[\cosh(2\pi t \langle X, x\rangle)]$ (and in fact at $L = \mathbb{Z}^n, t=1$, $\beta = 1/2$, so the bound $(1/2)^{-n/2} = 2^{n/2}$ is not sharp even at $\mathbb{Z}^n$ itself).

---

## 2. Falsified All-$n$ Candidate Mechanisms (with Explicit Witnesses)

Every global all-$n$ mechanism proposed in the campaign brief and during exploration was tested computationally before investing proof effort. All eight candidate all-$n$ intermediate lemmas were **explicitly falsified**:

| # | Candidate All-$n$ Intermediate Lemma / Mechanism | Status | Concrete Counterexample / Obstruction Witness |
|---|---|---|---|
| 1 | **No strict interior local maxima in $\operatorname{int}(\mathcal{S}_n)$** (naive maximum principle on $\mathcal{S}_n$) | **Falsified** | Heimendahl et al. (`2105.07868v2`, §5.4): all $> 10^7$ rootless even unimodular lattices $L_{32}$ in $n = 32$ are strict interior local maxima of $\Theta_{\cdot}(1)$ (and $E_8, \Lambda_{24}$ are strict local maxima for $t$ near $1$ or large $t$). |
| 2 | **Scalar/radial $\mathrm{SL}_n$ Laplacian positivity ($\Delta \Theta_L(t) > 0$)** on $\operatorname{int}(\mathcal{S}_n)$ | **Falsified for $n \ge 5$** | At $L = E_8, t = 1$: $\sum_{v \ne 0} (u^2 - 5u) e^{-u} < 0$; more generally $\pi t \lambda_1^2 < (n+2)/2$ fails whenever $t < (n+2)/(2\pi)$. |
| 3 | **Pure 1D radial Poisson summation** (without isotropy or higher-rank stability) | **Falsified for $n \ge 8$** | Kominers (`2605.26803v1`, Cor. 1.3): $E_8 \oplus \mathbb{Z}^{n-8}$ saturates all integral-shell constraints; plus Proposition 4 ($a\Lambda_{n/2} \oplus a^{-1}\Lambda_{n/2}$ violates $\Theta_L(1) \le \Theta_{\mathbb{Z}^n}(1)$ at $\lambda_1^2 = \lambda_1^{*2} = \Omega(n)$). |
| 4 | **1D radial Laguerre + rank-1 shortest-vector Hessian** (`proof-n3` method) | **Breaks at $n = 9$** | Cannot exclude boxes around $t \approx 1.0$, $a^2 \approx b^2 \approx 2.0$ in $n = 9$ because 1D radial test functions cannot separate the off-axis rank-2 stability strip $u_2 \ge \pi t / a^2$ or the $m = 0$ dual layer $K = L^* \cap v^\perp$. |
| 5 | **Eigenvalue majorization / 1-Lipschitz torus maps** ($\sum_{j=1}^k \lambda_j(\mathbb{R}^n/L) \ge \sum_{j=1}^k \lambda_j(\mathbb{R}^n/\mathbb{Z}^n)$ for all $k$) | **Falsified** | In $n = 2$ on the hexagonal lattice $A_2$ (scaled to $\det = 1$), $\lambda_1(A_2) = 4\pi^2 \cdot \frac{2}{\sqrt{3}} > 4\pi^2$, yet the cumulative eigenvalue sum drops below $\mathbb{Z}^2$ at larger $k$; and even stronger, $A_2$ has $\Theta_{A_2}(t) < \Theta_{\mathbb{Z}^2}(t)$ for all $t$, whereas its sorted squared lengths do NOT majorize $\mathbb{Z}^2$ uniformly across shells. |
| 6 | **Monotone continuous heat / gradient / canonical flow** from any $L \in \mathcal{S}_n$ to $\mathbb{Z}^n$ keeping $\Theta_L(t)$ non-decreasing and preserving stability | **Falsified** | Blocked directly by Heimendahl's strict interior local maxima $L_{32}$ in $\operatorname{int}(\mathcal{S}_{32})$ at $t = 1$: no smooth flow on $\mathcal{S}_{32}$ increasing $\Theta_{\cdot}(1)$ can escape a strict interior local maximum. |
| 7 | **Nash / heat-kernel entropy ODE** comparing $\frac{d}{dt}\log\Theta_L(t)$ pointwise to $\frac{d}{dt}\log\Theta_{\mathbb{Z}^n}(t)$ via log-Sobolev / Talagrand | **Falsified** | At $t = 1$, $\frac{d}{dt}\log\Theta_L(t) = -\frac{n}{2}\beta(L, t)$. For self-dual lattices ($E_8, \Lambda_{24}, \mathbb{Z}^n$), $\beta(L, 1) \equiv 1/2$ identically regardless of $\Theta_L(1)$, so first-order $t$-derivatives cannot distinguish $\mathbb{Z}^n$ from $E_8$ or $\Lambda_{24}$ at $t = 1$. |
| 8 | **Voronoi / Gaussian correlation (Royen GCI) / CDLP proxies** ($\Theta_L(t) \le \int_{\mathrm{Vor}(L)} \dots$ or convex-body symmetrization) | **Falsified / insufficient** | For $L = E_8$ vs. $\mathbb{Z}^8$, the Voronoi cell of $E_8$ is *more* spherical than $[-1/2, 1/2]^8$, which *increases* Gaussian measure of the Voronoi cell (opposite direction to $\Theta_{E_8} < \Theta_{\mathbb{Z}^8}$), and Steiner symmetrization of lattices destroys the group structure. |

---

## 3. Why 2D Axisymmetric Linear-SOS Breaks Through $n = 8 \to 12$ (and Its Asymptotic Limit at $n_* \approx 28$)

Moving from 1D radial functions ($O(n)$-invariant) to 2D axisymmetric functions ($O(1) \times O(n-1)$-invariant around a shortest vector $v \in L$) adds four geometric constraints invisible in 1D:
1. Full 2D Laguerre basis $\widetilde{L}_j^{(-1/2)}(2u_1)\widetilde{L}_k^{((n-3)/2)}(2u_2)$ (exact Fourier eigenfunctions with eigenvalues $(-1)^{j+k} t^{-n/2}$);
2. Exact rank-1 first variation $T_I$ and second variation $T_H$ along $\hat{v}$;
3. Exact rank-2 stability forbidden strip $u_2 \ge \pi t / a^2$ for all $x \in L \setminus \mathbb{R}v$, plus separation of higher axis multiples $u_1 \ge 4 \pi t a^2$;
4. Exact discrete dual-layer separation $\langle y, v \rangle = m \in \mathbb{Z}$, yielding $v_1 \ge \pi/(t a^2)$ for $m \ne 0$ and the inductive bound $\Theta_K(1/t) \le \Theta_{\mathbb{Z}^{n-1}}(1/t)$ on the weakly stable $m = 0$ layer $K = L^* \cap v^\perp$.

### Exact Asymptotic Double-Pinch Obstruction (Crossover $n_* \approx 28$)

Why does even the 2D axisymmetric method hit a finite-dimension ceiling around $n = 28$ (in exploratory floating-point degree-5 pointwise cutting-plane LP sweeps on $t$-clipped grids across tested dimensions $n \in \{9, 10, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32\}$ in `sweep_clean_cube.py`, `test_deg3_deg5_frontier.py`, and `test_deg3_deg5_ceiling.py`, all tested dimensions $\le 28$ cleared 100% of grid points and $n = 29$ first failed at $1/125$ points near $t \approx 1, a^2 \approx b^2 \approx 2.25$)?

- **Region II (small $\lambda_1^2, \lambda_1^{*2}$):** Single-axis local criticality ($T_I, T_H, T_D$) + rank-2 stability excludes candidate interior maximizers only up to a bounded radius $r_{\mathrm{II}}^2 \approx 2.25$ (and certainly cannot pass $r^2 = 4$ in $n = 32$ without using the global bound, by Heimendahl's local maxima).
- **Region I (large $\lambda_1^2, \lambda_1^{*2}$):** Theorem 2 proves $\Theta_L(1) < \Theta_{\mathbb{Z}^n}(1)$ whenever $r^2 > \frac{n}{4\pi (1 - \Theta_{\mathbb{Z}}(1)^{-n})} \sim \frac{n}{4\pi} \approx 0.0796 n$. By Proposition 4, no purely radial method can beat $r^2 = \Omega(n)$ (e.g., $r^2 \ge 2.8711 = 0.0598 n$ in $n = 48$).
- **Pinch point:** Region I and Region II overlap as long as $r_{\mathrm{I}}^2(n) < r_{\mathrm{II}}^2 \approx 2.25$, i.e., $n \lesssim 4\pi \times 2.25 \approx 28.3$ — matching our numerical degree-5 cutoff ($n = 28$ passes, $n = 29$ fails) almost to the integer!

---

## 4. Surviving Un-Falsified Frontier Directions for All $n$

1. **Multi-axis / rank-$k$ stability + higher-rank sublattice induction (breaking $n = 28$):** Instead of splitting along a single vector $v$ ($O(1) \times O(n-1)$), decomposing along a minimal-determinant rank-$k$ sublattice $M \subset L$ ($O(k) \times O(n-k)$) activates stability of sublattices of rank up to $k+1$ and directly kills the Proposition 4 obstruction $a\Lambda_{n/2} \oplus a^{-1}\Lambda_{n/2}$ (whose destabilizing sublattice has rank $n/2$).
2. **The All-Critical-Points Conjecture (not falsified in any dimension):** Does $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ hold for **every** unit-covolume critical point $L \in \mathrm{SL}_n(\mathbb{R})$ of $\Theta_{\cdot}(t)$ (with NO stability hypothesis at all)?
   - Notice: Bollauf–Lin's 6D unstable counterexample and our Proposition 4 unstable family $a \Lambda_{n/2} \oplus a^{-1} \Lambda_{n/2}$ are **not** critical points!
   - Theorem 3 proves that every critical point automatically obeys $\Theta_L(t) \le (1 + 1/t)^{n/2}$ and automatic quasi-stability $\det(M) \ge ((1-\beta)/t)^{\operatorname{rk}(M)/2}$.
   - Even better, the exact CGF representation $\Theta_L(t) = \int_{\mathbb{R}^n} (\mathbb{E}_{X \sim D_{L, 1/\sqrt{t}}}[\cosh(2\pi t \langle X, x\rangle)])^{-1}\,dx$ converts the conjecture into an extremal inequality for isotropic discrete-Gaussian CGFs on $\mathbb{R}^n$: proving that among isotropic unit-covolume discrete Gaussians, $\mathbb{Z}^n$ minimizes the CGF $\log \mathbb{E}[\cosh(2\pi t \langle X, x\rangle)]$ in the integrated sense $\int e^{-\Lambda_L(x)}\,dx \le \int e^{-\Lambda_{\mathbb{Z}^n}(x)}\,dx$ would prove the conjecture for **all $n$ and all $t > 0$** without ever needing a boundary-case induction on $\mathcal{S}_n$. Testing whether non-stable critical points can ever beat $\Theta_{\mathbb{Z}^n}(t)$ (e.g., via saddle-point searches in $\mathrm{SL}_n(\mathbb{R})$) is the cleanest next discriminator for an all-$n$ proof.
