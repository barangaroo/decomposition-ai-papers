---
title: "An explicit cosine-product bound on the correlation of polynomials over any finite field with non-uniform phases and coprime modular counting"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · doi:10.5281/zenodo.25553419 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=0.9in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{booktabs}
 - \usepackage{array}
 - \usepackage{graphicx}
 - \usepackage{float}
 - \renewcommand{\setminus}{\mathbin{\backslash}}
 - \setlength{\emergencystretch}{3em}
---

# Abstract

Hosseini and Viola (arXiv:2612.35411v1) proved that a degree-$d$ polynomial over $\mathbb{F}_2$ has correlation at most $\cos^n(\delta/2)$ with the phase $e^{i\theta|x|}$ on $\{0,1\}^n$, where $\delta$ is the distance from $\theta$ to an explicit grid. A section commented out of the arXiv source of their paper (not in the compiled PDF) treats odd primes $p$ for the uniform phase: with $M=pq$ and $q$ the least power of $p$ above $d$, it proves $|\mathbb{E}\,e^{2\pi i k(|x|+qP(x))/M}|\le\cos^n(\pi/M)$ and, for Parity, $|\mathbb{E}(-1)^{|x|}\omega_p^{P(x)}|\le(\cos(\pi/M)/\cos(\pi/(2M)))^n$. We extend these bounds to non-uniform phases $e^{i\sum_j\theta_jx_j}$, to polynomials over every finite field $\mathbb{F}_{p^s}$, and to every modular counting indicator $\mathbf{1}[|x|\equiv a \pmod r]-1/r$ with $\gcd(r,p)=1$. For every prime $p$ and degree $d\ge1$, with $m=p^k$ the least power of $p$ above $pd$, $L=m/p$ and $\delta_j$ the distance from $\theta_j$ to $(2\pi/L)\mathbb{Z}$, every $P:\{0,1\}^n\to\mathbb{F}_p$ of degree at most $d$ satisfies
$$\left|\mathbb{E}_{x}\!\left[\omega_p^{P(x)} e^{i \sum_{j} \theta_j x_j}\right]\right| \;\le\; \prod_{j=1}^n \rho_m(\theta_j) \;\le\; \exp\!\left(-\frac{1}{8}\sum_{j=1}^n \min\!\left(\delta_j^2,\, \frac{3\pi^2}{m^2}\right)\right),$$
where $\omega_p=e^{2\pi i/p}$ and $\rho_m$ is an explicit cosine envelope; $\rho_m(\pi)$ is the Parity constant above. Where every $\delta_j\le2\pi/m$, $\rho_m(\theta_j)=\cos(\delta_j/2)$, and a base-$p$ shifting construction gives a matching lower bound within the factor $p\sin(\pi/p)/\pi$ (exact for $d<p$), attained by symmetric polynomials for uniform phases. Against a fixed coprime $\mathrm{MOD}_r$ the bound decays like $\exp(-cn/(p^4d^2))$, so it stays small for $d$ up to a small multiple of $\sqrt n/p^2$; the classical exponential bounds (Bourgain; Green, Roy and Straubing; Chattopadhyay) need $d<c\log n$, and Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola (arXiv:2609.28839v2) treat Parity. A corollary bounds the correlation of depth-$\Delta$ $\mathrm{AC}^0[p^s]$ circuits of size $\exp(c_0n^{1/(2\Delta+1)})$ with coprime $\mathrm{MOD}_r$ by $\frac{2(r-1)}{r}\exp(-c_0n^{1/(2\Delta+1)})$. The proofs are on paper; Python programs check finite cases exactly or by exhaustive enumeration. Preprint, not peer reviewed.

# 1. Introduction and prior work

Bounding the correlation between low-degree polynomials over a finite field $\mathbb{F}_q$ ($q = p^s$) and modular counting functions on $\{0, 1\}^n$ is a classical problem in Boolean circuit complexity, going back to Razborov (1987), who proved exponential lower bounds for $\mathrm{AC}^0[\oplus]$ against Majority, and Smolensky (1987), who showed that $\mathrm{AC}^0[p]$ cannot compute $\mathrm{MOD}_r$ for $r$ not a power of $p$; their methods give $O(d/\sqrt{n})$ correlation bounds. For fixed characteristic $p$ and degree $d \ge \log n$, establishing exponentially small correlation bounds against explicit functions remained open until Chattopadhyay, Hatami, Lee, Lovett, Tal, and Viola (`arXiv:2609.28839v2`, 11 October 2026) used the notion of versatile functions (due to Kopparty 2011; Definition 1 of `arXiv:2609.28839v2`) and proved $\exp(-\Omega(n/d^2))$ correlation bounds for Boolean-valued polynomials against XOR of Majority on blocks over every field (Theorem 1 and Theorem 3.3 of `arXiv:2609.28839v2`). For odd primes $p \ne 2$, they also proved that Parity is versatile over $\mathbb{F}_p$ (Lemma 3.2 of `arXiv:2609.28839v2`), obtaining in Corollary 3.4(3) (p. 9) the upper bound $\bigl|\mathbb{E}_x[\omega_p^{P(x)} (-1)^{|x|}]\bigr| \le \frac{p}{2}\bigl(\sqrt{\frac{2}{\pi}} \frac{4(p-1)d}{\sqrt{\ell}}\bigr)^k$ for $n = k \ell$ (odd $\ell$), whose continuous-$\ell$ optimization yields the asymptotic envelope $\frac{p}{2}\exp\!\bigl(-\frac{\pi}{64 e (p-1)^2 d^2} n\bigr)$. Because Theorem 3.3 bounds correlation with an XOR of a balanced versatile Boolean function on blocks, that argument covers Parity ($r = 2$, odd $p$) but not $\mathrm{MOD}_r$ indicators with $r \ge 3$, which are unbalanced, nor general complex phases $e^{i\theta|x|}$.

Earlier exponential correlation bounds between low-degree modular polynomials and coprime modular counting functions at small degree ($d \ll \log n$) were proved by Bourgain (2005) (for polynomials modulo odd integers against Parity), Green, Roy, and Straubing (2005) (extending to all coprime moduli, including $\mathbb{F}_2$ and composite moduli), and Chattopadhyay (2007) (with dependence $\exp(-\Omega(n/C^d))$ for $C = p 2^{p-1}$, as cited in `arXiv:2609.28839v2`, p. 10); for $d \ge \log n$, those estimates become trivial. For $p = 2$, Ivanov, Pavlovic, and Viola (2023; abstract of arXiv:2311.09370v1) determined the maximum correlation between quadratic polynomials modulo $2$ and the functions $x \mapsto z^{\sum_i x_i}$ for every $z$ on the complex unit circle, showed that it is achieved by symmetric polynomials, and conjectured that polynomials maximizing correlation with modular counting functions are symmetric. On 21 December 2026, Hosseini and Viola (`arXiv:2612.35411v1`, Theorem 1) proved that for $p = 2$, letting $m$ be the least power of $2$ strictly greater than $2d$ and $\delta = \min_{a \in \mathbb{Z}} |\theta - 4\pi a/m|$, the maximum correlation $M_d^{(2)}(n, \theta) := \max_{\deg P \le d} |\mathbb{E}_x[(-1)^{P(x)} e^{i \theta |x|}]|$ satisfies
$$\frac{2}{\pi} \cos^n\!\left(\frac{\delta}{2}\right) \;\le\; M_d^{(2)}(n, \theta) \;\le\; \cos^n\!\left(\frac{\delta}{2}\right),$$
confirming up to the constant factor $2/\pi$ the conjecture of Ivanov, Pavlovic, and Viola (2023) that symmetric polynomials maximize correlation with modular counting over $\mathbb{F}_2$, while Proposition 2 of `arXiv:2612.35411v1` exhibits a degree-6 polynomial showing that some constant loss is unavoidable.

For odd primes $p \ge 3$, the situation differs structurally from $p = 2$. Green (2004) determined exactly the maximum correlation between quadratic polynomials modulo $3$ and Parity (as stated in Ivanov, Pavlovic, and Viola, arXiv:2311.09370v1, Section 1.2.1), and symmetric quadratic polynomials have exponentially smaller correlation (Hosseini and Viola, arXiv:2612.35411v1, Section 1). We did not read Green's paper; our exhaustive enumeration gives the maxima $0.8660, 0.8660, 0.7500, 0.7500, 0.6495$ for $n = 1, \dots, 5$, which equal $(\sqrt3/2)^{\lceil n/2\rceil}$, per-bit base $(3/4)^{1/4} \approx 0.930605$. Green, Kreymer, and Viola (2017) extended the separation to every odd $p$ and infinitely many degrees, $d \in [0.995p^t - 1, p^t)$ for $n$ at least of order $d^2 \log d$ (abstract of the authors' preprint). Consequently, an inequality of the form $M_d^{(p)}(n, \theta) \le \cos^n(\delta/2)$ is false in general for $p \ge 3$ (for $p = 3$, $d = 2$, $n = 4$, $\theta = \pi$, $\delta = \pi/3$, we have $\cos^4(\pi/6) = 9/16 = 0.5625 < 0.7500 = M_2^{(3)}(4, \pi)$).

**The odd-prime case in the Hosseini–Viola source.** The odd-prime uniform case of the support-bound argument already appears in a section that is commented out of the arXiv source of Hosseini and Viola (file \texttt{main.tex} of arXiv:2612.35411v1, section “Parity against polynomials over odd prime fields”; not in the compiled PDF). With $q$ the least power of $p$ greater than $d$ and $M = pq$ (our $m$), that section proves, for odd $p$, $|\mathbb{E}_x e^{2\pi i kD/M}| \le \cos^n(\pi/M)$ for $D = |x| + q\widetilde P(x) \bmod M$ and every nonzero frequency $k$, which is Theorem 1 below with uniform weights; deduces $|\mathbb{E}_x(-1)^{|x|}\omega_p^{P(x)}| \le (\cos(\pi/M)/\cos(\pi/(2M)))^n$, which is $\rho_m(\pi)^n$ in our notation (the Parity case of Theorem 2); and, with a matching lower bound, that the largest Parity correlation is $\exp(-\Theta_p(n/d^2))$ for $1 \le d = o(\sqrt n)$; it then remarks that a $\mathrm{MAJ}\circ\mathrm{MOD}_p\circ\mathrm{AND}_d$ circuit computing Parity needs top fan-in $\exp(\Omega_p(n/d^2))$. Another commented-out section of the same file, “A direct proof of the general support bound”, proves the support lemma over any field, and its remark on more general leading forms gives the rank bound for weighted leading forms; the rank for the product weights of our Lemma 2 is computed here by diagonal conjugation. Relative to that source, the following are new here: non-uniform phases and the full envelope $\rho_m$ (Theorem 2), the near-grid lower bound for odd $p$ (Theorem 2(1)), $\mathrm{MOD}_r$ for $r \ge 3$ and polynomials over extension fields $\mathbb{F}_{p^s}$ (Corollary 3), and the $\mathrm{AC}^0[p^s]$ corollary (Corollary 4). Theorem 1 with general coprime weights is the weighted form of the same argument, written out in full.

Our method adapts the power-of-$p$ support-bound strategy of Hosseini and Viola (arXiv:2612.35411v1, and its odd-prime section above) to every prime $p \ge 2$, with two structural replacements:

1. We replace uniform Hamming weight $|x|$ by weighted sums $W(x) = \sum_{j=1}^n w_j x_j$ with arbitrary coprime weights $w_j \in (\mathbb{Z}/m\mathbb{Z})^\times$, using a generating-function extraction of the top-degree part of $\binom{W(x)}{r} \bmod p$ and diagonal conjugation $W^{(w)}_{s, s+d_0} = D_{\mathrm{row}} W_{s, s+d_0} D_{\mathrm{col}}$ over $\mathbb{F}_p$ to preserve the exact mod-$p$ inclusion-matrix rank of Frankl (1990) and Wilson (1990).
2. We replace the complex noise operator $T_{-i \tan(t/2)}$ of Hosseini and Viola (`arXiv:2612.35411v1`, Lemma 4 and Claim 7) with an elementary $2 \times 2$ complex vector interpolation between consecutive coprime grid angles $2\pi u_j/m$ and $2\pi v_j/m$. This simultaneously handles arbitrary non-uniform phase vectors $\theta = (\theta_1, \dots, \theta_n) \in \mathbb{R}^n$, recovers the exact bound $\cos^n(\delta/2)$ in the near-grid regime ($\delta_j \le 2\pi/m$), and bridges the away-grid intervals ($2\pi/m < \delta_j \le \pi p/m$, present whenever $p \ge 3$) with the explicit arch bound $\rho_m(\theta_j) \le \cos(\pi/m)/\cos(\pi/(2m)) \le \exp(-3\pi^2/(8m^2))$.

**Prior-work search statement.** Apart from the commented-out sections of the Hosseini–Viola source described above, which contain Theorem 1 for uniform weights and the Parity case of Theorem 2, we found no earlier proof of exponential correlation bounds for arbitrary-degree polynomials over $\mathbb{F}_{p^s}$ ($p \ge 3$) against $\mathrm{MOD}_r$ ($r \ge 3$, $\gcd(r,p)=1$), nor of the non-uniform phase bound $\prod_{j=1}^n \rho_m(\theta_j)$, nor of the near-grid lower bound for odd primes (including the character $e^{2\pi i|x|/(p+1)}$). We searched arXiv (including the source files of arXiv:2612.35411v1 and arXiv:2609.28839v2), OpenAlex and its citation lists, TheoremSearch, zbMATH Open, Zenodo, GitHub and the web on 23 December 2026, by the names of the problems and by the objects in words; some automated arXiv and OpenAlex queries were rate-limited and were repeated by web search. arXiv lists only version 1 of arXiv:2612.35411. The search log is in the archive. This is not a claim of priority.

\begin{figure}[p]
\centering
\includegraphics[width=0.88\textwidth]{figures/fig1_fp_correlation.pdf}
\caption{Two-regime correlation dichotomy over $\mathbb{F}_3$ and universal per-bit decay rate across $p = 2, 3, 5$ (generated by \texttt{paper/figures/make\_fig1.py}). \textbf{Panel A (exact enumeration, $p = 3, d = 2, m = 9, n = 4$):} Per-bit envelope $\rho_9(\theta)$ from Theorem 2 (solid) versus symmetric baseline $\cos(\delta/2)$ (dashed), exact exhaustive maximum over all 59,049 degree-$\le 2$ polynomials over $\mathbb{F}_3$ (circles), and exact symmetric maximum (crosses) on $[0, 2\pi/3]$. Exact equality holds on the near-grid intervals $[0, 2\pi/9]$ and $[4\pi/9, 2\pi/3]$ (including $\mathrm{MOD}_4$ at $\theta = \pi/2$, $\cos(\pi/12) \approx 0.9659$). Inside the shaded away-grid interval $(2\pi/9, 4\pi/9)$, non-symmetric polynomials exceed $\cos(\delta/2)$ and reach the per-bit base of the exact quadratic Parity maxima, $(3/4)^{1/4} \approx 0.9306$, below the arch $\cos(\pi/9)/\cos(\pi/18) \approx 0.9542$. \textbf{Panel B (exact formula):} Rescaled decay rate $-m^2 \ln \rho_m(\delta)$ versus $u = m\delta/(2\pi) \in [0, p/2]$ for $(p, m) = (2, 16), (3, 27), (5, 25)$, showing the universal near-grid curve $\frac{1}{8}(m\delta)^2$ ($u \le 1$) and the away-grid arches for $1 < u \le p/2$ ($p \ge 3$, $(p-3)/2$ full arches plus a final half-arch), bounded below by $3\pi^2/8 \approx 3.701$.}
\label{fig:dichotomy}
\end{figure}

Figure \ref{fig:dichotomy} illustrates the two-regime dichotomy and universal decay rate, and Table 1 places our theorems alongside the strongest prior bounds.

At $p = 3, d = 2$ ($m = 9$) against Parity ($\theta = \pi$), Theorem 2 gives per-bit base $\cos(\pi/9)/\cos(\pi/18) \approx 0.954189 = \exp(-0.046894)$ (closed-form rate $3\pi^2/(8 \cdot 81) \approx 0.045693$), compared with the continuous-$\ell$ optimization rate $\frac{\pi}{64 e \cdot 16} \approx 0.001129$ ($\exp(-0.001129) \approx 0.998872$) from Corollary 3.4(3) of `arXiv:2609.28839v2` (an absolute per-bit decay-rate gain of $+0.045765$, while the exact quadratic Parity maxima have per-bit base $(3/4)^{1/4} \approx 0.930605 = \exp(-0.071921)$). For Parity the comparison depends on $p$ and on where $d$ falls between powers of $p$. Our per-bit rate $-\ln\rho_m(\pi) \ge 3\pi^2/(8m^2)$ and the continuous-$\ell$ rate $\pi/(64e(p-1)^2d^2)$ of `arXiv:2609.28839v2` Corollary 3.4(3) have ratio at least $24\pi e(p-1)^2d^2/m^2 \ge 24\pi e(p-1)^2/p^4$, which exceeds $1$ for every $p \le 13$; so for $p \le 13$ our rate is the larger one for every $d$. For $p \ge 17$ the rate of `arXiv:2609.28839v2` is larger for some degrees, namely those with $m/d$ above about $\sqrt{24\pi e}\,(p-1) \approx 14.3(p-1)$, which happens when $d$ lies just at or above a power of $p$ (for example $p = 17$, $d = 1$, $m = 289$); a direct evaluation of both rates for $p \in \{17, 19, 23, 29\}$ and $d < p^3$ confirms this. Thus for Parity with large $p$ and $d \ll p^{k-1}$ the bound of Chattopadhyay et al.\ can be the stronger one.

\begin{table}[H]
\centering
\footnotesize
\setlength{\tabcolsep}{3.5pt}
\renewcommand{\arraystretch}{1.15}
\caption{Comparison of correlation bounds between low-degree finite-field polynomials (or $\mathrm{AC}^0[p^s]$ circuits) and modular counting functions.}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{2.35cm}>{\raggedright\arraybackslash}p{1.95cm}>{\raggedright\arraybackslash}p{2.25cm}>{\raggedright\arraybackslash}p{2.05cm}>{\raggedright\arraybackslash}p{3.05cm}>{\raggedright\arraybackslash}p{3.35cm}@{}}
\toprule
\textbf{Source} & \textbf{Field / Circuit} & \textbf{Target} & \textbf{Regime} & \textbf{Upper bound} & \textbf{Tightness / Scope} \\
\midrule
Razborov (1987); Smolensky (1987) & $\mathrm{AC}^0[\oplus]$; $\mathrm{AC}^0[p]$ & Majority; $\mathrm{MOD}_r$ ($r$ not a power of $p$) & $d = o(\sqrt{n})$ & $O_p(d/\sqrt{n})$ (from their methods) & Inverse-polynomial in $n$ \\
Green (2004) & $\mathbb{F}_3$, $d=2$ & Parity ($r=2$) & $d=2$, all $n$ & Exact maximum; $(\sqrt3/2)^{\lceil n/2\rceil}$ for $n \le 5$ (our enumeration) & Symmetric polys exponentially worse \\
Bourgain (2005) & Mod odd $q$ & Parity ($r=2$) & $d < c\log n$ & $\exp(-\Omega_q(n/c^d))$ & Trivial once $d = \Omega(\log n)$ \\
Green, Roy, Straubing (2005); Chattopadhyay (2007) & Mod $q$ (incl.\ $\mathbb{F}_p$, composite $q$) & $\mathrm{MOD}_r$ ($\gcd(r,q)=1$) & $d < c\log n$ & $\exp(-\Omega_{q,r}(n/C^d))$ & All coprime $(q,r)$; trivial once $d = \Omega(\log n)$ \\
Green, Kreymer, Viola (2017) & $\mathbb{F}_p$ (odd $p$), $d \in [0.995p^t-1, p^t)$ & Parity ($r=2$) & Block-symmetric, $n \ge c\,d^2\log d$ & Lower-bound separation & Symmetric polys exponentially worse for these $d$ \\
Ivanov, Pavlovic, Viola (2023) & $\mathbb{F}_2$, $d=2$ & $z^{|x|}$, every $|z|=1$ & $d=2$ & Exact maximum & Attained by symmetric polys; conjectured for all $d$ \\
Chattopadhyay et al.\ (\texttt{2609.28839v2}, Cor.\ 3.4(3)) & $\mathbb{F}_p$ ($p \ge 3$ prime) & Parity ($r=2$) only & $d = o(\sqrt{n}/p)$, $n=k\ell$ (odd $\ell$) & $\frac{p}{2}(\sqrt{\frac{2}{\pi}}\frac{4(p-1)d}{\sqrt{\ell}})^k$; cont.-$\ell$: $\frac{p}{2}e^{-\frac{\pi n}{64e(p-1)^2 d^2}}$ & Parity only ($r=2$); no $r \ge 3$ or general phase $\theta$ \\
Hosseini \& Viola (\texttt{2612.35411v1}, Thm.\ 1) & $\mathbb{F}_2$ ($p=2$) & Uniform $e^{i\theta|x|}$ & All $d \ge 1$ ($m \le 4d$) & $\cos^n(\delta/2)$ & Tight within $2/\pi$; $p=2$ and uniform $\theta$ only \\
Hosseini \& Viola, source of \texttt{2612.35411v1} (commented out; not in PDF) & $\mathbb{F}_p$ (odd $p$) & $e^{2\pi i k|x|/M}$ (uniform); Parity & All $d \ge 1$ ($M = pq \le p^2 d$) & $\cos^n(\pi/M)$; Parity: $(\frac{\cos(\pi/M)}{\cos(\pi/(2M))})^n$ & Parity: $\exp(-\Theta_p(n/d^2))$ \\
\textbf{This paper (Thms.\ 1--2, Cors.\ 3--4)} & \textbf{All $\mathbb{F}_{p^s}$ ($p \ge 2$); $\mathrm{AC}^0[p^s]$} & \textbf{Non-uniform $e^{i\theta\cdot x}$; all coprime $\mathrm{MOD}_r$} & \textbf{All $d \ge 1$ ($m \le p^2 d$); $n \ge (\ln p)/A$, $S \le e^{c_0 n^{1/(2\Delta+1)}}$} & \textbf{$\prod_j \rho_m(\theta_j) \le e^{-\frac{1}{8}\sum_j \min(\delta_j^2, \frac{3\pi^2}{m^2})}$; $\mathrm{AC}^0[p^s]$: $\frac{2(r-1)}{r}e^{-c_0 n^{1/(2\Delta+1)}}$} & \textbf{New: non-uniform phases, full envelope, near-grid lower bound for odd $p$ (within $\frac{p\sin(\pi/p)}{\pi}$), $\mathrm{MOD}_r$ ($r \ge 3$), $\mathbb{F}_{p^s}$, $\mathrm{AC}^0[p^s]$} \\
\bottomrule
\end{tabular}
\end{table}


# 2. Results

Throughout, $p \ge 2$ is a prime, $\omega_p := e^{2\pi i/p}$, and functions $P : \{0, 1\}^n \to \mathbb{F}_p$ are identified with their unique multilinear polynomials in $\mathbb{F}_p[x_1, \dots, x_n]/(x_1^2 - x_1, \dots, x_n^2 - x_n)$, with total degree $\deg(P)$ (taking $\deg(0) = -\infty$). For a phase vector $\theta = (\theta_1, \dots, \theta_n) \in \mathbb{R}^n$, we write $\theta \cdot x := \sum_{j=1}^n \theta_j x_j$, and for uniform $\theta_1 = \dots = \theta_n = \theta \in \mathbb{R}$, we define
$$M_d^{(p)}(n, \theta) := \max_{\deg(P) \le d} \left|\mathbb{E}_{x \in \{0,1\}^n}\!\left[\omega_p^{P(x)} e^{i \theta |x|}\right]\right|, \qquad M_{d, \mathrm{sym}}^{(p)}(n, \theta) := \max_{\substack{\deg(P) \le d \\ P \text{ symmetric}}} \left|\mathbb{E}_{x \in \{0,1\}^n}\!\left[\omega_p^{P(x)} e^{i \theta |x|}\right]\right|,$$
where expectations and probabilities over $x \in \{0, 1\}^n$ are with respect to the uniform distribution.

For $d \ge 1$, let $m = p^k$ be the least power of $p$ strictly greater than $p d$ (so $k \ge 2$, $p^{k-2} \le d < p^{k-1} = m/p$, and $p d < m \le p^2 d$), and set $L := m/p = p^{k-1}$. For any $\theta \in \mathbb{R}$, let
$$\delta(\theta) := \min_{a \in \mathbb{Z}} \left|\theta - \frac{2\pi a}{L}\right| \in \left[0, \, \frac{\pi p}{m}\right].$$
We define the piecewise cosine envelope $\rho_m : \mathbb{R} \to (0, 1]$ by
$$\rho_m(\theta) := \begin{cases} \cos\!\left(\dfrac{\delta(\theta)}{2}\right), & \text{if } 0 \le \delta(\theta) \le \dfrac{2\pi}{m} \quad (\text{near-grid regime}), \\[10pt] \dfrac{\cos\!\left(\dfrac{\pi}{2m} - \dfrac{\alpha(\theta)}{2}\right) \cos\!\left(\dfrac{\pi}{m}\right)}{\cos\!\left(\dfrac{\pi}{2m}\right)}, & \text{if } \dfrac{2\pi}{m} < \delta(\theta) \le \dfrac{\pi p}{m} \quad (\text{away-grid regime}), \end{cases}$$
where the away-grid condition $2\pi/m < \delta(\theta) \le \pi p/m$ is empty when $p = 2$ (since $\pi p/m = 2\pi/m$) and nonempty when $p \ge 3$, in which case $r(\theta) := \lfloor m \delta(\theta)/(2\pi) \rfloor \in \{1, \dots, (p-1)/2\}$ and $\alpha(\theta) := \delta(\theta) - 2\pi r(\theta)/m \in [0, 2\pi/m)$. Note that $\rho_m$ is continuous and $2\pi/L$-periodic on $\mathbb{R}$, with $\rho_m(\theta) = \cos(\pi/m)$ at $\delta(\theta) = 2\pi r/m$ for every $r \in \{1, \dots, (p-1)/2\}$ ($p \ge 3$).

Our support lower bound uses the following external rank theorem for subset inclusion matrices $W_{u, t}$ (indexed by $u$-subsets and $t$-subsets of $[n]$, with $(A, T)$-entry $1$ if $A \subseteq T$ and $0$ otherwise).

**Theorem A (Frankl 1990; Wilson 1990; Chowdhury `arXiv:1511.03623v3`, Theorem 1.6).** *For every prime $p$ and all integers $0 \le u \le t \le n - u$ (that is, $u + t \le n$),*
$$\operatorname{rank}_{\mathbb{F}_p}(W_{u, t}) = \sum_{\substack{0 \le i \le u \\ p \,\nmid\, \binom{t-i}{u-i}}} \left(\binom{n}{i} - \binom{n}{i-1}\right),$$
*with the convention $\binom{n}{-1} := 0$.*

**Lemma 1 (Weighted $p$-adic digit degree and top-degree invariance).** *Let $p \ge 2$ be prime, $k \ge 1$, $m = p^k$, and $n \ge 1$. Let $w = (w_1, \dots, w_n) \in \mathbb{Z}_{\ge 1}^n$ satisfy $p \nmid w_j$ for all $j \in [n]$, and set $W(x) := \sum_{j=1}^n w_j x_j$. Let $P : \{0, 1\}^n \to \mathbb{F}_p$ have $\deg(P) < m/p$, fix $b \in \{0, \dots, m-1\}$, and define $Q_b : \{0, 1\}^n \to \mathbb{F}_p$ by $Q_b(x) := \mathbf{1}[W(x) + (m/p)\widetilde{P}(x) \equiv b \pmod m]$, where $\widetilde{P}(x) \in \{0, \dots, p-1\}$ is the canonical integer lift of $P(x)$. Then:*

1. *For every integer $r \ge 0$, the function $F_r(x) := \binom{W(x)}{r} \bmod p$ has multilinear degree at most $r$, and its homogeneous degree-$r$ part is $\sum_{|B| = r} (\prod_{j \in B} w_j) x_B \pmod p$, where $x_B := \prod_{j \in B} x_j$.*
2. *The multilinear polynomial $Q_b$ has degree at most $m - 1$, and its homogeneous degree-$(m-1)$ part is independent of $P$ and $b$, equal to*
   $$\mathrm{top}_{m-1}(Q_b)(x) = \sum_{\substack{B \subseteq [n] \\ |B| = m-1}} \left(\prod_{j \in B} w_j\right) x_B \pmod p.$$

**Lemma 2 (Weighted support lower bound).** *Under the hypotheses of Lemma 1, assume in addition that $n \ge m - 1$, and put $a := \lfloor (n - m + 1)/2 \rfloor$. Then for every $b \in \{0, \dots, m-1\}$,*
$$\Pr_{x \in \{0,1\}^n}\bigl[Q_b(x) = 1\bigr] \;\ge\; \Pr_{x \in \{0,1\}^n}\bigl[|x| \equiv a \pmod m\bigr] \;\ge\; \frac{1}{m} - \frac{m-1}{m} \cos^n\!\left(\frac{\pi}{m}\right) \;\ge\; \frac{1}{m} - \cos^n\!\left(\frac{\pi}{m}\right).$$

**Theorem 1 (Exact prime-power modular correlation and weighted phase bound).** *Let $p \ge 2$ be prime, $k \ge 1$, $m = p^k$, $d \in \mathbb{Z}_{\ge 0}$ with $d < m/p$, and $n \ge 1$. For every integer weight vector $w = (w_1, \dots, w_n) \in \mathbb{Z}^n$ with $p \nmid w_j$ for all $j \in [n]$ and every polynomial $P : \{0, 1\}^n \to \mathbb{F}_p$ with $\deg(P) \le d$,*
$$\left|\mathbb{E}_{x \in \{0,1\}^n}\!\left[\omega_p^{P(x)} e^{\frac{2\pi i}{m} \sum_{j=1}^n w_j x_j}\right]\right| \;\le\; \cos^n\!\left(\frac{\pi}{m}\right).$$
*In particular, taking $w = (1, \dots, 1)$ and $P \equiv 0$ yields the exact determination $M_d^{(p)}(n, 2\pi/m) = \cos^n(\pi/m)$ for all $n \ge 1$ and $0 \le d < m/p$.*

*Source note.* For $w = (1, \dots, 1)$ and odd $p$, the upper bound of Theorem 1 is proved in the commented-out odd-prime section of the Hosseini–Viola source (Section 1); its remark on general leading forms indicates the weighted case.

**Lemma 3 (Non-uniform angle shifting over $\mathbb{F}_p$).** *Let $p \ge 2$ be prime, $k \ge 2$, $L = p^{k-1}$, and $n \ge 1$. For any $a = (a_1, \dots, a_n) \in \{0, \dots, L-1\}^n$, set $A(x) := \sum_{j=1}^n a_j x_j$ and, for each $c \in \{0, \dots, L-1\}$, define $P_c(x) := \binom{A(x) + c}{p^{k-2}} \bmod p$. Then:*

1. *Each $P_c : \{0, 1\}^n \to \mathbb{F}_p$ has multilinear degree at most $p^{k-2}$ (and is symmetric whenever $a_1 = \dots = a_n$).*
2. *With $\omega_L := e^{2\pi i/L}$, every $x \in \{0, 1\}^n$ satisfies*
   $$\frac{1}{L} \sum_{c=0}^{L-1} \omega_L^{A(x) + c} \, \omega_p^{-P_c(x)} = \gamma_{p, k} := \frac{1 - e^{2\pi i / p}}{p^{k-2}\bigl(1 - e^{2\pi i / p^{k-1}}\bigr)},$$
   *with modulus $|\gamma_{p, k}| = \dfrac{\sin(\pi/p)}{p^{k-2}\sin(\pi/p^{k-1})} \ge \dfrac{p \sin(\pi/p)}{\pi} \ge \dfrac{2}{\pi}$, and $|\gamma_{p, 2}| = 1$.*

**Lemma 4 ($2 \times 2$ complex vector interpolation).** *Let $\phi_1 < \phi_2$ be real numbers with $\Delta := \phi_2 - \phi_1 \in (0, 2\pi)$, and let $\phi \in [\phi_1, \phi_2]$ with $\alpha := \phi - \phi_1 \in [0, \Delta]$. There exist unique $c_1, c_2 \in \mathbb{C}$ such that $e^{i \phi y} = c_1 e^{i \phi_1 y} + c_2 e^{i \phi_2 y}$ for both $y \in \{0, 1\}$, and they satisfy*
$$|c_1| + |c_2| = \frac{\cos\!\left(\frac{\Delta - 2\alpha}{4}\right)}{\cos\!\left(\frac{\Delta}{4}\right)}.$$

**Theorem 2 (All-prime, all-angle, non-uniform correlation bound and two-regime dichotomy).** *Let $p \ge 2$ be prime, $d \ge 1$, $n \ge 1$, and let $m = p^k$ be the least power of $p$ strictly greater than $p d$ (so $k \ge 2$ and $p d < m \le p^2 d$). For every phase vector $\theta = (\theta_1, \dots, \theta_n) \in \mathbb{R}^n$ with shift distances $\delta_j := \delta(\theta_j) \in [0, \pi p/m]$ and every polynomial $P : \{0, 1\}^n \to \mathbb{F}_p$ with $\deg(P) \le d$,*
$$\left|\mathbb{E}_{x \in \{0,1\}^n}\!\left[\omega_p^{P(x)} e^{i \sum_{j=1}^n \theta_j x_j}\right]\right| \;\le\; \prod_{j=1}^n \rho_m(\theta_j) \;\le\; \exp\!\left(-\frac{1}{8} \sum_{j=1}^n \min\!\left(\delta_j^2, \, \frac{3\pi^2}{m^2}\right)\right) \;\le\; \exp\!\left(-\frac{3}{8p^2} \sum_{j=1}^n \delta_j^2\right).$$
*Moreover:*

1. *(Near-grid optimality of symmetric polynomials.) If every coordinate lies in the near-grid regime ($\delta_j \le 2\pi/m$ for all $j \in [n]$), then*
   $$|\gamma_{p, k}| \prod_{j=1}^n \cos\!\left(\frac{\delta_j}{2}\right) \;\le\; \max_{\deg(P) \le d} \left|\mathbb{E}_x\!\left[\omega_p^{P(x)} e^{i \theta \cdot x}\right]\right| \;\le\; \prod_{j=1}^n \cos\!\left(\frac{\delta_j}{2}\right),$$
   *where $|\gamma_{p, k}| \ge \frac{p \sin(\pi/p)}{\pi} \ge \frac{2}{\pi}$ (and $|\gamma_{p, 2}| = 1$, giving exact equality whenever $1 \le d < p$). When $\theta_1 = \dots = \theta_n = \theta$, the lower bound is attained by a symmetric polynomial of degree at most $p^{k-2} \le d$. In particular, for every prime $p \ge 2$ and every $d \ge 1$, the modulus $r = p + 1$ ($\theta = 2\pi/(p+1)$) satisfies $\delta = \frac{2\pi p}{(p+1)m} < \frac{2\pi}{m}$ and lies in the near-grid regime, so symmetric polynomials over $\mathbb{F}_p$ attain $M_d^{(p)}(n, 2\pi/(p+1))$ up to the factor $\frac{p\sin(\pi/p)}{\pi}$.*
2. *(Trivial-character domination.) For every $\theta \in \mathbb{R}$, $|\cos(\theta/2)| \le \rho_m(\theta)$.*

*Source note.* For odd $p$ and $\theta_1 = \dots = \theta_n = \pi$ (Parity), $\rho_m(\pi) = \cos(\pi/m)/\cos(\pi/(2m))$ and the upper bound is the Parity bound of the commented-out odd-prime section of the Hosseini–Viola source (Section 1). The non-uniform phases, the rest of the envelope and Part (1) are not there.

**Corollary 3 (Extension fields $\mathbb{F}_{p^s}$, arbitrary output maps, and all $\mathrm{MOD}_r$).** *Let $q = p^s$ ($p$ prime, $s \ge 1$), $d \ge 1$, $n \ge 1$, and let $m = p^k$ be the least power of $p$ strictly greater than $p d$. Let $P : \{0, 1\}^n \to \mathbb{F}_q$ be a polynomial of total degree at most $d$, and let $g : \mathbb{F}_q \to \mathbb{C}$ satisfy $\|g\|_\infty := \max_{y \in \mathbb{F}_q} |g(y)| \le 1$. Put $K_g := \sum_{\alpha \in \mathbb{F}_q} |\widehat{g}(\alpha)|$, where $\widehat{g}(\alpha) = q^{-1} \sum_{y \in \mathbb{F}_q} g(y) \omega_p^{-\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(\alpha y)}$; then $K_g \le \sqrt{q}$, and $K_g = 1$ whenever $g = \mathbf{1}_{y_0}$ is a single-point indicator (in particular, $K_g = 1$ when $P : \{0,1\}^n \to \{0,1\} \subseteq \mathbb{F}_q$ is Boolean-valued and $g(y) = \mathbf{1}[y = 1]$). Then:*

1. *For every $\theta \in \mathbb{R}^n$, $\bigl|\mathbb{E}_x[g(P(x)) e^{i \theta \cdot x}]\bigr| \le K_g \prod_{j=1}^n \rho_m(\theta_j)$.*
2. *For every integer $r \ge 2$ that is not a power of $p$,*
   $$\left|\mathbb{E}_x\!\left[g(P(x)) e^{2\pi i |x| / r}\right]\right| \;\le\; K_g \exp\!\left(-\frac{\pi^2 \min(4p^2/r^2, \, 3)}{8 m^2} n\right).$$
3. *For every integer $r \ge 2$ with $\gcd(r, p) = 1$ and every residue $a \in \{0, \dots, r-1\}$,*
   $$\left|\mathbb{E}_x\!\left[g(P(x)) \left(\mathbf{1}\bigl[|x| \equiv a \pmod r\bigr] - \frac{1}{r}\right)\right]\right| \;\le\; \frac{r - 1}{r} K_g \exp\!\left(-\frac{\pi^2 \min(4p^2/r^2, \, 3)}{8 m^2} n\right).$$

**Corollary 4 (Exponential correlation bounds for $\mathrm{AC}^0[p^s]$ against every coprime $\mathrm{MOD}_r$).** *Fix a prime $p \ge 2$, integers $s \ge 1$, $\Delta \ge 1$, and $r \ge 2$ with $\gcd(r, p) = 1$, and a residue $a \in \{0, \dots, r-1\}$. Let $C : \{0, 1\}^n \to \{0, 1\}$ be an $\mathrm{AC}^0[p^s]$ circuit of depth $\Delta$ and size $S \ge 1$ composed of $\mathrm{NOT}$, unbounded fan-in $\mathrm{OR}$, $\mathrm{AND}$, and $\mathrm{MOD}_{p^s}$ gates. Set*
$$A := \frac{\pi^2 \min(4p^2/r^2, \, 3)}{8 p^4 (p^s - 1)^{2\Delta}}, \qquad c_0 := 2^{-2\Delta} (\ln p)^{\frac{2\Delta}{2\Delta + 1}} A^{\frac{1}{2\Delta + 1}}.$$
*Then for every integer $\ell \ge 1$,*
$$\left|\mathbb{E}_{x \in \{0,1\}^n}\!\left[C(x)\left(\mathbf{1}\bigl[|x| \equiv a \pmod r\bigr] - \frac{1}{r}\right)\right]\right| \;\le\; \frac{r - 1}{r}\left(S p^{-\ell} + \exp\!\left(-\frac{A n}{\ell^{2\Delta}}\right)\right).$$
*In particular, for every $n \ge (\ln p)/A$ and every circuit size $S \le \exp\bigl(c_0 \, n^{\frac{1}{2\Delta + 1}}\bigr)$,*
$$\left|\mathbb{E}_{x \in \{0,1\}^n}\!\left[C(x)\left(\mathbf{1}\bigl[|x| \equiv a \pmod r\bigr] - \frac{1}{r}\right)\right]\right| \;\le\; \frac{2(r - 1)}{r} \exp\!\left(-c_0 \, n^{\frac{1}{2\Delta + 1}}\right).$$

**Computational result 5 (Exact finite-case verification and negative controls).** *Two independent Python verification scripts (`verify/micro_test.py` and `verify/independent_check.py`) and an adversarial stress script (`verify/stress.py`), each running in under 1 second on an Apple M5 Max, confirm: (i) exact modular agreement of Theorem A and weighted diagonal conjugation for $p \in \{2, 3, 5\}$ and $n \in \{4, 5, 6, 7\}$; (ii) exact Mobius-transform degree-$(m-1)$ coefficients and integer support counts of $Q_b$ in `verify/micro_test.py` for $(p, m, n, d) \in \{(2, 4, 8, 1), (3, 9, 10, 2), (3, 9, 11, 2), (5, 5, 7, 0)\}$, and direct full-space $\mathbb{F}_p$-span dimensions of $\{x_A Q_b\}$ in `verify/independent_check.py` for $(p, m, n, d) \in \{(5, 5, 6, 0), (5, 5, 7, 0), (3, 9, 9, 2)\}$; (iii) exact rational interval certification (`fractions.Fraction`, zero floating point) of $\cos(\pi/m)/\cos(\pi/(2m)) \le \exp(-3\pi^2/(8m^2))$ for $m \in \{3, 4, 5, 7, 8, 9, 11, 16, 25, 27, 49, 81, 121\}$, 50-digit `decimal.Decimal` certification of Lemma 4 and Theorem 2 across $p \in \{2, 3, 5, 7, 11\}$, and exact modular degree plus 50-digit `decimal.Decimal` verification of Lemma 3 across $p \in \{2, 3, 5\}$; (iv) exhaustive double-precision correlation enumeration over all $3^{10} = 59,049$ quadratic polynomials over $\mathbb{F}_3$ ($n = 4$) and all $5^4 = 625$ linear polynomials over $\mathbb{F}_5$ ($n = 4$), including negative, wrapped, and boundary angles; (v) non-vacuous extension-field $\mathbb{F}_9$ $\mathrm{MOD}_r$ indicator bias checks ($r \in \{2, 4, 5\}$, $n \in \{18, 72\}$, upper bounds strictly below $(r-1)/r$), 800 randomized non-uniform polynomial checks across $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$, an exhaustive check over all 59,049 quadratic polynomials over $\mathbb{F}_3$ ($n = 4$) on Parity and on a mixed near-/away-grid phase vector in `verify/independent_check.py`, boundary $k = 1, d = 0$ checks, an exact enumeration of the error $p^{-\ell}$ of the randomized $\mathrm{OR}$ polynomial, and a smoke test of the Corollary 4 pipeline on a depth-2 $\mathrm{AC}^0[3]$ circuit (at that size the bound of Corollary 4 exceeds $1/2$, so this part does not test Corollary 4); and (vi) 7 independent negative controls (`--mutate` in `micro_test.py` killing 4/4 mutants and 3 embedded mutation rejections in `stress.py`) showing that relaxing $d < m/p$ to $d = m/p$, dropping $p \nmid w_j$, extending $\cos^n(\delta/2)$ to the away-grid regime, dropping $p \nmid r$, or reducing $K_g$ below $\sqrt{q}$ each produces an explicit counterexample.*

# 3. Proofs

\begin{table}[!t]
\centering
\footnotesize
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}
\caption{Proof dependency map: dependency structure of the proof chain.}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{2.1cm}>{\raggedright\arraybackslash}p{4.8cm}>{\raggedright\arraybackslash}p{6.1cm}>{\raggedright\arraybackslash}p{1.6cm}@{}}
\toprule
\textbf{Statement} & \textbf{Inputs used} & \textbf{Role in proof chain} & \textbf{Section} \\
\midrule
\textbf{Theorem A} & Cited (Frankl 1990; Wilson 1990; Chowdhury \texttt{1511.03623v3} Thm.\ 1.6) & Exact $\operatorname{rank}_{\mathbb{F}_p}(W_{u,t})$ for $u + t \le n$ & Sec.\ 2, 3.2 \\
\textbf{Lemma 1} & Generating function for $(1+T)^{W(x)}$; Lucas's theorem (inline); Fermat's Little Theorem & Exact top-degree part of weighted $p$-adic indicator $Q_b$ & Sec.\ 3.1 \\
\textbf{Lemma 2} & Lemma 1; diagonal conjugation over $\mathbb{F}_p$; Theorem A; telescoping sum & Uniform lower bound $\Pr[Q_b = 1] \ge \frac{1}{m} - \cos^n(\pi/m)$ for $n \ge m - 1$ & Sec.\ 3.2 \\
\textbf{Theorem 1} & Lemma 2; cancellation $\sum_{b=0}^{m-1} e^{2\pi i b/m} = 0$; tensor powering $P^{\oplus t}$ & Exact bound $|\mathbb{E}[\omega_p^P e^{\frac{2\pi i}{m} W(x)}]| \le \cos^n(\pi/m)$ for all $n \ge 1$ & Sec.\ 3.3 \\
\textbf{Lemma 3} & Generating function for $(1+T)^{A(x)+c}$; Lucas's theorem; geometric sum & Non-uniform shifting polynomials $P_c$ ($\deg \le p^{k-2}$) with $|\gamma_{p,k}| \ge \frac{p\sin(\pi/p)}{\pi}$ & Sec.\ 3.4 \\
\textbf{Lemma 4} & Cramer's rule on $2 \times 2$ Vandermonde system; sum-to-product identity & Exact $\ell_1$ interpolation norm $|c_1| + |c_2| = \cos((\Delta - 2\alpha)/4)/\cos(\Delta/4)$ & Sec.\ 3.5 \\
\textbf{Theorem 2} & Theorem 1; Lemma 3; Lemma 4; integral bound $\int_t^{2t} \tan(u)\,du \ge \frac{3}{2}t^2$ & All-prime, all-angle non-uniform upper bound $\prod_j \rho_m(\theta_j)$ and near-grid lower bound & Sec.\ 3.6 \\
\textbf{Corollary 3} & Theorem 2; additive Fourier expansion over $\mathbb{F}_q$; inversion on $\mathbb{Z}/r\mathbb{Z}$ & Extension fields $\mathbb{F}_{p^s}$, bounded output maps $g$, all $\mathrm{MOD}_r$ characters and indicators & Sec.\ 3.7 \\
\textbf{Corollary 4} & Lemma 1(2) for $\mathrm{MOD}_{p^s}$ gates; Razborov--Smolensky $\mathrm{OR}/\mathrm{AND}$; Corollary 3(3) & Explicit $\mathrm{AC}^0[p^s]$ correlation bound against every coprime $\mathrm{MOD}_r$ & Sec.\ 3.8 \\
\bottomrule
\end{tabular}
\end{table}

## 3.1. Proof of Lemma 1

We first recall the three-line proof of Lucas's theorem (Fine 1947): for any integer $N \ge 0$ with base-$p$ expansion $N = \sum_{j \ge 0} N_j p^j$ ($N_j \in \{0, \dots, p-1\}$) and any $r = \sum_{j \ge 0} r_j p^j$ ($r_j \in \{0, \dots, p-1\}$), working in $\mathbb{F}_p[T]$ gives $(1+T)^N = \prod_{j \ge 0} (1+T)^{N_j p^j} = \prod_{j \ge 0} (1 + T^{p^j})^{N_j}$; comparing the coefficient of $T^r$ yields $\binom{N}{r} \equiv \prod_{j \ge 0} \binom{N_j}{r_j} \pmod p$. In particular, $\binom{N}{p^j} \equiv N_j \pmod p$ for every $j \ge 0$, and $\binom{N}{m-1} \equiv \prod_{j=0}^{k-1} \binom{N_j}{p-1} \equiv \mathbf{1}[N \equiv m - 1 \pmod m] \pmod p$.

**Part (1).** Because $x_j \in \{0, 1\}$ and $w_j \ge 1$, the identity $(1 + T)^{w_j x_j} = 1 + ((1+T)^{w_j} - 1) x_j$ holds in $\mathbb{Z}[T]$ for every $x_j \in \{0, 1\}$. Multiplying over $j = 1, \dots, n$ gives
$$\sum_{r \ge 0} \binom{W(x)}{r} T^r = (1 + T)^{W(x)} = \prod_{j=1}^n \Bigl(1 + \bigl((1 + T)^{w_j} - 1\bigr) x_j\Bigr) = \sum_{B \subseteq [n]} \left(\prod_{j \in B} \bigl((1 + T)^{w_j} - 1\bigr)\right) x_B.$$
For each $j \in [n]$, $(1+T)^{w_j} - 1 = w_j T + \sum_{\ell=2}^{w_j} \binom{w_j}{\ell} T^\ell$ has constant term $0$ and linear coefficient $w_j$. Hence $\prod_{j \in B} ((1+T)^{w_j} - 1)$ is divisible by $T^{|B|}$ in $\mathbb{Z}[T]$ and its coefficient of $T^{|B|}$ is $\prod_{j \in B} w_j$. Extracting the coefficient of $T^r$ shows that no subset $B$ with $|B| > r$ contributes, and the subsets with $|B| = r$ contribute exactly $\sum_{|B|=r} (\prod_{j \in B} w_j) x_B$. Reducing modulo $p$ proves Part (1).

**Part (2).** Write $b = \sum_{j=0}^{k-1} b_j p^j$ with $b_j \in \{0, \dots, p-1\}$, and set $N(x) := W(x) + p^{k-1} \widetilde{P}(x) \in \mathbb{Z}_{\ge 0}$. For $0 \le j \le k-2$, adding $p^{k-1}\widetilde{P}(x)$ does not alter the $j$-th base-$p$ digit of $W(x)$, so the $j$-th base-$p$ digit of $N(x)$ is $F_{p^j}(x) \in \mathbb{F}_p$. For $j = k - 1$, adding $p^{k-1}\widetilde{P}(x)$ shifts the $(k-1)$-th base-$p$ digit modulo $p$ by $P(x)$ (any carry affects only digits $k$ and higher), so the $(k-1)$-th base-$p$ digit of $N(x)$ is $F_{p^{k-1}}(x) + P(x) \in \mathbb{F}_p$. By Fermat's Little Theorem, $\mathbf{1}[u = 0] = 1 - u^{p-1}$ on $\mathbb{F}_p$, and therefore for every $x \in \{0, 1\}^n$,
$$Q_b(x) = \left(\prod_{j=0}^{k-2} \Bigl(1 - \bigl(F_{p^j}(x) - b_j\bigr)^{p-1}\Bigr)\right) \cdot \Bigl(1 - \bigl(F_{p^{k-1}}(x) + P(x) - b_{k-1}\bigr)^{p-1}\Bigr) \quad \text{in } \mathbb{F}_p,$$
with the empty product equal to $1$ when $k = 1$.

In the quotient ring $\mathbb{F}_p[x_1, \dots, x_n]/(x_1^2 - x_1, \dots, x_n^2 - x_n)$, reducing $x_i^2 \mapsto x_i$ never increases the total degree of a monomial, so $\deg(f g) \le \deg(f) + \deg(g)$ for all multilinear polynomials $f, g$. By Part (1), $\deg(F_{p^j}) \le p^j$. For each $0 \le j \le k-2$, expanding $(F_{p^j} - b_j)^{p-1} = F_{p^j}^{p-1} + \sum_{t=1}^{p-1} \binom{p-1}{t} (-b_j)^t F_{p^j}^{p-1-t}$ shows that
$$1 - (F_{p^j} - b_j)^{p-1} \equiv -F_{p^j}^{p-1} \pmod{\mathcal{P}_{< (p-1)p^j}},$$
where $\mathcal{P}_{< t}$ denotes the space of multilinear polynomials of degree strictly less than $t$. For the final factor $j = k - 1$, since $\deg(P) < p^{k-1}$ and $b_{k-1}$ is constant, we have $\deg(P - b_{k-1}) \le p^{k-1} - 1$ (this holds for $k = 1$ as well, where $\deg(P) \le 0$ implies $\deg(P - b_0) \le 0 = p^0 - 1$). Thus every term $F_{p^{k-1}}^{p-1-t} (P - b_{k-1})^t$ with $t \ge 1$ has degree at most $(p-1-t)p^{k-1} + t(p^{k-1} - 1) = (p-1)p^{k-1} - t < (p-1)p^{k-1}$, so
$$1 - (F_{p^{k-1}} + P - b_{k-1})^{p-1} \equiv -F_{p^{k-1}}^{p-1} \pmod{\mathcal{P}_{< (p-1)p^{k-1}}}.$$
Multiplying the $k$ factors and summing their degree bounds $\sum_{j=0}^{k-1} (p-1)p^j = p^k - 1 = m - 1$, we conclude that $\deg(Q_b) \le m - 1$ and that $Q_b - Q_{m-1}^{(P \equiv 0)} \in \mathcal{P}_{< m-1}$, where $Q_{m-1}^{(P \equiv 0)}(x) := \mathbf{1}[W(x) \equiv m - 1 \pmod m]$. By Lucas's theorem above, $Q_{m-1}^{(P \equiv 0)}(x) = \binom{W(x)}{m-1} \bmod p = F_{m-1}(x)$ identically on $\{0, 1\}^n$. Applying Part (1) at $r = m - 1$ gives $\mathrm{top}_{m-1}(Q_b) = \mathrm{top}_{m-1}(F_{m-1}) = \sum_{|B|=m-1} (\prod_{j \in B} w_j) x_B \pmod p$. $\square$

## 3.2. Proof of Lemma 2

Set $d_0 := m - 1$ and $N_0 := n - d_0 \ge 0$, so $a = \lfloor N_0 / 2 \rfloor$. Let $V := \operatorname{span}_{\mathbb{F}_p}\{x_A Q_b : A \subseteq [n], \, |A| \le N_0\} \subseteq \mathbb{F}_p^{\{0,1\}^n}$. Every function in $V$ vanishes outside $\operatorname{supp}(Q_b) := \{x \in \{0, 1\}^n : Q_b(x) = 1\}$, so
$$|\operatorname{supp}(Q_b)| \ge \dim_{\mathbb{F}_p}(V).$$
Filter $V$ by $V_s := \operatorname{span}_{\mathbb{F}_p}\{x_A Q_b : |A| \le s\}$ for $0 \le s \le N_0$ (with $V_{-1} := \{0\}$). By Lemma 1(2), $\deg(Q_b) \le d_0$, so $V_s \subseteq \mathcal{P}_{\le s + d_0}$ and $V_{s-1} \subseteq \mathcal{P}_{\le s + d_0 - 1}$, where $\mathcal{P}_{\le t}$ is the space of multilinear polynomials over $\mathbb{F}_p$ of degree at most $t$. Letting $\pi_{s+d_0} : \mathcal{P}_{\le s + d_0} \to \mathcal{P}_{\le s + d_0}/\mathcal{P}_{\le s + d_0 - 1} \cong \mathbb{F}_p^{\binom{[n]}{s+d_0}}$ be the projection onto homogeneous degree-$(s + d_0)$ coefficients, we have $V_{s-1} \subseteq \ker(\pi_{s+d_0})$, and hence
$$\dim_{\mathbb{F}_p}(V_s) - \dim_{\mathbb{F}_p}(V_{s-1}) = \dim_{\mathbb{F}_p}(V_s / V_{s-1}) \ge \dim_{\mathbb{F}_p}\bigl(\pi_{s+d_0}(V_s)\bigr).$$
Summing over $s = 0, \dots, N_0$ yields $\dim_{\mathbb{F}_p}(V) \ge \sum_{s=0}^{N_0} \dim_{\mathbb{F}_p}(\pi_{s+d_0}(V_s))$.

For any $A \subseteq [n]$ with $|A| = s$, multiplying $x_A$ by $Q_b$ (using $x_i^2 = x_i$) produces a monomial of degree $s + d_0$ only from degree-$d_0$ monomials $x_B$ of $Q_b$ with $B \cap A = \emptyset$. By Lemma 1(2), the coefficient of $x_T$ ($|T| = s + d_0$) in $x_A Q_b$ is
$$\bigl(W^{(w)}_{s, s+d_0}\bigr)_{A, T} = \begin{cases} \prod_{j \in T \setminus A} w_j \pmod p, & \text{if } A \subseteq T, \\ 0, & \text{otherwise.} \end{cases}$$
Since $p \nmid w_j$ for all $j \in [n]$, each $w_j$ is invertible in $\mathbb{F}_p^\times$. Whenever $A \subseteq T$, we factor $\prod_{j \in T \setminus A} w_j = (\prod_{i \in A} w_i^{-1}) \cdot 1 \cdot (\prod_{j \in T} w_j)$ in $\mathbb{F}_p$. Thus
$$W^{(w)}_{s, s+d_0} = D_{\mathrm{row}} \, W_{s, s+d_0} \, D_{\mathrm{col}},$$
where $D_{\mathrm{row}} = \operatorname{diag}(\prod_{i \in A} w_i^{-1})_{|A|=s}$ and $D_{\mathrm{col}} = \operatorname{diag}(\prod_{j \in T} w_j)_{|T|=s+d_0}$ are invertible diagonal matrices over $\mathbb{F}_p$. Consequently,
$$\dim_{\mathbb{F}_p}\bigl(\pi_{s+d_0}(V_s)\bigr) = \operatorname{rank}_{\mathbb{F}_p}\!\left(W^{(w)}_{s, s+d_0}\right) = \operatorname{rank}_{\mathbb{F}_p}\!\left(W_{s, s+d_0}\right).$$

To evaluate $\operatorname{rank}_{\mathbb{F}_p}(W_{s, s+d_0})$, we apply Theorem A (Frankl 1990; Wilson 1990; stated for every prime $p$ as Theorem 1.6 of Chowdhury `arXiv:1511.03623v3`, Section 1.1, and for $p = 2$ as Theorem 10 of Hosseini and Viola `arXiv:2612.35411v1`). For every $0 \le u \le a = \lfloor (n - d_0)/2 \rfloor$, we have $u + (u + d_0) = 2u + d_0 \le n$, so Theorem A applies to $t = u + d_0$. Here $\binom{t-i}{u-i} = \binom{u - i + m - 1}{m - 1}$. By Lucas's theorem (Section 3.1), since $m - 1 = p^k - 1$ has all $k$ base-$p$ digits equal to $p - 1$, $p \nmid \binom{u - i + m - 1}{m - 1}$ holds if and only if $u - i + m - 1 \equiv m - 1 \pmod m$, that is, $i \equiv u \pmod m$. Define $T(u) := \sum_{0 \le j \le u, \, j \equiv u \pmod m} \binom{n}{j}$ for $u \ge 0$ and $T(-1) := 0$. Setting $j = i - 1$ in the negative terms gives, for every $0 \le u \le a$,
$$R(u) := \operatorname{rank}_{\mathbb{F}_p}(W_{u, u+d_0}) = \sum_{\substack{0 \le i \le u \\ i \equiv u \pmod m}} \binom{n}{i} - \sum_{\substack{1 \le i \le u \\ i \equiv u \pmod m}} \binom{n}{i-1} = T(u) - T(u - 1).$$
For $a < s \le N_0$, taking complements $A \mapsto [n] \setminus T$ and $T \mapsto [n] \setminus A$ shows that $W_{s, s+d_0}$ is permutation-equivalent to the transpose of $W_{s', s'+d_0}$, where $s' := N_0 - s \in \{0, \dots, N_0 - a - 1\}$. Note that $s' \le a$, so $2s' + d_0 \le n$ and $\operatorname{rank}_{\mathbb{F}_p}(W_{s, s+d_0}) = R(N_0 - s)$.

Summing over $s = 0, \dots, N_0$ and telescoping $R(u) = T(u) - T(u-1)$:

- **Case 1 ($N_0 = 2a$, so $n = 2a + m - 1$).** As $s$ runs from $a+1$ to $2a$, $N_0 - s$ runs from $a - 1$ down to $0$, so
  $$\sum_{s=0}^{2a} \operatorname{rank}_{\mathbb{F}_p}(W_{s, s+d_0}) = \sum_{u=0}^a R(u) + \sum_{u=0}^{a-1} R(u) = T(a) + T(a - 1).$$
  Substituting $j' = n - j$ in $T(a - 1)$ maps $\{0 \le j \le a - 1 : j \equiv a - 1 \pmod m\}$ bijectively onto $\{a + m \le j' \le n : j' \equiv a \pmod m\}$ (since $n - (a - 1) = a + m$). Because no integer $j'$ with $a < j' < a + m$ satisfies $j' \equiv a \pmod m$, using $\binom{n}{j} = \binom{n}{n-j}$ gives $T(a) + T(a - 1) = \sum_{0 \le j \le n, \, j \equiv a \pmod m} \binom{n}{j}$.
- **Case 2 ($N_0 = 2a + 1$, so $n = 2a + m$).** As $s$ runs from $a+1$ to $2a+1$, $N_0 - s$ runs from $a$ down to $0$, so
  $$\sum_{s=0}^{2a+1} \operatorname{rank}_{\mathbb{F}_p}(W_{s, s+d_0}) = 2 \sum_{u=0}^a R(u) = 2 T(a).$$
  Substituting $j' = n - j$ in the second copy of $T(a)$ maps $\{0 \le j \le a : j \equiv a \pmod m\}$ bijectively onto $\{a + m \le j' \le n : j' \equiv a \pmod m\}$ (since $n - a = a + m$), again yielding $2 T(a) = \sum_{0 \le j \le n, \, j \equiv a \pmod m} \binom{n}{j}$.

Dividing by $2^n$ gives $\Pr[Q_b(x) = 1] \ge \Pr[|x| \equiv a \pmod m]$. Finally, discrete Fourier inversion on $\mathbb{Z}/m\mathbb{Z}$ gives
$$\Pr_{x \in \{0,1\}^n}\bigl[|x| \equiv a \pmod m\bigr] = \frac{1}{m} + \frac{1}{m} \sum_{j=1}^{m-1} e^{-2\pi i j a / m} \left(\frac{1 + e^{2\pi i j/m}}{2}\right)^n.$$
Since $\bigl|\frac{1 + e^{2\pi i j/m}}{2}\bigr| = |\cos(\pi j/m)| \le \cos(\pi/m)$ for all $1 \le j \le m - 1$, the triangle inequality gives $\Pr[|x| \equiv a \pmod m] \ge \frac{1}{m} - \frac{m-1}{m} \cos^n(\pi/m) \ge \frac{1}{m} - \cos^n(\pi/m)$. $\square$

## 3.3. Proof of Theorem 1

Replacing each $w_j$ by its canonical representative in $\{1, \dots, m - 1\}$ (which still satisfies $p \nmid w_j$) leaves $e^{\frac{2\pi i}{m} W(x)}$ unchanged. Set
$$E := \mathbb{E}_{x \in \{0,1\}^n}\!\left[\omega_p^{P(x)} e^{\frac{2\pi i}{m} W(x)}\right] = \mathbb{E}_{x \in \{0,1\}^n}\!\left[e^{\frac{2\pi i}{m}\bigl(W(x) + \frac{m}{p} \widetilde{P}(x)\bigr)}\right] = \sum_{b=0}^{m-1} \mu_b e^{2\pi i b/m},$$
where $\mu_b := \Pr_x[Q_b(x) = 1]$.

Suppose first that $n \ge m - 1$. Put $L_n := \frac{1}{m} - \cos^n(\pi/m)$. By Lemma 2, $\mu_b - L_n \ge 0$ for every $b \in \{0, \dots, m - 1\}$ (regardless of the sign of $L_n$). Because $m \ge 2$, $\sum_{b=0}^{m-1} e^{2\pi i b/m} = 0$, so
$$|E| = \left|\sum_{b=0}^{m-1} (\mu_b - L_n) e^{2\pi i b/m}\right| \le \sum_{b=0}^{m-1} (\mu_b - L_n) = 1 - m L_n = m \cos^n\!\left(\frac{\pi}{m}\right).$$

For arbitrary $n \ge 1$ (including $1 \le n < m - 1$) and any integer $t \ge m - 1$, define $P^{\oplus t} : \{0, 1\}^{tn} \to \mathbb{F}_p$ and $W^{\oplus t} : \{0, 1\}^{tn} \to \mathbb{Z}_{\ge 0}$ on $t$ independent copies $y = (x^{(1)}, \dots, x^{(t)}) \in (\{0, 1\}^n)^t$ by
$$P^{\oplus t}(y) := \sum_{\ell=1}^t P(x^{(\ell)}), \qquad W^{\oplus t}(y) := \sum_{\ell=1}^t W(x^{(\ell)}).$$
Then $tn \ge m - 1$, $\deg(P^{\oplus t}) \le \deg(P) \le d < m/p$, and every weight in $w^{\oplus t}$ is coprime to $p$. By independence of $x^{(1)}, \dots, x^{(t)}$ and the bound just proved,
$$|E|^t = \left|\mathbb{E}_{y \in \{0,1\}^{tn}}\!\left[\omega_p^{P^{\oplus t}(y)} e^{\frac{2\pi i}{m} W^{\oplus t}(y)}\right]\right| \le m \cos^{tn}\!\left(\frac{\pi}{m}\right).$$
Taking $t$-th roots and letting $t \to \infty$ gives $|E| \le \cos^n(\pi/m)$. Finally, for $w = (1, \dots, 1)$ and $P \equiv 0$, $|\mathbb{E}_x[e^{\frac{2\pi i}{m} |x|}]| = |\frac{1 + e^{2\pi i/m}}{2}|^n = \cos^n(\pi/m)$, proving $M_d^{(p)}(n, 2\pi/m) = \cos^n(\pi/m)$. $\square$

## 3.4. Proof of Lemma 3

**Part (1).** Because $a_j \ge 0$ and $c \ge 0$, we have the generating function identity
$$\sum_{r \ge 0} \binom{A(x) + c}{r} T^r = (1 + T)^c \prod_{j=1}^n \Bigl(1 + \bigl((1 + T)^{a_j} - 1\bigr) x_j\Bigr)$$
in $\mathbb{Z}[T]$. Since $(1 + T)^{a_j} - 1$ is divisible by $T$ for every $a_j \ge 0$ (and identically $0$ if $a_j = 0$), extracting the coefficient of $T^{p^{k-2}}$ and reducing modulo $p$ shows that $\deg(P_c) \le p^{k-2}$. When $a_1 = \dots = a_n$, $A(x)$ depends only on $|x|$, so $P_c$ is symmetric.

**Part (2).** Set $q := p^{k-2}$, so $L = p q$. By Lucas's theorem (Section 3.1), $P_c(x) = \binom{A(x)+c}{q} \bmod p$ equals the $(k-2)$-th base-$p$ digit of $A(x) + c$, which depends only on $u := (A(x) + c) \bmod L \in \{0, \dots, L-1\}$. As $c$ runs over $\{0, \dots, L-1\}$, $u$ also runs once over $\{0, \dots, L-1\}$. Writing $u = t q + s$ uniquely with $t \in \{0, \dots, p-1\}$ and $s \in \{0, \dots, q-1\}$, the $(k-2)$-th base-$p$ digit of $u$ is $t$, and $\omega_L^{t q} = e^{2\pi i t q/(p q)} = \omega_p^t$. Therefore,
$$\frac{1}{L} \sum_{c=0}^{L-1} \omega_L^{A(x) + c} \omega_p^{-P_c(x)} = \frac{1}{p q} \sum_{t=0}^{p-1} \sum_{s=0}^{q-1} \omega_L^{t q + s} \omega_p^{-t} = \frac{1}{p q} \sum_{t=0}^{p-1} 1 \cdot \sum_{s=0}^{q-1} \omega_L^s = \frac{1}{q} \sum_{s=0}^{q-1} \omega_L^s.$$
Since $L = p^{k-1} \ge 2$, $\omega_L \ne 1$, and summing the geometric progression gives $\frac{1 - \omega_L^q}{q(1 - \omega_L)} = \frac{1 - e^{2\pi i/p}}{p^{k-2}(1 - e^{2\pi i/p^{k-1}})} = \gamma_{p, k}$. Using $|1 - e^{i\phi}| = 2\sin(\phi/2)$ for $\phi \in (0, 2\pi)$ yields
$$|\gamma_{p, k}| = \frac{\sin(\pi/p)}{p^{k-2} \sin(\pi/p^{k-1})}.$$
At $k = 2$, $p^{k-2} = 1$ and $p^{k-1} = p$, so $|\gamma_{p, 2}| = 1$. For all $k \ge 2$, $\sin(\pi/p^{k-1}) \le \pi/p^{k-1}$, whence $p^{k-2} \sin(\pi/p^{k-1}) \le \pi/p$ and $|\gamma_{p, k}| \ge \frac{p \sin(\pi/p)}{\pi}$. Finally, putting $h(u) := u \cos u - \sin u$ on $[0, \pi/2]$ gives $h(0) = 0$ and $h'(u) = -u \sin u < 0$ on $(0, \pi/2]$, so $\frac{d}{du}(\frac{\sin u}{u}) = \frac{h(u)}{u^2} < 0$ on $(0, \pi/2]$; hence $\frac{\sin u}{u}$ is strictly decreasing on $(0, \pi/2]$, and evaluating at $u = \pi/p \in (0, \pi/2]$ gives $\frac{\sin(\pi/p)}{\pi/p} \ge \frac{\sin(\pi/2)}{\pi/2} = \frac{2}{\pi}$. $\square$

## 3.5. Proof of Lemma 4

The condition $e^{i\phi y} = c_1 e^{i\phi_1 y} + c_2 e^{i\phi_2 y}$ for $y \in \{0, 1\}$ is the $2 \times 2$ linear system
$$\begin{pmatrix} 1 & 1 \\ e^{i\phi_1} & e^{i\phi_2} \end{pmatrix} \begin{pmatrix} c_1 \\ c_2 \end{pmatrix} = \begin{pmatrix} 1 \\ e^{i\phi} \end{pmatrix}.$$
Since $\Delta = \phi_2 - \phi_1 \in (0, 2\pi)$, the determinant $e^{i\phi_2} - e^{i\phi_1}$ is nonzero, and Cramer's rule gives the unique solution
$$c_1 = \frac{e^{i\phi_2} - e^{i\phi}}{e^{i\phi_2} - e^{i\phi_1}}, \qquad c_2 = \frac{e^{i\phi} - e^{i\phi_1}}{e^{i\phi_2} - e^{i\phi_1}}.$$
Because $0 \le \Delta - \alpha \le \Delta < 2\pi$ and $0 \le \alpha \le \Delta < 2\pi$, we have $|e^{iy} - e^{ix}| = 2\sin((y-x)/2) \ge 0$ for each pair, with $\sin(\Delta/2) > 0$. Applying the sum-to-product and double-angle identities gives
$$|c_1| + |c_2| = \frac{\sin\!\left(\frac{\Delta - \alpha}{2}\right) + \sin\!\left(\frac{\alpha}{2}\right)}{\sin\!\left(\frac{\Delta}{2}\right)} = \frac{2\sin\!\left(\frac{\Delta}{4}\right)\cos\!\left(\frac{\Delta - 2\alpha}{4}\right)}{2\sin\!\left(\frac{\Delta}{4}\right)\cos\!\left(\frac{\Delta}{4}\right)} = \frac{\cos\!\left(\frac{\Delta - 2\alpha}{4}\right)}{\cos\!\left(\frac{\Delta}{4}\right)},$$
where $\sin(\Delta/4) > 0$ and $\cos(\Delta/4) > 0$ because $\Delta/4 \in (0, \pi/2)$. $\square$

## 3.6. Proof of Theorem 2

**Upper bound $\prod_{j=1}^n \rho_m(\theta_j)$.** Because $d \ge 1$ and $m = p^k > p d \ge p$, we have $k \ge 2$ and $m \ge 4$ (and $m \ge 9$ whenever $p \ge 3$). For each coordinate $j \in [n]$, write $\theta_j = \frac{2\pi a_j}{L} + \sigma_j \delta_j$ with $a_j \in \mathbb{Z}$, $\sigma_j \in \{+1, -1\}$, and $\delta_j = \delta(\theta_j) \in [0, \pi p/m]$. We select two integers $u_j, v_j$ with $p \nmid u_j$ and $p \nmid v_j$, and put $\phi_{1, j} := 2\pi u_j/m$, $\phi_{2, j} := 2\pi v_j/m$:

- *Near-grid coordinate ($0 \le \delta_j \le 2\pi/m$).* Set $u_j := p a_j - 1$ and $v_j := p a_j + 1$. Then $u_j \equiv -1 \pmod p$ and $v_j \equiv +1 \pmod p$, so $p \nmid u_j$ and $p \nmid v_j$. Moreover $\phi_{1, j} \le \theta_j \le \phi_{2, j}$ with $\Delta_j = \phi_{2, j} - \phi_{1, j} = 4\pi/m \in (0, \pi] \subset (0, 2\pi)$ (as $m \ge 4$) and $\alpha_j = \theta_j - \phi_{1, j} = 2\pi/m + \sigma_j \delta_j \in [0, \Delta_j]$. By Lemma 4, there exist $c_{1, j}, c_{2, j} \in \mathbb{C}$ such that $e^{i\theta_j x_j} = c_{1, j} e^{i\phi_{1, j} x_j} + c_{2, j} e^{i\phi_{2, j} x_j}$ for $x_j \in \{0, 1\}$, and since $\Delta_j - 2\alpha_j = -2\sigma_j \delta_j$ and cosine is even,
  $$(|c_{1, j}| + |c_{2, j}|)\cos\!\left(\frac{\pi}{m}\right) = \frac{\cos(\delta_j/2)}{\cos(\pi/m)}\cos\!\left(\frac{\pi}{m}\right) = \cos\!\left(\frac{\delta_j}{2}\right) = \rho_m(\theta_j).$$

- *Away-grid coordinate ($2\pi/m < \delta_j \le \pi p/m$, nonempty only when $p \ge 3$).* Put $r_j := \lfloor m \delta_j/(2\pi) \rfloor$. Since $1 < m\delta_j/(2\pi) \le p/2$ and $p \ge 3$ is odd, we have $1 \le r_j \le (p-1)/2$ and $2 \le r_j + 1 \le (p+1)/2 \le p - 1$, so both $r_j$ and $r_j + 1$ are coprime to $p$. Set $(u_j, v_j) := (p a_j + r_j, \, p a_j + r_j + 1)$ if $\sigma_j = +1$, and $(u_j, v_j) := (p a_j - r_j - 1, \, p a_j - r_j)$ if $\sigma_j = -1$. In either case $p \nmid u_j$, $p \nmid v_j$, $\phi_{1, j} \le \theta_j \le \phi_{2, j}$, $\Delta_j = 2\pi/m \in (0, 2\pi)$, and $\theta_j - \phi_{1, j}$ equals either $\alpha_j := \delta_j - 2\pi r_j/m \in [0, 2\pi/m)$ (when $\sigma_j = +1$) or $\Delta_j - \alpha_j$ (when $\sigma_j = -1$). Because $\cos((\Delta_j - 2\alpha)/4)$ is invariant under $\alpha \mapsto \Delta_j - \alpha$, Lemma 4 gives $c_{1, j}, c_{2, j} \in \mathbb{C}$ satisfying $e^{i\theta_j x_j} = c_{1, j} e^{i\phi_{1, j} x_j} + c_{2, j} e^{i\phi_{2, j} x_j}$ for $x_j \in \{0, 1\}$ and
  $$(|c_{1, j}| + |c_{2, j}|)\cos\!\left(\frac{\pi}{m}\right) = \frac{\cos\!\left(\frac{\pi}{2m} - \frac{\alpha_j}{2}\right)\cos\!\left(\frac{\pi}{m}\right)}{\cos\!\left(\frac{\pi}{2m}\right)} = \rho_m(\theta_j).$$

Expanding the product across all $n$ coordinates yields, for every $x \in \{0, 1\}^n$,
$$e^{i \sum_{j=1}^n \theta_j x_j} = \prod_{j=1}^n \bigl(c_{1, j} e^{i\phi_{1, j} x_j} + c_{2, j} e^{i\phi_{2, j} x_j}\bigr) = \sum_{\tau \in \{1, 2\}^n} \left(\prod_{j=1}^n c_{\tau_j, j}\right) e^{\frac{2\pi i}{m} \sum_{j=1}^n w_j^{(\tau)} x_j},$$
where $w_j^{(1)} = u_j$ and $w_j^{(2)} = v_j$. Every weight vector $w^{(\tau)}$ satisfies $p \nmid w_j^{(\tau)}$ for all $j \in [n]$, and $\deg(P) \le d < m/p$. Applying the triangle inequality and Theorem 1 to each of the $2^n$ summands gives
$$\left|\mathbb{E}_x\!\left[\omega_p^{P(x)} e^{i \theta \cdot x}\right]\right| \le \sum_{\tau \in \{1, 2\}^n} \left(\prod_{j=1}^n |c_{\tau_j, j}|\right) \cos^n\!\left(\frac{\pi}{m}\right) = \prod_{j=1}^n \Bigl((|c_{1, j}| + |c_{2, j}|)\cos\!\left(\frac{\pi}{m}\right)\Bigr) = \prod_{j=1}^n \rho_m(\theta_j).$$

**Exponential bounds.** For $u \in [0, \pi/2)$, $\frac{d}{du}(\tan u - u) = \tan^2 u \ge 0$ implies $\tan u \ge u$, and integrating $-\tan u \le -u$ yields:

1. On $[0, u]$ ($0 \le u < \pi/2$): $\ln\cos(u) = -\int_0^u \tan(v)\,dv \le -u^2/2$, so $\cos(u) \le e^{-u^2/2}$ (also valid at $u = \pi/2$). For a near-grid coordinate ($\delta_j \le 2\pi/m \le \pi/2$), $\rho_m(\theta_j) = \cos(\delta_j/2) \le \exp(-\delta_j^2/8) \le \exp\bigl(-\frac{1}{8}\min(\delta_j^2, 3\pi^2/m^2)\bigr)$.
2. On $[t, 2t]$ with $t := \pi/(2m)$ ($m \ge 3$, so $2t = \pi/m \le \pi/3 < \pi/2$):
   $$\ln\frac{\cos(\pi/m)}{\cos(\pi/(2m))} = -\int_t^{2t} \tan(v)\,dv \le -\int_t^{2t} v\,dv = -\frac{3}{2} t^2 = -\frac{3\pi^2}{8m^2}.$$
   For an away-grid coordinate ($\delta_j > 2\pi/m$, so $m \ge 9$ and $\delta_j^2 > 4\pi^2/m^2 > 3\pi^2/m^2$), using $\cos(\frac{\pi}{2m} - \frac{\alpha_j}{2}) \le 1$ gives $\rho_m(\theta_j) \le \cos(\pi/m)/\cos(\pi/(2m)) \le \exp(-3\pi^2/(8m^2)) = \exp\bigl(-\frac{1}{8}\min(\delta_j^2, 3\pi^2/m^2)\bigr)$.

Finally, since $\delta_j \le \pi p/m$ and $p \ge 2$, we have both $3\pi^2/m^2 \ge 3\delta_j^2/p^2$ and $\delta_j^2 \ge (3/4)\delta_j^2 \ge 3\delta_j^2/p^2$, so $\min(\delta_j^2, 3\pi^2/m^2) \ge 3\delta_j^2/p^2$, giving $\prod_{j=1}^n \rho_m(\theta_j) \le \exp\bigl(-\frac{3}{8p^2}\sum_{j=1}^n \delta_j^2\bigr)$.

**Part (1) (Near-grid lower bound and $\mathrm{MOD}_{p+1}$).** Write $\theta_j = \frac{2\pi a_j}{L} + \sigma_j \delta_j$ and replace each $a_j$ by $a_j \bmod L \in \{0, \dots, L-1\}$. By Lemma 3, the polynomials $P_c(x) = \binom{\sum a_j x_j + c}{p^{k-2}} \bmod p$ have degree at most $p^{k-2} \le d$ (and are symmetric when $\theta_1 = \dots = \theta_n$), and multiplying Lemma 3(2) by $e^{i \sum_{j=1}^n \sigma_j \delta_j x_j}$ and taking expectations over $x \in \{0, 1\}^n$ gives
$$\gamma_{p, k} \mathbb{E}_x\!\left[e^{i \sum_{j=1}^n \sigma_j \delta_j x_j}\right] = \frac{1}{L} \sum_{c=0}^{L-1} \omega_L^c \, \mathbb{E}_x\!\left[\omega_p^{-P_c(x)} e^{i \theta \cdot x}\right].$$
Since $\bigl|\mathbb{E}_x[e^{i \sum \sigma_j \delta_j x_j}]\bigr| = \prod_{j=1}^n \cos(\delta_j/2)$, the triangle inequality implies that at least one $c \in \{0, \dots, L-1\}$ satisfies $\bigl|\mathbb{E}_x[\omega_p^{-P_c(x)} e^{i \theta \cdot x}]\bigr| \ge |\gamma_{p, k}| \prod_{j=1}^n \cos(\delta_j/2)$. When $1 \le d < p$, we have $m = p^2$, $k = 2$, and $|\gamma_{p, 2}| = 1$, matching the near-grid upper bound exactly. For $r = p + 1$ and $\theta = 2\pi/(p+1)$, we have $L = p^{k-1} \equiv (-1)^{k-1} \pmod{p+1}$, so $a := (L - (-1)^{k-1})/(p+1)$ is an integer with $|2\pi/(p+1) - 2\pi a/L| = \frac{2\pi}{(p+1)L} = \frac{2\pi p}{(p+1)m} < \frac{2\pi}{m} \le \frac{\pi p}{m}$; hence $\delta(2\pi/(p+1)) = \frac{2\pi p}{(p+1)m} < \frac{2\pi}{m}$ lies in the near-grid regime for every prime $p \ge 2$ and every $d \ge 1$.

**Part (2).** Applying the upper bound with $n = 1$, $\theta_1 = \theta$, and the zero polynomial $P \equiv 0$ (whose degree $-\infty \le d$) gives $|\cos(\theta/2)| = |\mathbb{E}_{x_1 \in \{0,1\}}[e^{i\theta x_1}]| \le \rho_m(\theta)$. $\square$

## 3.7. Proof of Corollary 3

**Part (1).** Expand $g : \mathbb{F}_q \to \mathbb{C}$ in the additive character basis of $(\mathbb{F}_q, +)$:
$$g(y) = \sum_{\alpha \in \mathbb{F}_q} \widehat{g}(\alpha) \, \omega_p^{\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(\alpha y)}, \qquad \widehat{g}(\alpha) = \frac{1}{q} \sum_{y \in \mathbb{F}_q} g(y) \, \omega_p^{-\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(\alpha y)}.$$
By Cauchy--Schwarz and Parseval's identity,
$$K_g = \sum_{\alpha \in \mathbb{F}_q} |\widehat{g}(\alpha)| \le \sqrt{q} \left(\sum_{\alpha \in \mathbb{F}_q} |\widehat{g}(\alpha)|^2\right)^{1/2} = \sqrt{q} \left(\frac{1}{q} \sum_{y \in \mathbb{F}_q} |g(y)|^2\right)^{1/2} \le \sqrt{q} \, \|g\|_\infty \le \sqrt{q}.$$
When $g = \mathbf{1}_{y_0}$, $|\widehat{g}(\alpha)| = 1/q$ for every $\alpha \in \mathbb{F}_q$, so $K_g = q \cdot (1/q) = 1$.

Write $P(x) = \sum_{|S| \le d} c_S x_S$ with $c_S \in \mathbb{F}_q$. Because $x_S \in \{0, 1\} \subseteq \mathbb{F}_p$ and $\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p} : \mathbb{F}_q \to \mathbb{F}_p$ is $\mathbb{F}_p$-linear, for every $\alpha \in \mathbb{F}_q$ the function
$$P_\alpha(x) := \operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}\bigl(\alpha P(x)\bigr) = \sum_{|S| \le d} \operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(\alpha c_S) \, x_S$$
is a polynomial $\{0, 1\}^n \to \mathbb{F}_p$ of total degree at most $d$ (for $\alpha = 0$, $P_0 \equiv 0$). Applying the triangle inequality and Theorem 2 to each $\alpha \in \mathbb{F}_q$ gives
$$\left|\mathbb{E}_x\bigl[g(P(x)) e^{i \theta \cdot x}\bigr]\right| \le \sum_{\alpha \in \mathbb{F}_q} |\widehat{g}(\alpha)| \cdot \left|\mathbb{E}_x\bigl[\omega_p^{P_\alpha(x)} e^{i \theta \cdot x}\bigr]\right| \le K_g \prod_{j=1}^n \rho_m(\theta_j).$$

**Part (2).** Let $r \ge 2$ not be a power of $p$. Then $r$ has a prime factor distinct from $p$, so $r \nmid L = p^{k-1}$. Hence for every integer $a \in \mathbb{Z}$, $|L - a r| \ge 1$, giving
$$\delta\!\left(\frac{2\pi}{r}\right) = \min_{a \in \mathbb{Z}} \frac{2\pi |L - a r|}{r L} \ge \frac{2\pi}{r L} = \frac{2\pi p}{r m}.$$
Therefore $\frac{1}{8} \min\bigl(\delta(2\pi/r)^2, 3\pi^2/m^2\bigr) \ge \frac{\pi^2 \min(4p^2/r^2, 3)}{8 m^2}$, and Part (1) together with Theorem 2 yields Part (2).

**Part (3).** Let $r \ge 2$ satisfy $\gcd(r, p) = 1$, and fix $a \in \{0, \dots, r-1\}$. By discrete Fourier inversion on $\mathbb{Z}/r\mathbb{Z}$,
$$\mathbf{1}\bigl[|x| \equiv a \pmod r\bigr] - \frac{1}{r} = \frac{1}{r} \sum_{t=1}^{r-1} e^{-2\pi i t a / r} e^{2\pi i t |x| / r}.$$
For every $t \in \{1, \dots, r-1\}$, since $\gcd(r, L) = 1$ and $r \nmid t$, we have $r \nmid t L$, so $|t L - a' r| \ge 1$ for all $a' \in \mathbb{Z}$. Hence $\delta(2\pi t/r) \ge \frac{2\pi}{r L} = \frac{2\pi p}{r m}$ for each $t \in \{1, \dots, r-1\}$. Applying the triangle inequality and Part (1) to each of the $r - 1$ frequencies yields Part (3). $\square$

## 3.8. Proof of Corollary 4

Fix an integer $\ell \ge 1$. We construct a random polynomial $P : \{0, 1\}^n \to \mathbb{F}_p$ approximating $C$ following Razborov (1987) and Smolensky (1987):

- Replace every $\mathrm{NOT}$ gate $\neg y$ by $1 - y$ (degree $1$, error $0$).
- Replace every $\mathrm{MOD}_{p^s}$ gate $\mathbf{1}[\sum_{i=1}^M y_i \not\equiv 0 \pmod{p^s}]$ by $1 - Q_0(y)$, where $Q_0(y) = \mathbf{1}[\sum_{i=1}^M y_i \equiv 0 \pmod{p^s}]$ is represented exactly by a polynomial of degree at most $p^s - 1$ over $\mathbb{F}_p$ by Lemma 1(2) (applied with $m = p^s$, $w = (1, \dots, 1)$, $P \equiv 0$, $b = 0$) and has error $0$. For fan-in $M = 0$, the empty sum is $0$, so $\mathrm{MOD}_{p^s}$ is the constant $0$ (degree $-\infty \le p^s - 1$), and $\mathrm{OR}$/$\mathrm{AND}$ are the constants $0$/$1$ with error $0$.
- Replace each $\mathrm{OR}$ gate $\bigvee_{i=1}^M y_i$ ($M \ge 1$) independently by the randomized polynomial
  $$R_{\mathrm{OR}}(y) := 1 - \prod_{t=1}^{\ell} \left(1 - \left(\sum_{i=1}^M v_i^{(t)} y_i\right)^{p-1}\right),$$
  where $v^{(1)}, \dots, v^{(\ell)} \in \mathbb{F}_p^M$ are drawn independently and uniformly. Then $\deg(R_{\mathrm{OR}}) \le (p - 1)\ell$, $R_{\mathrm{OR}}(0^M) = 0$ identically, and for every nonzero $y \in \{0, 1\}^M \setminus \{0^M\}$ (picking $i^*$ with $y_{i^*} = 1$ and conditioning on $v_i^{(t)}$ for $i \ne i^*$), each linear form vanishes with probability $1/p$, so $\Pr[R_{\mathrm{OR}}(y) \ne 1] = p^{-\ell}$. Replace each $\mathrm{AND}$ gate $\bigwedge_{i=1}^M y_i$ by $1 - R_{\mathrm{OR}}(1 - y_1, \dots, 1 - y_M)$, which has the same degree bound $(p - 1)\ell$ and pointwise error at most $p^{-\ell}$.

Because $s \ge 1$ and $\ell \ge 1$, every gate replacement has degree at most $\max(p^s - 1, (p - 1)\ell) \le (p^s - 1)\ell$. Composing bottom-up over the $\Delta$ layers produces a random polynomial $P : \{0, 1\}^n \to \mathbb{F}_p$ of total degree at most $d := ((p^s - 1)\ell)^\Delta \ge 1$. For any fixed input $x \in \{0, 1\}^n$, let $E_g(x)$ be the event that the polynomial at gate $g$ disagrees with gate $g$'s Boolean value when fed the true Boolean values of its children. By induction on layer depth, if no $E_g(x)$ occurs then $P(x) = C(x)$; hence by the union bound over all at most $S$ gates,
$$\Pr_P\bigl[P(x) \ne C(x)\bigr] \le S p^{-\ell} \qquad \text{for every } x \in \{0, 1\}^n.$$

Put $f(x) := \mathbf{1}[|x| \equiv a \pmod r] - 1/r$ (note $|f(x)| \le (r - 1)/r$ for all $x$) and $\widetilde{C}_P(x) := \mathbf{1}[P(x) = 1] \in \{0, 1\}$. Then $|\widetilde{C}_P(x) - C(x)| \le \mathbf{1}[P(x) \ne C(x)]$. Averaging over the random polynomial $P$ and applying Fubini's theorem gives
$$\left|\mathbb{E}_x\bigl[C(x) f(x)\bigr]\right| \le \mathbb{E}_P\left|\mathbb{E}_x\bigl[\widetilde{C}_P(x) f(x)\bigr]\right| + \mathbb{E}_x\!\left[|f(x)| \Pr_P[P(x) \ne C(x)]\right].$$
The second term is at most $\frac{r-1}{r} S p^{-\ell}$. For the first term, let $m = p^k$ be the least power of $p$ strictly greater than $p d$, so $m \le p^2 d = p^2 ((p^s - 1)\ell)^\Delta$. Applying Corollary 3(3) with $q = p$ and $g(y) = \mathbf{1}[y = 1]$ (which has $K_g = 1$) bounds every realization by
$$\left|\mathbb{E}_x\bigl[\widetilde{C}_P(x) f(x)\bigr]\right| \le \frac{r - 1}{r} \exp\!\left(-\frac{\pi^2 \min(4p^2/r^2, \, 3)}{8 m^2} n\right) \le \frac{r - 1}{r} \exp\!\left(-\frac{A n}{\ell^{2\Delta}}\right),$$
establishing the first inequality for every integer $\ell \ge 1$.

Now assume $n \ge (\ln p)/A$, and choose the positive integer
$$\ell := \left\lceil \left(\frac{A n}{\ln p}\right)^{\frac{1}{2\Delta + 1}} \right\rceil.$$
Set $B := (\ln p)^{\frac{2\Delta}{2\Delta+1}} A^{\frac{1}{2\Delta+1}}$, so that $c_0 = 2^{-2\Delta} B$. Because $A n / \ln p \ge 1$, we have $(A n/\ln p)^{1/(2\Delta+1)} \le \ell \le 2 (A n/\ln p)^{1/(2\Delta+1)}$. Therefore:

1. $p^{-\ell} = \exp(-\ell \ln p) \le \exp\bigl(-B n^{\frac{1}{2\Delta+1}}\bigr)$. Since $\Delta \ge 1$, $2^{-2\Delta} \le 1/4$, so for $S \le \exp\bigl(c_0 n^{\frac{1}{2\Delta+1}}\bigr)$ we have $c_0 - B = -(1 - 2^{-2\Delta}) B \le -\frac{3}{4} B \le -3 c_0 \le -c_0$, hence $S p^{-\ell} \le \exp\bigl(-c_0 n^{\frac{1}{2\Delta+1}}\bigr)$.
2. $A n / \ell^{2\Delta} \ge 2^{-2\Delta} A n (A n/\ln p)^{-\frac{2\Delta}{2\Delta+1}} = c_0 n^{\frac{1}{2\Delta+1}}$, hence $\exp(-A n/\ell^{2\Delta}) \le \exp\bigl(-c_0 n^{\frac{1}{2\Delta+1}}\bigr)$.

Adding the two bounds completes the proof. $\square$

# 4. Verification

All computational checks are reproducible from the accompanying archive (`verify/` and `logs/`) using Python 3.9 or later with NumPy (tested with Python 3.9.6 and NumPy 2.0.2) on an Apple M5 Max (single-threaded; `verify/independent_check.py` uses the Python standard library only, while `verify/micro_test.py` and `verify/stress.py` use `numpy`). Every verifier refuses `python3 -O` at startup via an explicit `if not __debug__:` check raising `RuntimeError` so assertions cannot be stripped. From the root of an extracted archive, run:

```bash
shasum -a 256 -c SHA256SUMS
python3 verify/micro_test.py
python3 verify/micro_test.py --base
python3 verify/micro_test.py --mutate
python3 verify/independent_check.py
python3 verify/stress.py
python3 -O verify/micro_test.py
```

Each script runs in under 1 second; exact outputs and timings from a fresh extraction are recorded in `logs/`.

- **Primary verifier (`verify/micro_test.py`):**
  - Default mode checks: (i) exact integer Gaussian elimination over $\mathbb{F}_p$ verifying Theorem A for all $p \in \{2, 3, 5\}$, $n \in \{4, 5, 6, 7\}$, $0 \le s \le t \le n - s$, and weighted diagonal conjugation for $(p, m, n) \in \{(3, 9, 9), (5, 5, 6)\}$; (ii) exact integer Mobius-transform degree-$(m-1)$ coefficients and integer support counts of $Q_b$ for $(p, m, n, d) \in \{(2, 4, 8, 1), (3, 9, 10, 2), (3, 9, 11, 2), (5, 5, 7, 0)\}$; (iii) 50-digit `decimal.Decimal` checks of Lemma 4 and all Theorem 2 inequalities across $p \in \{2, 3, 5, 7, 11\}$ and $k \in \{2, 3\}$; (iv) exact modular degree $\le p^{k-2}$ and 50-digit `decimal.Decimal` verification of Lemma 3 for $(p, k, n) \in \{(2, 3, 6), (3, 2, 5), (3, 3, 6), (5, 2, 4)\}$; (v) double-precision (`numpy`) exhaustive correlation maxima over all $3^{10} = 59,049$ quadratic polynomials over $\mathbb{F}_3$ ($n = 4$) and all $5^4 = 625$ linear polynomials over $\mathbb{F}_5$ ($n = 4$), plus exact integer $\mathrm{MOD}_{p^s}$ gate degrees $p^s - 1$ for $(p, s) \in \{(2, 2), (3, 2), (5, 1)\}$.
  - Base-case control (`--base`, double-precision sanity check against exact values): reproduces Hosseini--Viola's exact value $\cos^4(\pi/8) \approx 0.728553$ ($p = 2, d = 2, n = 4$) and the exhaustive quadratic Parity maximum $3/4 = 0.750000 < 0.828967 = (\cos(\pi/9)/\cos(\pi/18))^4$ ($p = 3, d = 2, n = 4$, Parity).
  - Negative controls (`--mutate`, exits 1): kills 4 independent mutated statements: `M1` ($d = m/p$ yields empty support $0 < 2$ at $p = 3, m = 9, n = 9$, exact integer), `M2` ($p \mid w_0$ reduces inclusion-matrix rank of $W^{(w)}_{1, 8}$ from $9$ to $2$, exact integer), `M3` (applying $\cos^4(\pi/6) = 0.5625$ inside the away-grid regime is violated by $P(x) = x_0 + x_1 + x_2 + x_3 + x_0 x_3 + x_1 x_2 \bmod 3$ with correlation $0.7500$), and `M4` (applying $\cos^4(\pi/9) \approx 0.7797$ at $\theta = 2\pi/3$ with $3 \mid 3$ is violated by $P(x) = -|x| \bmod 3$ with correlation $1.0000$).
- **Independent verifier (`verify/independent_check.py`, stdlib only):** Shares no code with `micro_test.py`. Recomputes: (i) full $2^n \times 2^n$ evaluation-space $\mathbb{F}_p$-span dimensions of $\{x_A Q_b\}$ via exact incremental sparse column-echelon elimination for $(p, m, n, d) \in \{(5, 5, 6, 0), (5, 5, 7, 0), (3, 9, 9, 2)\}$ (verifying Lemma 2 directly without the graded leading-term step); (ii) exact `fractions.Fraction` certified interval arithmetic (zero floating point) for $\cos(\pi/m)/\cos(\pi/(2m)) \le \exp(-3\pi^2/(8m^2))$ and $\cos(\pi/m) \le \exp(-\pi^2/(2m^2))$ across $m \in \{3, 4, 5, 7, 8, 9, 11, 16, 25, 27, 49, 81, 121\}$; and (iii) double-precision exhaustive checks over all 59,049 quadratic polynomials over $\mathbb{F}_3$ ($n = 4$) on Parity (maximum $0.75 \le \rho_9(\pi)^4$; the check asserts that the near-grid formula $\cos^4(\pi/6) = 0.5625$ would be violated, so replacing the away-grid envelope by $\cos(\delta/2)$ makes it fail) and on a mixed near-/away-grid non-uniform phase vector, strictly non-vacuous extension-field $\mathbb{F}_9$ $\mathrm{MOD}_r$ indicator biases ($r \in \{2, 4, 5\}$ at $n = 18$ with $K_g = 1$ and $n = 72$ with $K_g \le 3$, asserting upper bounds strictly below $(r-1)/r$), and point-indicator identities $K_g = 1$ over $\mathbb{F}_p$.
- **Adversarial stress suite (`verify/stress.py`):** Double-precision and exact stress tests covering: 800 random polynomials with random non-uniform phases across $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$; higher-power symmetric lower and upper bounds at $(p, m, n) = (3, 27, 14)$ and $(5, 25, 12)$; analytic inequalities across $p \in \{2, 3, 5, 7, 11, 13, 17\}$, $k \in \{2, 3, 4\}$, $r \in \{2, \dots, 12\}$; exact Razborov--Smolensky randomized $\mathrm{OR}$-gate error $p^{-\ell}$ for $p \in \{2, 3, 5\}$ (enumerating every tuple of coefficient vectors); independent exhaustive recomputation of headline $\mathbb{F}_3$ ($n = 4$) Parity and $\mathrm{MOD}_4$ maxima plus negative/wrapped/boundary phase vectors, boundary $k = 1, d = 0$ checks, a smoke test of the Corollary 4 pipeline on a depth-2 $\mathrm{AC}^0[3]$ circuit ($n = 8, S = 3, \ell = 2$; not a test of Corollary 4, whose bound exceeds $1/2$ at this size), and 3 embedded mutation rejections (including a bent $\mathbb{F}_9$ map with $K_g = 3$).
- **What the code does and does not check:** The scripts verify finite instances (in exact integer/rational arithmetic, 50-digit `Decimal`, or double-precision sanity checks as labelled above) and negative controls; they do not formally check the general infinite-$n$, infinite-$p$ proof, which is a prose proof on paper.

# 5. Scope and limits

- **Paper proof status and peer review:** All general statements (Lemmas 1--4, Theorems 1--2, Corollaries 3--4) are proved on paper and supported by finite computational verifiers; they have been checked by AI referees and the author, not by human peer review, and they are not formalized in a proof assistant.
- **Unread classical sources:** Hosseini and Viola (`arXiv:2612.35411v1`, 21 December 2026), Chattopadhyay, Hatami, Lee, Lovett, Tal, and Viola (`arXiv:2609.28839v2`, 11 October 2026), and Chowdhury (`arXiv:1511.03623v3`, 6 November 2016) were read directly in full from their arXiv sources, including the sections of arXiv:2612.35411v1 that are commented out in \texttt{main.tex}; for Ivanov, Pavlovic, and Viola we read the arXiv version 2311.09370v1 (abstract and introduction), and for Green, Kreymer, and Viola the abstract of the authors' preprint. The classical journal and conference articles of Wilson (1990), Frankl (1990), Linial and Rothschild (1981), Fine (1947), Razborov (1987), Smolensky (1987), Green (2004), Bourgain (2005), Green, Roy, and Straubing (2005), Chattopadhyay (2007), Green, Kreymer, and Viola (2017), Kopparty (2011), and Ivanov, Pavlovic, and Viola (2023, beyond the parts named above) were not read directly in full for this draft; their statements are attributed via cross-checked bibliographic metadata and the directly read arXiv papers (`arXiv:1511.03623v3`, `arXiv:2609.28839v2`, and `arXiv:2612.35411v1`). In particular, Lucas's theorem is proved inline in Section 3.1, the Razborov--Smolensky randomized polynomial construction is proved inline in Section 3.8, and Theorem A (Frankl 1990; Wilson 1990) is read directly as Theorem 1.6 of Chowdhury (`arXiv:1511.03623v3`) and verified computationally on all $p \in \{2, 3, 5\}$, $n \le 7$, $0 \le s \le t \le n - s$.
- **Sharpness in the away-grid regime:** For odd primes $p \ge 3$ and away-grid angles ($2\pi/m < \delta(\theta) \le \pi p/m$), Theorem 2 gives an explicit exponential upper bound $\rho_m(\theta) \le \cos(\pi/m)/\cos(\pi/(2m)) \le \exp(-3\pi^2/(8m^2))$, which is strictly looser than the per-bit base of the exact quadratic Parity maxima at $p = 3, d = 2$ ($0.954189$ vs.\ $(3/4)^{1/4} \approx 0.930605$). The commented-out odd-prime section of the Hosseini–Viola source shows that the Parity correlation is $\exp(-\Theta_p(n/d^2))$ for $1 \le d = o(\sqrt n)$; determining the exact optimal away-grid correlation base for general $(p, d)$ remains open.
- **Large-$p$ dependence:** Because $m$ is chosen as a power of $p$ strictly greater than $p d$, $m$ satisfies $p d < m \le p^2 d$, giving worst-case denominator $m^2 \le p^4 d^2$ (compared to $(p-1)^2 d^2$ in `arXiv:2609.28839v2` Corollary 3.4(3) for the special case of Parity $r = 2$); as computed in Section 1, for Parity with $p \ge 17$ and some degrees their rate is the larger one.
- **Circuit size vs.\ correlation tradeoff for small circuits:** In Corollary 4, using self-contained Razborov--Smolensky approximation yields $\frac{2(r-1)}{r}\exp(-c_0 n^{1/(2\Delta+1)})$ for all sizes $S \le \exp(c_0 n^{1/(2\Delta+1)})$ and $n \ge (\ln p)/A$; we do not include external error-reduction steps that would improve the exponent for polynomial-size circuits $S = \mathrm{poly}(n)$.
- **Code provenance:** All verification and plotting scripts in `verify/` and `paper/figures/` were written for this work (MIT license) and contain no third-party code beyond standard Python libraries (`numpy`, `matplotlib`).

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- Bourgain, J. (2005). Estimation of certain exponential sums arising in complexity theory. *Comptes Rendus Mathématique*, 340(9), 627--631. doi:10.1016/j.crma.2005.03.008
- Chattopadhyay, A. (2007). Discrepancy and the power of bottom fan-in in depth-three circuits. In *Proceedings of the 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007)*, 449--458. doi:10.1109/focs.2007.30
- Chattopadhyay, E., Hatami, P., Lee, C. H., Lovett, S., Tal, A., & Viola, E. (2026). Exponential correlation bounds for polynomials. arXiv:2609.28839v2 (11 October 2026; ECCC TR26-208, revision 1).
- Chowdhury, A. (2016). Inclusion matrices and the MDS conjecture. arXiv:1511.03623v3 (6 November 2016).
- Fine, N. J. (1947). Binomial coefficients modulo a prime. *The American Mathematical Monthly*, 54(10), 589--592. doi:10.2307/2304500
- Frankl, P. (1990). Intersection theorems and mod $p$ rank of inclusion matrices. *Journal of Combinatorial Theory, Series A*, 54(1), 85--94. doi:10.1016/0097-3165(90)90007-J
- Green, F. (2004). The correlation between parity and quadratic polynomials mod 3. *Journal of Computer and System Sciences*, 69(1), 28--44. doi:10.1016/j.jcss.2004.01.003
- Green, F., Kreymer, D., & Viola, E. (2017). Block-symmetric polynomials correlate with parity better than symmetric. *Computational Complexity*, 26(2), 323--364. doi:10.1007/s00037-017-0153-3
- Green, F., Roy, A., & Straubing, H. (2005). Bounds on an exponential sum arising in Boolean circuit complexity. *Comptes Rendus Mathématique*, 341(5), 279--282. doi:10.1016/j.crma.2005.07.011
- Hosseini, K., & Viola, E. (2026). Symmetric polynomials are nearly optimal for modular counting. arXiv:2612.35411v1 (21 December 2026).
- Ivanov, P., Pavlovic, L., & Viola, E. (2023). On correlation bounds against polynomials. In *38th Computational Complexity Conference (CCC 2023)*, LIPIcs 264, 3:1--3:35. doi:10.4230/LIPIcs.CCC.2023.3. Also arXiv:2311.09370v1.
- Kopparty, S. (2011). On the complexity of powering in finite fields. In *Proceedings of the 43rd Annual ACM Symposium on Theory of Computing (STOC 2011)*, 489--498. doi:10.1145/1993636.1993702
- Linial, N., & Rothschild, B. L. (1981). Incidence matrices of subsets---a rank formula. *SIAM Journal on Algebraic Discrete Methods*, 2(3), 333--340. doi:10.1137/0602037
- Razborov, A. A. (1987). Lower bounds on the size of bounded depth circuits over a complete basis with logical addition. *Mathematical Notes*, 41(4), 333--338. doi:10.1007/bf01137685
- Smolensky, R. (1987). Algebraic methods in the theory of lower bounds for Boolean circuit complexity. In *Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC 1987)*, 77--82. doi:10.1145/28395.28404
- Wilson, R. M. (1990). A diagonal form for the incidence matrices of $t$-subsets vs.\ $k$-subsets. *European Journal of Combinatorics*, 11(6), 609--615. doi:10.1016/s0195-6698(13)80046-7
