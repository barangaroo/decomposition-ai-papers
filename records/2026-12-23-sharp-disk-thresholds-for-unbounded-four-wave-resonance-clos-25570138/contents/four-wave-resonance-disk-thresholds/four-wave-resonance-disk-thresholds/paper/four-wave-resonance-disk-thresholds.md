# Abstract {.unnumbered}

A periodic square tank of water carries waves whose wavevectors form the integer lattice $\mathbb Z^2$. Start with every mode in the disk $0<|k|\le s$ and repeatedly add the fourth mode of any exactly resonant four-wave interaction whose other three modes are present. We prove that for deep-water gravity waves this closure is finite for $s<64\sqrt2$ and unbounded for $s\ge64\sqrt2$. If one also requires the resonant quartic coefficient of the water-wave Hamiltonian to be nonzero, the sharp threshold is $s=400\sqrt5$. Just below the two thresholds the closures contain exactly 27,288 and 2,519,652 modes. Both proofs combine a fourth-root arithmetic reduction, exact finite searches checked by two independent programs, and a replication argument for the unbounded case. Related unconditional results concern thin annuli far from the origin, where the least reached radius is $1$ or $36$; forced and randomly forced dynamics of the exact quartic resonant system; the exponential rate $2h$, in the initial radius, of the frequency tolerance needed for unbounded closure at finite depth $h$; and the splitting of the radii into finite classes for mixed gravity–capillary waves in deep water (Theorem M). A second group of results is **conditional**. Statements about all frequency relations at every positive finite depth, uniform class bounds for mixed gravity–capillary waves (Theorem U and the algebraic irrational case of Theorem R) and statements about constant-vorticity currents assume three unrefereed OpenAI preprints (dated 9 and 11 December 2026, added to github.com/openai/math on 12 December 2026): Schanuel's conjecture (Theorem 1.1 there), a moving-binary-form $abc$ inequality over number fields (Theorem B there) and an effective truncated Vojta inequality (Theorem A there). Each conditional statement names the inputs it uses. The paper is not peer reviewed.

# Introduction {#sec-intro}

How far can a small patch of waves in a periodic tank spread through interactions that match momentum and frequency exactly? On the lattice $\mathbb Z^2$ of wavevectors, with deep-water gravity dispersion $\omega_k=\sqrt{|k|}$, a four-wave interaction $a+b=c+d$, $\omega_a+\omega_b=\omega_c+\omega_d$ can switch on its fourth mode once the other three are active. Starting from a disk of initially active modes and iterating gives a kinematic model of the energy cascade. Zhang and Pan [[ZP22](#ref-ZP22), [ZP22pre](#ref-ZP22pre)] applied this kinematic method, which Lvov, Nazarenko and Pokorni [[LNP06](#ref-LNP06)] had used for gravity waves on the Fourier square $[-64,64]^2$ (their Figure 1, which shows quasi-resonant generations of modes; [[ZP22pre](#ref-ZP22pre)], p. 2, calls this $R=64$), in a finite domain of radius $2500$. Treating changes of direction through a lower and an upper approximation, they reported a sharp transition between a frozen state and a cascade reaching the boundary for initial radii between $60$ and $110$ ([[ZP22pre](#ref-ZP22pre)], Figure 2 and its discussion). Kartashova, Nazarenko and Rudenko [[KNR08](#ref-KNR08)] had described the decomposition of exact resonances in a finite basin into classes, the distinction between angle and scale resonances, and tridents.

This paper treats the unbounded lattice, enforces the actual wavevector condition at every step, and determines the threshold exactly (Theorem D, Section [3](#sec-deep)). Rule G admits every exact quartet. Rule H also requires the resonant quartic coefficient of the irrotational pure-gravity Hamiltonian, after the cubic change of variables, to be nonzero. Figure 1 shows the two thresholds and the largest radii reached below them. The value $64\sqrt2\approx90.5$ for rule G lies inside the interval reported by Zhang and Pan. This is consistent with their observation but does not confirm it: their criterion is reaching the boundary of a box of radius 2500 under bracketing rules, a different quantity, and a finite box cannot locate a threshold on the unbounded lattice.

\begin{center}
\begin{tikzpicture}[x=2.3cm,y=1cm,font=\small]
\draw[->] (0,0) -- (5.25,0) node[right] {$\log_{10}$ radius};
\foreach \t/\l in {0/1,1/10,2/100,3/1000,4/10^4,5/10^5} {\draw (\t,0.08)--(\t,-0.08) node[below] {$\l$};}
% rule G
\node[anchor=east] at (-0.05,1.6) {Rule G};
\fill[black!12] (0,1.35) rectangle (1.9567,1.85);
\draw[thick] (1.9567,1.2) -- (1.9567,2.0);
\node[above] at (1.9567,2.0) {$s_*=64\sqrt2\approx90.5$};
\draw[dashed] (1.9567,1.6) -- (3.817,1.6);
\fill (3.817,1.6) circle (2pt) node[above right] {$6561$};
\draw[|-|] (1.7782,1.05) -- (2.0414,1.05);
\node[below] at (1.91,1.02) {\footnotesize $[60,110]$ in [ZP]};
% rule H
\node[anchor=east] at (-0.05,3.6) {Rule H};
\fill[black!12] (0,3.35) rectangle (2.9515,3.85);
\draw[thick] (2.9515,3.2) -- (2.9515,4.0);
\node[above] at (2.9515,4.0) {$s_*=400\sqrt5\approx894.4$};
\draw[dashed] (2.9515,3.6) -- (4.668,3.6);
\fill (4.668,3.6) circle (2pt) node[above right] {$5776\sqrt{65}\approx46568$};
\end{tikzpicture}
\end{center}

**Figure 1.** The two disk thresholds of Theorem D on a logarithmic radius axis (exact values; schematic layout). A grey bar is the range of initial disk radii $s<s_*$ whose closure is finite; the dot marks the largest radius in the closure of the open disk $0<|k|<s_*$, which contains every such closure. For $s\ge s_*$ the closure is unbounded. The bracket marks the interval of initial radii in which Zhang and Pan [[ZP22pre](#ref-ZP22pre)] observed the transition in a domain of radius 2500; that finite-box criterion measures a different quantity, so the overlap is consistency, not confirmation.

**Table 1.** This paper's main kinematic results against earlier work on exact four-wave resonances of gravity waves on a periodic lattice.

| Source | Setting | Statement |
|----------------|--------------------|--------------------|
| Kartashova, Nazarenko, Rudenko [[KNR08](#ref-KNR08)] | Periodic finite basin, exact resonances | Classes of resonances, angle and scale resonances, tridents |
| Zhang and Pan [[ZP22pre](#ref-ZP22pre)] (kinematic method of [[LNP06](#ref-LNP06)]) | Finite domain of radius 2500; angle transfer bounded below and above | Transition from frozen state to cascade for initial radii in $[60,110]$ (numerical) |
| Theorem D, rule G (this paper) | Unbounded lattice, every exact quartet | Closure finite iff $s<64\sqrt2$; 27,288 modes just below |
| Theorem D, rule H (this paper) | Unbounded lattice, nonzero quartic coefficient | Closure finite iff $s<400\sqrt5$; 2,519,652 modes just below |
| Theorem A (this paper) | Thin annuli far from the origin, cutoff at outer radius | Least reached radius $1$ (G) and $36$ (H) |

**Prior-work search.** We searched arXiv, OpenAlex and Semantic Scholar (including works citing [[ZP22](#ref-ZP22)] and [[KNR08](#ref-KNR08)]), zbMATH Open, a theorem-statement index, Zenodo, GitHub and the web on 23 December 2026, by the names of the models and by the objects in words (exact four-wave resonances of gravity waves on a lattice, resonance clusters, kinematic cascades from an initial disk). Several arXiv queries were rate limited and were repeated through other indexes. We found no earlier determination of either threshold or of the other results below. This is not a claim of priority. The search log is in the archive.

# Statements and their status {#sec-status}

Throughout, $\mathbb Z^2$ (or a general lattice $\mathbb Z^d$ with metric $Q$ where stated) is the set of wavevectors, "closure" means iterated activation, and the models are exact resonant reductions. No statement here concerns an unbounded cascade in one solution of the full free-surface Euler equations. Equation numbers restart in each section; a reference such as (3) of Section 3 names the section when it is not the current one.

The conditional inputs are stated exactly in Section [12](#sec-inputs):

* **S** (Schanuel): OpenAI, *Schanuel's conjecture*, Theorem 1.1 [[OAI-S](#ref-OAI-S)].
* **B** ($abc$ over a fixed number field): a special case of OpenAI, *The abc conjecture*, Theorem B [[OAI-B](#ref-OAI-B)].
* **V** (truncated Vojta inequality for products of marked lines): a special case of OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A [[OAI-V](#ref-OAI-V)].

These are preprints dated 9 December 2026 (Schanuel) and 11 December 2026 (abc, Vojta), added to the repository on 12 December 2026, that, to our knowledge, have not been refereed. We do not verify them.

| Statement | Content | Status | Section |
|--------------|------------------------------|----------------------|-------|
| Theorem D | Sharp disk thresholds $64\sqrt2$ (G) and $400\sqrt5$ (H), deep water | Unconditional; computer-assisted | [3](#sec-deep) |
| Theorem C | Exact controllability of the reached coordinate space | Unconditional | [4](#sec-control) |
| Theorem P | Support of the randomly forced solution equals the H closure | Unconditional | [5](#sec-transfer) |
| Theorem Q | Positive lower limit of time-averaged energy above radius $L$, uniform in the cutoff | Unconditional | [5](#sec-transfer) |
| Theorem A | Least reached radius $1$ (G), $36$ (H) from thin far annuli | Unconditional; computer-assisted | [6](#sec-inverse) |
| Theorem W | Exponential rate $2h$ of the escape tolerance at finite depth | Unconditional; computer-assisted | [7](#sec-width) |
| Theorem J | Threshold stability and density one at small positive tolerance | Unconditional | [7](#sec-width) |
| Theorem I | A uniquely tuned quartet at finite depth with nonzero coupling | Unconditional; computer-assisted | [8](#sec-quartet) |
| Theorem L, rigidity lemma | Uniqueness of the relation among all shell frequencies | **Conditional on S** | [8](#sec-quartet) |
| Theorem F | One finite exceptional set of radii at every finite depth | **Conditional on S and B** | [9](#sec-depth) |
| Theorem M | Finite classes for mixed gravity–capillary deep water | Unconditional | [10](#sec-mixed) |
| Corollary M$'$ | Finite closure at all orders iff $h<\infty$ or $g\sigma>0$ | **Conditional on S and B** (the direction $h<\infty$) | [10](#sec-mixed) |
| Theorem U | Uniform class size and radius growth for mixed waves | **Conditional on V** | [10](#sec-mixed) |
| Theorem R | Rational metric: transcendental, algebraic irrational and rational ratio | Unconditional except the algebraic irrational case, **conditional on V** | [10](#sec-mixed) |
| Theorem V | Shell and direction balance with constant vorticity | **Conditional on B** | [11](#sec-shear) |

The dependencies are as follows. Theorem D uses the fourth-root classification and two finite certificates. Theorem C uses D. Theorems P and Q use D, the phase extraction of C and the triangle estimate of A. Theorem A uses D, a separate finite certificate and a lower bound for linear forms in logarithms. Theorem W uses D, the finite-depth coefficient of Theorem I and the control argument of C. The conditional theorems use only the inputs named in the table together with published results credited where they are used.


# Sharp disk thresholds for the deep-water resonant system {#sec-deep}

This section uses none of the conditional inputs.

## Problem and precise answer

A square tank with periodic boundaries is modeled by nonzero wavevectors $k\in\mathbb Z^2$. Normalize the fundamental wavenumber and gravitational acceleration to one. Write $r=|k|$ for Euclidean length and $\omega_k=\sqrt{|k|}$. Let $D_s=\{k:0<|k|\le s\}$. In a cutoff $D_B$, start with $D_s$ for $B\ge s\ge 1$. Adjoin $d$ whenever $a,b,c$ are present and
$$
 a+b=c+d,\qquad \omega_a+\omega_b=\omega_c+\omega_d.
 \tag{1}
$$
The three input slots may repeat. Iterate to closure. With no cutoff use the union of all finite derivations. Both models respect the eight signed coordinate permutations of the square, called $D_4$ below. The two versions are

* **G** permits every quartet in (1).
* **H** requires in addition a nonzero resonant quartic coefficient of the standard irrotational, pure gravity, deep-water Hamiltonian after removal of cubic terms, as calculated below.

Let $M_B$ be the maximum radius reached in $D_B$.

**Theorem D.** In each row the closure without cutoff is finite for every $s<s_*$ and unbounded for every $s\ge s_*$. In the latter case $M_B/B\to1$ as $B\to\infty$.

| Rule | Critical $s_*$ | Number of vectors in the closure from $0<|k|<s_*$ | Largest radius in that closure |
|---|---:|---:|---:|
| G | $64\sqrt2$ | 27,288 | $6561$ |
| H | $400\sqrt5$ | 2,519,652 | $5776\sqrt{65}$ |

For H this also decides which initial disks are contained in a finite invariant Fourier coordinate subspace of the exact quartic resonant system. A second dynamical interpretation with forcing is proved in [Section 4](#sec-control).

Zhang and Pan [[ZP22pre](#ref-ZP22pre)] study the finite-box question in their introduction and §II, applying the kinematic method used earlier for gravity waves by Lvov, Nazarenko and Pokorni [[LNP06](#ref-LNP06)]. Their published paper [[ZP22](#ref-ZP22)] uses two approximations to angle transfer. Here every angle must have actual parents. Rule G is the direct disk version of their kinematic prescription. Rule H adds a separate condition. Neither the definition of reachability nor the proof identifies support growth with transfer of a prescribed amount of energy by one unforced solution.

**Boundary convention.** If one demands an exact hit at radius $B$ for every large integer $B$, the answer is negative for every fixed disk. For any prime $B>s$, radius $B$ has fourth-power-free part $B^2$ in its squared norm. That class is absent initially and cannot be created. This follows from the next lemma. The limit in Theorem D and literal boundary hits are different statements.

## Arithmetic and symmetry reduction

Every vector has a unique class $q$ and weight $n$ given by $|k|^2=q n^4$, with $q$ fourth-power-free and $n>0$. Then $\omega_k=n q^{1/4}$. Distinct fourth-power-free integers give linearly independent fourth roots over $\mathbb Q$. Indeed, in a common splitting field over $\mathbb Q(i)$ the radicals are eigenvectors for the Galois group. Equal characters would put the ratio in $\mathbb Q(i)$, hence in $\mathbb Q$ by reality. Unique factorization of rational integers then forces equal fourth-power-free parts. Vectors with distinct characters are independent, for instance by applying an automorphism and subtracting a multiple of a shortest relation.

Consequently (1) has just two types. Either pairwise lengths agree across the equality (an angle quartet), or all four classes are the same and the weights satisfy $n_a+n_b=n_c+n_d$ (a scale quartet when the length multisets differ). Angle quartets preserve the set of lengths. No scale quartet can start a new class. The zero mode in a convention including it cannot add nonzero modes, by strict subadditivity of the square root on positives and the triangle inequality.

With the disk initial condition a single reached vector puts its whole $D_4$ orbit in the closure. For a scale quartet with three known weights at most $N$, the fourth is at most $2N-1$. For a missing direction $d$ at a known length and a known vector $a$ of that length, an angle step is possible under G exactly when $d-a$ is a directed chord between two known vectors of some common length. The same criterion gives an upper bound for H, which is all that is required for its exclusion proof.

## From finite replication to the cutoff limit

Suppose a finite derivation reaches a nonempty orbit set $S$. Suppose another finite derivation from $S$ reaches both $uS$ and $vS$ for integers $u,v>1$ with irrational $\log u/\log v$. Both rules are invariant under multiplying all vectors by a common positive integer. For H the polarized coefficient below scales by its square. Thus every $u^a v^b S$ with $a,b\ge0$ is reachable. Let $C$ be the peak radius of the second derivation including its starting set, and $C_0$ the peak for the first one, including the original disk. To reach a point of radius $C u^a v^b$ one may first build $u^a v^b S$ by a chain of scaled replications and then perform the whole scaled second derivation. No radius exceeds $\max(C_0,Cu^av^b)$.

For every $\epsilon>0$, a finite initial segment of the residues $a\log u\bmod\log v$, $a\ge0$, has all circular gaps below $\epsilon$. This follows from irrational rotation density, or by taking a positive multiple of $\log u$ within $\epsilon$ of a multiple of $\log v$ and iterating the resulting nonzero short step. For all large $X$, choose one of those residues immediately below $\log(X/C)$ on the circle and fit the remaining integer multiple of $\log v$. The resulting $b$ is nonnegative, and $Xe^{-\epsilon}\le Cu^av^b\le X$. This proves the limit with no requirement that both individual replications keep below the radii of their output sets.

## Geometric certificate

For $s^2<8192$ it suffices by monotonicity to start from $D_{\sqrt{8191}}$. Here is a closed superset. For $q>1$ with $L=\lfloor(8191/q)^{1/4}\rfloor\ge1$ include every lattice vector at every weight in the indicated list.

| $L$ | Included weights |
|---:|---|
| 1 | 1 |
| 2, 3 | 1, 2, 3 |
| 4 | 1, 2, 3, 4, 6, 7, 9 |
| 5–7 | 1, 2, 3, 4, 5, 6, 7, 9 |

For $q=1$ use
$$
1,2,3,4,5,6,7,8,9,12,13,14,18,19,20,21,24,26,27,28,36,37,39,42,43,49,54,63,67,81.
$$
At weights $26,37,39$ use only the axes. All other listed circles are complete. The function **kinematic** in `verify/method-a.mjs` constructs this set, verifies seed containment, runs 6,703,616 eligible same-class triple tests and checks the missing directions against all active chords. No step leaves. The function **independent** in `verify/method-b.mjs` derives the closure from scratch using pair sums and obtains the same cardinality and maximum. Its finite weight tables are checked at saturation against $2N-1$ separately for every class present. This proves exactness of the count, including 25,740 initial vectors.

At $s^2=8192$ the added orbit is $(64,64)$ and its reflections. The 15 steps written explicitly in **kinematic** reach $(100,0)$ and hence all orbits of $(n^2,0)$ for
$$
 n\in A=\{3,4,5,6,7,8,10\}.
$$
One step for example is $(169,169)+(-37,-81)=(-89,-3)+(221,91)$, which makes the diagonal family useful to the axis construction. The next 21 rows in that function are of the form $(\text{new},a,b,c,d)$ with $a+d=b+c$ and $d^2-a^2=b^2+c^2$. They use the signed axis vectors $-a^2,d^2,b^2,c^2$. All but the new slot are present when a row is used. The rows produce weights $3A$ and $7A$. The second program finds the initial axis point and independently generates the signed-axis rule table. Hence $u=9,v=49$ are valid replication factors, with $C=4900$. Unique factorization makes the logarithm ratio irrational. This proves the G row.

## Which quartets couple in water?

We give the derivation to fix all signs and normalization choices. See Guyenne, Kairzhan and Sulem, [equations (2.2)–(2.4)](https://arxiv.org/pdf/2108.10822#page=3) and [equation (4.1)](https://arxiv.org/pdf/2108.10822#page=8). On a torus take the spatial mean instead of the integral. Fourier factors use $e^{i(k\cdot x-\omega t)}$. The operator $D$ below is the positive Fourier multiplier $|k|$. With free surface $\eta$ and surface velocity potential $\xi$, the relevant Hamiltonian terms are
$$
 H_2=\tfrac12\langle\eta^2+\xi D\xi\rangle,\quad
 H_3=\tfrac12\langle\eta((\nabla\xi)^2-(D\xi)^2)\rangle,
$$
$$
 H_4=\tfrac12\langle (\eta D\xi)D(\eta D\xi)-\eta^2(D^2\xi)(D\xi)\rangle .
$$
Take the mean of $\eta$ to be zero and ignore the constant potential. Use signs $(+,+,-,-)$, vectors $v_i=\epsilon_i k_i$, frequencies $w_i=\epsilon_i\omega_i$ and lengths $r_i=|k_i|=w_i^2$. The sums of $v_i$ and $w_i$ vanish. The linear state on each labeled leg is $(1,-i/w_i)$ times the plane wave. Here $i$ in the complex factor is the imaginary unit. Leg normalizations are all nonzero. Polarization means extracting the coefficient of the product of four separate amplitude labels, so coinciding modes change only a nonzero factorial.

For a pair $i,j$ put $p=v_i+v_j$, $P=P_{ij}=|p|$, $\nu=w_i+w_j$ and
$$
 F_{ij}=p\cdot(v_i/w_i+v_j/w_j)-P\nu,\qquad
 G_{ij}=-(v_i\cdot v_j+r_i r_j)/(w_iw_j).
$$
The polarized quadratic terms in $(\dot\eta,\dot\xi)$ at this pair are $(-iF_{ij},G_{ij})$, by differentiating $H_3$. A quadratic correction $(A_{ij},-iU_{ij})$ at the pair phase obeys
$$
 \nu A=PU+F,\qquad -\nu U=-A+G,\qquad
 U=\frac{F-\nu G}{\nu^2-P},\quad A=\nu U+G. \tag{2}
$$
If $p\ne0$ then $\nu^2=P$ would give a nonzero three-wave resonance, impossible by the strict square-root inequality. If $p=0$, then $F=G=0$ and the mean correction is zero. When also $\nu=0$ two opposing slots are identical, so the quartet can never activate a new mode. Such quartets are absent from the witness.

For clarity, these equations determine precisely the quadratic part of the canonical change from normal variables to original variables. With bracket convention $dH(X_K)=\{H,K\}$ choose the cubic generator $K_3$ by $\{H_2,K_3\}=-H_3$. This is possible termwise because there are no three-wave resonances. In the new variables there is no quadratic vector field term, so substitution of the linear solution through the quadratic part of the map must satisfy (2). Uniqueness gives that part. Expanding the time-one canonical map to degree four gives $H_4+\tfrac12dH_3(X_{K_3})$. The quartic normal form retains its resonant terms. This argument is algebraic and may be performed on any finite list of external modes with all their necessary pair sums included. The cutoff used for reachability is imposed **after** taking this coefficient.

The resulting polarized number is
$$
 \mathcal R=\sum_{i<j}w_iw_j(r_i+r_j-P_{ik}-P_{i\ell})
 -\sum_{ij\mid k\ell}(G_{k\ell} A_{ij}+F_{k\ell} U_{ij}). \tag{3}
$$
In the first sum $k,\ell$ are the remaining indices. For the direct term, assigning the two $\xi$ factors to $i,j$ in $H_4$ gives the two negative pair lengths and the two positive external lengths shown. In the second sum use the three unordered splits. The paired gradients of $H_3$ are $(-G_{k\ell},-iF_{k\ell})$. Contracting with (2) gives one exchange term. The complementary contraction is equal, since $P_{k\ell}=P_{ij}$ and $\nu_{k\ell}=-\nu_{ij}$, cancelling the factor $1/2$. Equation (3) vanishes exactly when the resonant quartic monomial coefficient vanishes. Multiplying all vectors by $\lambda>0$ multiplies it by $\lambda^2$.

### The vanishing collinear scale quartets

This cancellation is known in the water-wave literature, for example [Dyachenko and Zakharov](https://www.mathnet.ru/php/archive.phtml?jrnid=jetpl&option_lang=eng&paperid=1929&wshow=paper). A short verification from (3) avoids using it as an extra hypothesis. Sort the positive frequencies as $a\le b\le c\le d$. In a scale quartet $a+d=b+c$, $a<b$ and $c<d$. Hence $d^2+a^2>b^2+c^2$. On a line the only possible signed balance of the four lengths is $d^2=a^2+b^2+c^2$, as none of the two-against-two balances is possible. Reverse coordinates and interchange sides if necessary. The three negative incoming vectors then have signed frequencies $x=a,y=-b,z=-c$ and the positive vector has signed frequency $d$. Thus $x+y+z=-d$ and $xy+yz+zx=0$.

For the two negative vectors with frequencies $x,y$, the data are $P=x^2+y^2$, $F=0$, $G=-2xy$, $U=x+y$, $A=P$. The complementary pair has $F'=-2Pz$, $G'=0$. The direct sum in (3) is $-2xyz(x+y+z)$, as each mixed-direction term is zero. Adding the exchange sum gives
$$
 \mathcal R/2=\sum_{\rm cyc} z(x+y)(x^2+y^2)-xyz(x+y+z)
 =(xy+yz+zx)(x^2+y^2+z^2)=0 .
$$
This does not assume the converse. For exclusion every noncollinear scale quartet and every angle quartet may be retained. For existence each used coefficient is checked separately.

## The Hamiltonian certificate

The data in `verify/witness.mjs` are ordinary signed integer coordinates. Each row of **tail**, **bridge** or **cycle** gives $a_x,a_y,b_x,b_y,c_x,c_y,d_x,d_y$ in (1). The output is always $d$ and each input may be any reached signed coordinate permutation. The **core** list stores two integers per orbit.

* Starting at $|k|^2<800000$, **tail** adds 849 distinct orbits, which have 6,420 vectors altogether. From the full disk of 2,513,232 vectors this reaches 2,519,652 vectors. The largest squared radius reached is $2168541440=65\cdot76^4$. A witness is $(46208,5776)$.
* Starting at $|k|^2\le800000$, **bridge** adds 19 orbits and makes all 20 orbits of **core** available. For instance its first step is $(82,641)+(880,-160)=(-288,-144)+(1250,625)$, with weights $17+20=12+25$ in class 5.
* Starting solely from **core**, **cycle** adds 137 orbits and makes both $4\,\mathrm{core}$ and $9\,\mathrm{core}$ available. Its peak radius is $117^2\sqrt5$. The replication lemma applies to 4 and 9. Every vector in the second derivation has class 5.

### Finite exclusion

We prove that the first set is closed. A class with $81q>799999$ initially contains at most weights 1 and 2. Its only possible first new weight is 3 from $2+2-1$, which requires $9=4+4+1$ in units of $\sqrt q$ in the triangle inequality. That would force collinearity and a zero coefficient. Thus only $81q\le799999$ require a scale search. This argument concerns a proposed *first* exit, so no uncomputed high-weight parent is possible.

The first verifier enumerates every one of the 2,447 relevant nonempty classes. For each it tests all input triples after putting the first vector in a fixed octant. It skips nonpositive outputs and equal-length permutations. For every other triple it tests
$$
 |a+b-c|^2=q(n_a+n_b-n_c)^4 .
$$
Whenever this holds and the inputs are not collinear, the output must belong to the set. The search makes 159,547,744 such candidate tests, with 6,432 noncollinear hits and no exit. The second verifier traverses all integer circles through weight $2N-1$ for a class whose largest active weight is $N$. It hashes sums of active pairs by total weight and vector, then tests every active-plus-missing pair against the table. A common sum of zero forces an angle quartet, so checking only sums in $x\ge y\ge0$, $x>0$, suffices. The only scale collisions leading out are collinear in both pairs along the same line.

For angles it suffices to test missing directions on circles already reached outside the disk. In the first verifier all actual chords of these reached subsets are tabulated. For the initial disk a chord with displacement $e=(x,y)\ne0$ must satisfy $2p\cdot e=|e|^2$ for its endpoint $p$. If the parities differ no solution exists. When both are even the minimal squared radius is $|e|^2/4$. If both are odd, write $h=\gcd(|x|,|y|)$ and $u=e/h$. The possible midpoints are $(j+1/2)u^\perp$, $j\in\mathbb Z$, since their difference is a primitive perpendicular and the half-step gives integral endpoints. The minimal squared radius is $(|e|^2+|u|^2)/4$. The second verifier directly checks the integer line, enumerating the first coordinate of $p$ between $-894$ and $894$ after swapping if needed. Both programs find 304 required tests of a known point against a missing direction after symmetry, and no exit.

All Fourier coordinates in the data have magnitude at most 50,000. In **closedDisk**, active triple outputs have coordinate magnitude at most 150,000. The tested target weights are below 153 and $q\le9876$. In **pairAudit**, all squared lengths of the traversed circles are checked below $4\cdot 10^{10}$, so pair coordinates have magnitude below 400,000. Consequently the coordinate encodings with multipliers $10^6$ and $1000003$ are injective on their respective test ranges. The chord test against the initial disk is not covered by that bound. There the program asserts that every intermediate integer is a safe integer and records the largest, which is $3{,}515{,}228{,}290{,}925<2^{53}$. All integer products, sums and encodings in these tests are therefore exact below $2^{53}$. The integer square and fourth root tests use multiplication and comparison. The geometric programs use smaller coordinate bounds. The radical calculations use arbitrary precision integers.

### Two independent nonzero tests

In the first test every number in (3) is enclosed between integer multiples of $2^{-112}$. Roots use floor integer square roots, products use the four endpoint products, and inverses use directed rounding with a denominator sign check. The resulting intervals exclude zero for all 1,005 rows. In the normalization of (3) they even give $|\mathcal R|>\max_i |k_i|^2/37778$ for these particular rows, and the program asserts this value. This bound is a check on the data, not a claimed universal inequality.

For the second test, work in the evolution equations. The fourth mode is the output $K=k_4$ of length $R$. Add the following contributions to $F_3,G_3$ for each cyclic permutation $(i,j,\ell)$ of the first three legs. Use (2) for the indicated pair.
$$
\begin{aligned}
 F_3\mathrel{+}={}&(K\cdot v_\ell-Rr_\ell)A_{ij}/w_\ell
 +(K\cdot p-RP)U_{ij}\\
 &+R w_\ell(P_{\ell i}+P_{\ell j}-r_\ell-R),\\
 G_3\mathrel{+}={}&-(v_\ell\cdot p+r_\ell P)U_{ij}/w_\ell\\
 &+w_\ell\left[w_i(P-r_i)+w_j(P-r_j)\right].
\end{aligned}
$$
The first terms are the mixed contributions of the quadratic vector field with (2). The other terms follow by differentiation of $H_4$. In particular $-\delta_\eta H_4=-(D\xi)D(\eta D\xi)+\eta(D^2\xi)(D\xi)$. The cubic forcing at the output is $(-iF_3,G_3)$. Its resonant projection is nonzero exactly when $F_3-\omega_4 G_3\ne0$, by the two linear equations (2) at $\nu=\omega_4$, $P=\omega_4^2$. A cubic change of variables cannot change this projection because its homological operator has zero projection there.

To certify nonvanishing, one can reduce a rational expression in positive real fourth roots of integers modulo a prime, provided the reduction is consistent and every inverted element survives. Factor all radicands and choose one fourth root per rational prime factor. The monomials in those prime roots with exponents $0,1,2,3$ are independent over $\mathbb Q(i)$ by the character argument above. Therefore their only required reduction relations over the integers are the fourth power identities. Concretely, a zero polynomial expression can be reduced to those exponents, and every resulting coefficient must vanish. This proves that a nonzero reduced expression after clearing denominators certifies a nonzero real value.

The second program tests primality by trial division, works over $\mathbb F_p[i]$ for $p=1000000007\equiv3\bmod4$, constructs and checks the fourth roots directly, and rejects any zero denominator. All projections are nonzero. The stress suite repeats the calculation at $p=2147483647$ on two permutations of each row and also checks the interval enclosures on the permutations. At both primes the collinear example $(4,0)+(4,0)=(-1,0)+(9,0)$ vanishes and the noncollinear example $(-9,0)+(49,0)=(20,15)+(20,-15)$ survives. The fourth-power classification, exclusion and replication now prove the H row.

## Reproduction and scope

In the directory `verify/` of the archive run the three commands below with a current Node.js runtime. There are no package dependencies.

~~~sh
node verify-a.mjs
node verify-b.mjs
node stress.mjs
~~~

The two verification programs independently implement the closure tests, arithmetic comparisons and coefficient checks. They share the proposed integer witness, so they certify the same object. Both programs first check that the stored replication core consists of exactly 20 distinct nonzero integral orbit representatives of class 5. The stress suite deliberately damages the proposed bounds, seed, core and quartets, and halves the enclosed coefficient. These are statements about exact resonant reductions and the specified disk closure. A calculation for a finite bandwidth, an equation retaining all nonresonant terms, or a physical experiment can give a different result.


# A forced-dynamics consequence of the sharp cutoff {#sec-control}

## What is controlled

Use the **finite** quartic resonant Hamiltonian on $D_B$ in canonical complex amplitudes $z_k$. Use interaction coordinates, so the drift $F_k=-i\partial_{\bar z_k}H_{\rm res}$ is homogeneous cubic. All monomials have two incoming and two outgoing legs by strict subadditivity, and we keep only exact resonances. The mode amplitudes $z_k$ and $z_{-k}$ are independent complex traveling-wave coordinates for real surface and potential fields. We allow arbitrary piecewise constant complex additive controls on a set $S\subset D_B$,
$$
 \dot z=F(z)+u(t),\qquad \operatorname{supp}u(t)\subset S .
$$
Controls have no fixed size bound. This is a mathematical actuation model on the normal variables. It does not assert that a wavemaker or a pressure source can realize these controls.

Let $A$ be the closure of $S$ under the nonzero-coefficient rule H in [Section 3](#sec-deep), with cutoff $B$. Write $E_L$ for the real vector space of complex amplitudes supported in $L$.

**Theorem C.** The smallest invariant Fourier coordinate subspace containing $E_S$ for the unforced drift is $E_A$. For every $x\in E_A$ and every $T>0$, the set reachable from $x$ at exactly time $T$ with the stated controls equals $E_A$.

Thus from rest and a disk of controls of radius $s<400\sqrt5$, one common finite list of modes contains every state that can be produced in every cutoff. For $s\ge400\sqrt5$, at any sufficiently large cutoff one can produce a state concentrated on a single mode of radius $M_B$, with any specified complex amplitude, and $M_B/B\to1$. The time and amplitude statement permits controls depending on the cutoff and the target. There is no uniform bound on their cost.

The argument uses the principle of generating new directions from a polynomial drift. The general implication from such a span condition to controllability is of the kind treated for polynomial control systems by Jurdjevic and Kupka [[JK85](#ref-JK85)]; see also the scaling and saturation framework of Glatt-Holtz, Herzog and Mattingly [[GHM17](#ref-GHM17)] and the cubic Schrödinger control problem studied by Sarychev [[Sar11](#ref-Sar11)]. What is specific to water waves here is the identification of the span with the H closure. The finite-dimensional proof is given in full.

## Proof

**Coordinate closure.** For fixed $L$, the $d$ component of $F$ on $E_L$ is a polynomial in $z_a,z_b,\bar z_c$ with $a,b,c\in L$. A nonzero term for $d\notin L$ has $a+b-c=d$ and $c$ distinct from both $a,b$. Its coefficient is a nonzero multiple of the symmetrized quartic coefficient. Distinct such monomials are independent as functions of the complex variables. Thus $F(E_L)\subset E_L$ precisely when $L$ is closed under H.

In fact $E_L+\operatorname{span}_{\mathbb R}F(E_L)$ is the coordinate space for one simultaneous step of H. To see this, $F(e^{i\theta}z)=e^{i\theta}F(z)$, so this real span is complex. Put independent unit phases on the coordinates of $L$. Integrating the vector $F$ against the conjugate of the character with exponent $e_a+e_b-e_c$ isolates the external monomial and hence a nonzero multiple of the $d$th coordinate vector. The character fixes the two positive slots up to order and the negative slot, even when $a=b$, and momentum fixes $d$. The integral lies in the same finite-dimensional complex span. No other external direction occurs.

Consequently the spaces $V_0=E_S$ and
$$
 V_{j+1}=V_j+\operatorname{span}_{\mathbb R} F(V_j)
$$
stabilize at $E_A$. The drift and controls never leave this space. Unforced motion preserves $\sum_k|z_k|^2$ by the common phase symmetry. With controls, $\|z(t)\|\le\|z(0)\|+\int_0^t\|u(s)\|\,ds$ by the same identity. Thus solutions used below exist globally, and endpoints depend continuously on the finitely many pulse amplitudes and the initial state.

**Fast translations.** For each $V_j$, each compact set of starting points $K\subset E_A$, compact set of displacements $W\subset V_j$, positive accuracy $\epsilon$ and positive duration bound $\tau$, there exist controls of one common duration $0<d<\tau$ approximating $x\mapsto x+w$ within $\epsilon$, uniformly for $(x,w)\in K\times W$. The controls are piecewise constant on a common partition with amplitudes continuous in $w$. They do not need to depend on $x$.

For $V_0$ apply $u=w/d$ for time $d$. In time units $d$, the equation is $z'=w+dF(z)$. Uniform convergence to translation on compact parameter sets follows by bounding $F$ on the closed unit neighborhood of all straight segments. For $V_{j+1}$ choose fixed vectors $v_1,\dots,v_m\in V_j$ so that every $w\in V_{j+1}$ has a decomposition
$$
 w=w_0+\sum_{\ell=1}^m c_\ell F(v_\ell),\quad w_0\in V_j ,
$$
where the components depend linearly on $w$ by choosing a linear right inverse. Use the induction hypothesis for $w_0$. For one real coefficient $c$ and vector $v$, consider the ideal composition of translation by $\delta^{-1/3}\sqrt[3]{c}\,v$, free flow for time $\delta$, and the opposite translation. In the translated frame and rescaled time $s\in[0,1]$ the middle equation is
$$
 y'=F(\sqrt[3]{c}\,v+\delta^{1/3}y).
$$
On each compact set it tends uniformly to $y'=cF(v)$. The same unit-neighborhood bound over the limiting segments gives uniform convergence of endpoints, including at $c=0$ and for negative $c$.

Choose the finitely many free drifts short enough to fit strictly inside the time budget and to approximate these translations with total error below $\epsilon/2$. Each resulting translation parameter, possibly large, now ranges over a fixed compact set. Replace the surrounding ideal translations using the induction hypothesis. Uniform continuity of the finitely many intervening flow maps on compact neighborhoods allows these errors to be chosen with total propagated effect below $\epsilon/2$. For example, take the compact intermediate images of the ideal compositions, enlarge each by a closed unit ball, and choose tolerances backwards using uniform continuity there. The durations of all replacement pulses can be made smaller than the remaining budget divided by the number of pulses. Their partition is independent of $w$ and amplitudes depend continuously on it. This proves the induction.

**Exact endpoints.** Let $\Phi_t$ be the unforced flow. Given $x,y\in E_A$ choose $R>\|x\|+\|y\|+1$. Use the translation result for $E_A$ on the compact path $\{\Phi_t(x):0\le t\le T\}$, the closed ball of displacements of radius $R$, accuracy $1/2$, and duration below $T$. Coast for time $T-d$ and then apply these controls. The endpoint is
$$
 E(w)=\Phi_{T-d}(x)+w+e(w), \qquad \|e(w)\|<1/2
$$
with $e$ continuous. The map $w\mapsto y-\Phi_{T-d}(x)-e(w)$ sends that ball to itself since the unforced norm is constant. Brouwer's fixed point theorem gives $E(w)=y$. The reverse inclusion was already proved by invariance.

## Why finite depth differs (conditional on S and B)

Assuming inputs S and B, under the hypotheses of [Theorem F](#sec-depth), for any fixed finite set of controlled modes at finite depth, every shell outside the seed radii and a finite exceptional list has conserved action even under the controls. This applies to arbitrary finite resonant Hamiltonian polynomials. Starting from rest, no such shell can be reached, independently of the cutoff or the size and duration of the controls. This conclusion uses exact resonant monomials. The full free-boundary problem also contains other terms.


# Energy transfer under random forcing of the low modes {#sec-transfer}

This section passes from a rule for generating modes to a statement about their amplitudes in one specified stochastic system. The local statement concerns an infinite system. The time averages concern finite systems with bounds independent of the upper cutoff. Neither uses a conditional input.

## Model and results

Use the pure-gravity, deep-water, exactly resonant quartic Hamiltonian of [Theorem D](#sec-deep) in interaction coordinates. Write $F_k=-i\partial_{\bar z_k}H_{\rm res}$ for its cubic drift. Let $r_k=|k|$, $\omega_k=\sqrt{r_k}$ and use the norms
$$
 \|z\|_s^2=\sum_{k\ne0} r_k^{2s}|z_k|^2,\qquad
 E=\|z\|_{1/4}^2,\qquad D=\|z\|_{5/4}^2 .
$$
Write $E_U,D_U$ for sums restricted to a set or range of radii $U$, and $P_B$ for projection to $D_B$. Work over the underlying real spaces. For a finite nonempty set $S$ of forced modes take constant vectors $\sigma_1,\dots,\sigma_m$ spanning the full real coordinate space $E_S$ of [the control proof](#sec-control), supported in $S$. Here $E_S$ as a space refers to vectors, while a restriction of the energy will always be written with inequalities on the radii. Take independent real standard Brownian motions $W_j$ and put $w(t)=\sum_j\sigma_j W_j(t)$. The forcing amplitude can be arbitrarily small, subject to this spanning condition. Fix $\nu\ge0$. Consider
$$
 z(t)=z(0)+w(t)+\int_0^t b(z(u))\,du,\qquad
 b_k(z)=F_k(z)-\nu r_k^2z_k.
 \tag{1}
$$
A truncation uses $P_B b(P_B z)$, after computing the interaction coefficients. All truncations can be driven by the same $w$. There is no random input at the other modes. The damping law and additive noise in the canonical variables are modeling choices.

**Theorem P.** From rest the infinite equation has a unique local solution in the space of rapidly decreasing sequences, continuous in every norm above, with a common positive lifetime. The Galerkin solutions converge to it locally in all those norms. With probability one, at almost every time during this smooth solution its nonzero coordinates are **exactly** the closure of $S$ under the nonzero-coupling rule H without a cutoff. The corresponding statement holds globally for each finite truncation, with its own closure. In particular for $S=D_s$ the threshold for unbounded instantaneous Fourier support at almost every local time is $s_*=400\sqrt5$.

**Theorem Q.** Let $\nu>0$ and start each truncation from rest. For $S=D_s$, $s\ge400\sqrt5$, and every fixed $L\ge s$, there exist a finite $K>L$ and a number $\epsilon_L>0$, depending on the fixed system and $L$, such that almost surely for all cutoffs $B\ge K$,
$$
 \liminf_{T\to\infty}\frac1T\int_0^T E_{L<r\le K}(z^B(t))\,dt\ \ge\ \epsilon_L.
 \tag{2}
$$
In particular, defining the instantaneous outward flux of the quadratic energy by
$$
 \Pi_L(z)=2\operatorname{Re}\sum_{L<r_k\le B}\omega_k\overline z_k F_k(z),
$$
one has
$$
 \liminf_{T\to\infty}\frac1T\int_0^T\Pi_L(z^B(t))\,dt
 \ \ge\ 2\nu L^2\epsilon_L .
 \tag{3}
$$
For $s<400\sqrt5$ the flux is identically zero above the finite radius $5776\sqrt{65}$, for every cutoff containing the seed. The assertions (2) and (3) take the lower limit in time inside each fixed cutoff. Their constants are uniform over larger cutoffs. We do not prove that the time averages converge, so (2) and (3) are statements about lower limits, not about long-time means. We prove no lower bound that is uniform in $L$, in the noise strength or in $\nu$, and we make no claim about whether such a bound exists. In particular this does not assert anomalous dissipation or a constant-flux inertial range.

For an earlier model driven by white noise, [Milewski, Tabak and Vanden-Eijnden (2002)](https://doi.org/10.1111/1467-9590.01427) study a quartet reduced to two degrees of freedom. The polynomial bracket idea is related to that in [Hairer and Mattingly (2011)](https://arxiv.org/abs/0808.1361v2). We prove the support assertion directly, without using a density theorem for the infinite system. For context [Bedrossian (2024)](https://arxiv.org/abs/2306.03251v2) studies cascade flux laws for a stochastic nonlinear Schrödinger equation in other limiting regimes.

## Bounds for the cubic terms

Let $N$ be the largest leg radius. The surface component of a normalized canonical leg is $\sqrt{\omega_k/2}$, as follows from $z_k=(\eta_k/\sqrt{\omega_k}+i\sqrt{\omega_k}\xi_k)/\sqrt{2}$. Thus in passing from the polarization of [the deep-water calculation](#sec-deep) to any cubic drift coefficient we gain at most an absolute constant times $\prod r_i^{1/4}$. Permutations and repeated legs only change bounded factors.

All coefficients are $O(N^4)$. To see this, for a nonzero intermediate wavevector of length $P\ge1$ the same-sign denominator has magnitude at least $2\sqrt{r_i r_j}$. For opposite signs $|r_i-r_j|\le P$, so
$$
 P-(\sqrt{r_i}-\sqrt{r_j})^2\ge P-(\sqrt{P+1}-1)^2\ge2(\sqrt2-1).
$$
In the deep-water notation, $F_{ij}=O(N^{3/2})$, $G_{ij}=O(N)$, $U_{ij}=O(N^{3/2})$, $A_{ij}=O(N^2)$, giving polarization $O(N^3)$. Zero intermediate modes are omitted.

Split $F=F^{\rm sc}+F^{\rm ang}$ into terms that change the multiset of radii and terms that preserve it. In a scale quartet, with the weights of [the inward proof](#sec-inverse) ordered $a<b\le c<d$ in a class $q$, the triangle bound $d\le a^2+a+1$ gives
$$
 N=\sqrt q\,d^2\le9\sqrt q\,a^4\le9 r_{\min}^2.
 \tag{4}
$$
Hence every input radius is at least $\sqrt N/3$. At least one of the three inputs has radius $\ge N/3$ by momentum. For $s\ge0$, $M=16$ and $B\ge1$, it follows that
$$
\begin{aligned}
 \|F^{\rm sc}(z)\|_s &\le C_s\|z\|_s\|z\|_M^2,\\
 \|(1-P_B)F^{\rm sc}(z)\|_s &\le C_s B^{-4}\|z\|_s\|z\|_M^2,\\
 \|F^{\rm sc}(z)-F^{\rm sc}(y)\|_0
 &\le C(\|z\|_M^2+\|y\|_M^2)\|z-y\|_0.
\end{aligned}
\tag{5}
$$
Indeed there are $O(R^8)$ ordered quartets with $R\le N<2R$. For the first two bounds pay the output weight with the largest input, and use $O(R^{-M/2})\|z\|_M$ for each other input. Even the sum of absolute values over such a block is bounded by a constant times $R^{8+4-M}=R^{-4}$ times the displayed norms. Sum over dyadic blocks. For the difference, expand in three terms and pay for both unchanged inputs with the $M$ norms.

The angle field on each shell has the form
$$
 F^{\rm ang}_r(z)=A_r(z)z_r,\qquad A_r(z)^*=-A_r(z),
$$
where $z_r$ is the vector of all modes on that shell. In fact for the angle Hamiltonian component homogeneous of degree $j=1$ or $2$ in the unbarred coordinates of shell $r$, take $-i/j$ times the block of mixed second derivatives $\partial_{\bar z_k}\partial_{z_\ell}$ on that shell. Euler's identity gives the field and reality gives skew-adjointness. Sum both contributions. Each entry is a quadratic sum over pairs of equal radius with prescribed difference by momentum. Each index determines the other. The coefficient bound, Cauchy–Schwarz and the crude shell cardinality $O(r^2)$ give
$$
 \|A_r(z)-A_r(y)\|_{\rm op}
 \le C r^6(\|z\|_4+\|y\|_4)\|z-y\|_0 .
 \tag{6}
$$
Here $\max(r,t)^4\le r^4 t^4$ for the two shell radii $r,t\ge1$, and the weight $t^4$ may be put on the unchanged factor. Thus this field is skew on each shell, and is a continuous polynomial from rapidly decreasing sequences to themselves. For example its norm at $s$ is bounded by $C\|z\|_{s+6}\|z\|_4\|z\|_0$. All polynomial differentiations below are permitted, since the same bounds hold with separate inputs by polarization.

For the uniform-in-cutoff assertion we also need a lower-regularity estimate. For every fixed $K$,
$$
 \|P_K F(z)\|_0\le C_K \sqrt E\,D .
 \tag{7}
$$
All scale terms here involve radii at most $9K^2$ by (4). In an angle term the other member of the output shell has radius $\le K$, and the remaining two have a common radius $R$. We claim their cubic coefficient is $O_K(R^2)$ as $R\to\infty$. For a mixed pair, $P=R+O_K(1)$, $|\nu_{ij}^2-P|\gg_K\sqrt R$, with $\nu_{ij}=w_i+w_j$ in signed frequency notation. The $R^{3/2}$ terms in $F_{ij}$ cancel between the large leg and $P\nu_{ij}$. Hence $F_{ij}=O_K(R)$, $G_{ij},U_{ij}=O_K(\sqrt R)$ and $A_{ij}=O_K(R)$. For the high-high pair its vector sum is bounded, its signed frequency sum is zero and $G_{ij}=O_K(1)$, $F_{ij}=O_K(\sqrt R)$. In the direct sum of (3) in Section 3, the high-high term has parentheses $O_K(1)$ since both intermediate lengths are $R+O_K(1)$. Every term of the polarization is therefore $O_K(R^{3/2})$. The two high leg factors cost another $O(R^{1/2})$. This proves the claim. For each low pair the high indices are matched by translation. Summing their products costs at most $C_K\sum R^2 |z_j|^2$ with $R=r_j$, which proves (7).

## A smooth solution on a common time interval

Fix an arbitrary continuous driving path $w$ supported on $S$ with $w(0)=0$. Let $y^B=z^B-w$. Each finite system is an ordinary integral equation in $y^B$ with continuous time dependence. On a fixed short interval the path is bounded in every norm. Differentiate $\|y^B\|_s^2$ using (1) with the noise subtracted. The term with $z^B$ paired with the angle field is zero and the scale field contribution is bounded by (5). The damping paired with $z^B$ is nonpositive. Terms with $w$ in the pairing involve only the fixed seed and are bounded by (7), with $D\le\|z^B\|_M^2$. In particular, suppressing the superscript,
$$
 \frac d{dt}\|y\|_s^2\le
 C_s\|z\|_s^2\|z\|_M^2+C_{s,w,\nu,S}(1+\|z\|_M^3).
$$
At $s=M$ scalar comparison gives a uniform bound for positive time independent of $B$. On that same interval every higher norm is bounded by the linear Gronwall inequality. These bounds depend only on the path bounds and on the initial norms, here zero.

Extend a truncated solution by zero. Its only omitted drift is $(1-P_B)F^{\rm sc}(z^B)$ because its angle field cannot create an empty shell. For the difference of two such solutions the noise cancels. In the derivative of the squared norm at zero regularity, the angle term $A_r(z)(z_r-y_r)$ paired with $z_r-y_r$ has zero real part. By (6) the remaining term has norm at most
$$
 C(\|z\|_4+\|y\|_4)\|z-y\|_0\|y\|_6 .
$$
Use (5) for the scale difference and both omitted drifts. The damping on the difference is nonpositive. Thus the solutions are uniformly Cauchy in norm zero by Gronwall, and in every higher norm by interpolation with the uniform higher bounds. The integral equation passes to the limit in each norm. The same comparison without the omitted drifts proves uniqueness. This also gives continuation on any interval of smooth existence, by restarting at a time of bounded norms. In particular the solution is a pathwise limit on a common nonempty interval. Its support is contained in the H closure because this holds for every cutoff by coordinate invariance.

## Actual support at almost every time

Here is the only path property required. Almost surely, for almost every $t$ and every set $A\subset(0,\infty)$ of right density one at zero, the vectors
$$
 (W(t+h)-W(t))/\sqrt h,\qquad h\in A,\quad h\downarrow0,
$$
have every point of $\mathbb R^m$ as a subsequential limit. To see this fix $t$ and a rational open ball $U$. The fraction of $h\in[2^{-n-1},2^{-n}]$ for which the vector lies in $U$ has expectation the strictly positive standard Gaussian mass $p_U$ of $U$. The expected limsup is at least $p_U$, by Fatou applied to one minus the fraction. The event that the limsup exceeds $p_U/2$ is a tail event for the independent Brownian path increments on the successive dyadic intervals to the right of $t$. Indeed the path on any shrinking interval measured from its leftmost limit $t$ is determined by the increments there, using continuity. By the zero-one law this event has probability one. Intersect over the countable balls and apply Fubini in time. A density-one set deletes a vanishing fraction from each dyadic interval, which proves the property simultaneously for all such sets.

Take any real polynomial observable $p$ of the smooth solution, including finite compositions of drift and noise directional derivatives of a coordinate. These functions are continuous polynomials on rapidly decreasing sequences by (5) and (6). If $p(z(t))$ vanishes on a time set $A$ of positive measure, at almost every point of $A$ all the derivatives $L_{\sigma_j}p(z(t))$ and $L_b p(z(t))$ vanish, where $L_v p(z)=dp(z)[v(z)]$. In fact choose a right density point $t$ with the path property. For $h\downarrow0$ with $t+h\in A$ and normalized increments tending to any given vector $x$, one has in every norm
$$
 z(t+h)-z(t)=w(t+h)-w(t)+h b(z(t))+o(h).
$$
Divide the Taylor expansion of the polynomial difference by $\sqrt h$ and take limits. Then $dp(z(t))[\sum\sigma_j x_j]=0$ for every $x$. Return to the expansion along normalized increments tending to zero. The linear noise term now vanishes identically and all quadratic and higher terms are $o(h)$. Division by $h$ gives $L_b p=0$. This proof also applies to a finite projection, with the projected drift, for every initial state on the same set of driving paths.

Iterating on full-measure subsets of $A$ forces every finite word of the derivative operators applied to $p$ to vanish almost everywhere there. Commutators of such operators differentiate along brackets of the underlying vector fields. For constant directions $v_1,v_2,v_3$, the nested commutator
$$
 [L_{v_1},[L_{v_2},[L_{v_3},L_b]]]=L_{D^3F(v_1,v_2,v_3)}
$$
is a constant derivative since the drift is cubic plus linear. On any finite set of generated coordinates, polarization and the phase extraction in [the control proof](#sec-control) generate both real coordinate directions of every next H output. The argument works without cutoff because each vector with finite support has only finitely many cubic outputs by momentum. Repeating this along a finite derivation generates the coordinate directions at each reached mode.

If a reached coordinate vanished on a set of positive measure, apply this conclusion to its real part and its real unit direction. The derivative would be both zero almost everywhere on that set and identically one. Countably many reached coordinates have a null union of their zero-time sets. This proves the support assertion of Theorem P. The same argument shows that each prescribed nonzero polynomial of finitely many reached real coordinates vanishes on a null time set, by taking a derivative of full degree that is a nonzero constant.

For a finite cutoff the solution is global almost surely. Indeed $E$ is conserved by $F$ since each monomial is frequency matched. With $\|\,\cdot\,\|_{1/4}$ as above and real inner product, Itô's formula gives
$$
 dE=(I-2\nu D)\,dt+d\mathcal M,\quad
 I=\sum_j\|\sigma_j\|_{1/4}^2,\quad
 d\mathcal M=2\sum_j\langle z,\sigma_j\rangle_{1/4}\,dW_j,\quad
 d[\mathcal M]\le4I E\,dt .
 \tag{8}
$$
Stopping at level $A$ gives probability at most $(E(0)+IT)/A$ of reaching it by time $T$, proving nonexplosion. For $\nu>0$ apply the same stopping argument to the integrating factor $e^{2\nu t}$ using $D\ge E$, then Fatou, to get
$$
 \mathbb E E(t)\le e^{-2\nu t} E(0)+(1-e^{-2\nu t}) I/(2\nu).
 \tag{9}
$$

## A transfer estimate independent of the upper cutoff

Suppose the closure is unbounded. For fixed $L$ containing the forcing set, fix one finite cutoff $K_0>L$ in which a mode above $L$ is reached. Such a cutoff exists by taking the maximum along a finite derivation. Fix $\nu>0$ and any finite initial energy bound $M_0$.

We prove that for some $\eta,p>0$, uniformly over **all** $B\ge K_0$ and initial data $E(0)\le M_0$,
$$
 \Pr\left\{\int_0^1 E_{r>L}(z^B(t))\,dt\ge\eta\right\}\ge p.
 \tag{10}
$$
Here $B$ can be much larger than $K_0$ and the initial state can have arbitrary high coordinates. Failure of (10) would give deterministic initial states and cutoffs with probabilities below $2^{-n}$ for $\eta=1/n$. Drive these countably many solutions by the same noise. By summability, almost surely their time integrals above $L$ tend to zero. Fix a path with this property, the property from Section 5.4, and global existence of the countable family.

There is a common positive time $\tau\le1$ on which $E$ is bounded uniformly and $\int_0^\tau D\,dt$ is bounded uniformly. For the proof put $y=z-w$. By conservation, the derivative of $\|y\|_{1/4}^2$ is bounded above by
$$
 -2\nu D+C_S\|w\|_{1/4}\big(\nu\sqrt D+\sqrt E\,D\big),
$$
using (7) on the forced coordinates. Stop at $\|y\|_{1/4}^2=M_0+1$. Take a deterministic $\rho\le1$ small enough that, up to this stop and if $\|w\|_{1/4}\le\rho$, the last term containing $D$ costs at most $\nu D/2$. Young's inequality then gives an upper bound $-\nu D+C_{S,\nu}\rho^2$. By continuity of $w$ from zero choose $\tau>0$ with the required smallness and $C_{S,\nu}\rho^2\tau<1/2$. The stop cannot occur before $\tau$. Integration proves both bounds.

On this interval the projected solutions on $D_{K_0}$ satisfy the finite integral equation there with an error tending uniformly to zero. In fact scale terms at fixed outputs have only finitely many possible inputs by (4). Any missing term has a factor above $K_0$ going to zero in time $L^2$, and the other factors are uniformly bounded. For the angle error use the high-pair estimate in (7). Its time integral is bounded by a constant times
$$
 \int_0^\tau\sum_{r_j>K_0}r_j^2 |z_j|^2\,dt
 \ \le\ \left(\int_0^\tau E_{r>L}\,dt\right)^{1/4}
         \left(\int_0^\tau D\,dt\right)^{3/4} \longrightarrow0.
$$
Here the output shell has radius at most $K_0$ and an omitted high pair has both radii greater than $K_0$. Pass to a subsequence with convergent projected initial states. The bounded finite-dimensional drift is Lipschitz on their common bounded range. The integral comparison by Gronwall makes the projected paths uniformly Cauchy. Their limit is a solution of the $K_0$ equation with all coordinates above $L$ identically zero by continuity and the vanishing integral. This contradicts the pathwise result of Section 5.4, which applies even though the limiting initial state was selected after fixing the noise. This proves (10).

## Time averages and the flux

Start at zero. Let $A_n$ be the event inside (10) on the unit interval starting at integer $n$. By independent future increments,
$$
 \mathbb E[1_{A_n}\mid\mathcal F_n]\ge p\,1_{\{E(n)\le M_0\}} .
$$
For any fixed cutoff, averages of the differences between these indicators and their conditional expectations tend almost surely to zero. We use here the elementary strong law for martingale differences with uniformly bounded second moments. Indeed the sums of the differences divided termwise by $n+1$ form a bounded martingale in $L^2$, so converge almost surely, and summation by parts gives the claimed averages.

To control the frequency of low-energy initial states, integrate (8) with an integrating factor over each unit interval, using $D\ge E$. With $\theta=e^{-2\nu}$ this gives
$$
 E(n+1)\le\theta E(n)+(1-\theta)I/(2\nu)+
 \int_n^{n+1}e^{-2\nu(n+1-t)}\,d\mathcal M(t).
$$
The last terms are martingale differences of bounded second moments by (8) and (9). Sum the inequality, divide by the number of intervals and use the strong law. The limsup of the average of $E(n)$ is at most $I/(2\nu)$. Choose $M_0> I/\nu$ in (10). At least half the unit intervals in lower asymptotic frequency start with $E(n)\le M_0$. Hence the liminf of the time average of $E_{r>L}$ is at least $p\eta/2$. The bound extends from integer times to every real $T\to\infty$ by nonnegativity.

At integer times (8) and the same martingale-difference argument give $\limsup_{T\to\infty}T^{-1}\int_0^T D\,dt\le I/(2\nu)$, again extending by nonnegativity. Since $E_{r>K}\le K^{-2}D$, choose $K\ge K_0$ with $K^{-2}I/(2\nu)<p\eta/4$. Then (2) holds with $\epsilon_L=p\eta/4$. Only countably many distinct truncations occur, so the assertions hold simultaneously. They can also be made simultaneous for every real $L\ge s$ by using integer thresholds above $L$ for the energy lower bound.

There is no noise on the exterior of $L$. The ordinary balance there, with initial state zero, gives
$$
 \int_0^T\Pi_L\,dt=E_{r>L}(T)+2\nu\int_0^T D_{r>L}\,dt .
$$
This implies (3). Below the disk threshold the invariant coordinate space from Theorem D contains the entire forced response from rest, proving the zero statement. This completes Theorem Q.

At finite depth Theorem W already gives exact quartic confinement from finite forcing at zero tolerance in pure gravity. **Conditional remark (assuming S and B).** Assuming the inputs of [Theorem F](#sec-depth), the same confinement conclusion holds simultaneously for every exactly resonant polynomial degree in its scope. A shell outside the finite exceptional list and the forcing set has zero action from rest, since the resonant drift preserves that action and the damping only decreases it.


# Inward propagation from thin annuli {#sec-inverse}

The question is the inverse counterpart of the one studied by Zhang and Pan [[ZP22pre](#ref-ZP22pre)], §III. Use the two deep-water rules and the Euclidean lattice of [Section 3](#sec-deep). Here both radii of the initial ring can grow. The cutoff is exactly its outer radius. All constructions below stay within that cutoff. This section uses none of the conditional inputs.

## Answer

For an inner radius $R$ and outer radius $B\ge R$, start with every lattice mode in $R\le |k|\le B$. Write $m(R,B)$ for the least reached radius, for a nonempty initial set.

**Theorem A.** There exist $c>0$ and $R_0$ such that for every $R\ge R_0$ and
$$
 B\ge R\left(1+(\log R)^{-c}\right),
$$
the eventual minimum in the cutoff $D_B$ is exactly

| Rule | $m(R,B)$ |
|---|---:|
| G, every geometric quartet | $1$ |
| H, nonzero gravity coefficient required | $36$ |

In particular either conclusion holds for any fixed positive relative width, however small, once the annulus is sufficiently far out. The exponent is an existence result. There is no claim of an optimal shrinking rate. If $B-R<2\sqrt R+1$, no new radius is possible at all. Indeed, within a fourth-power-free class $q$ consecutive radii are $\sqrt q\, n^2$ and $\sqrt q\,(n+1)^2$, whose difference at a lower radius at least $R$ is at least $2\sqrt R+1$. A single initially occupied weight per class cannot generate a second one. This last observation is only a lower bound on the necessary width.

## The barrier at 36

Take $R>25\sqrt{15}$. For a nontrivial scale quartet in a class $q$, order its weights $a<b\le c<d$. The frequency equality is $a+d=b+c$. Momentum and the triangle inequality imply
$$
 d^2\le a^2+b^2+c^2,\qquad (b-a)(c-a)\le a^2.
$$
Thus $b\le 2a$, $c\le a+a^2/(b-a)$ and $d\le a^2+a+1$. In the last inequality use $1\le b-a\le a$ and maximize $x+a^2/x$ at $x=1$ on this interval. At $a=1$ the only weights are $(1,2,2,3)$. Equality in the triangle inequality forces collinearity, so this quartet has zero coefficient.

For $q\le15$, exclude a first entry into weights $1,\ldots,5$. For $16\le q\le80$, exclude a first entry into weights 1 and 2. These ranges start empty. For $q\ge81$ only weight 1 can be below radius 36. These tests cover every possible radius below 36 since $3^2\sqrt{16}=36$, $6^2=36$ and $2^2\sqrt{81}=36$. A first entry must be a scale step whose output is the smallest weight $a$ and whose other three weights are strictly above the excluded range.

The small remaining check is performed twice in `verify/verify-inverse.mjs`. The direct test loops over the allowed $a,b,c$, constructs all vectors at $b,c,d$, and tests their signed sum for squared length $q a^4$. The second traverses the integer circles through weight 31 or 7 by integer binary search and matches pair sums between a low-high pair and a high-high pair. For an equal sum of zero both pairs would have equal internal lengths, impossible for a low-high pair. In all 772 matches with the stated ordering every vector is collinear. The cancellation in Section 3 proves the barrier for H. Angle matches alone cannot introduce a new radius. For G the lattice minimum is of course 1.

## A finite step toward the origin

Here and below identify the integer lattice with Gaussian integers. Multiplying all four vectors by one nonzero Gaussian integer rotates and dilates them and preserves exact resonance and the nonvanishing test, by the homogeneity and orthogonal invariance in (3) of Section 3. Use the word weight for $n$ when $|z|=n^2$.

**Finite construction.** There is a set $S$ of 27 signed-permutation orbits of weights between 6 and 68 for which
$$
 7^2 S\ \cup\ 13^2 S
 \quad\longrightarrow\quad
 S\ \cup\ D_4\{(36,0),(49,0),(81,0)\}
 \tag{1}
$$
under H. Here the superscript 2 scales the coordinates, so the weights are multiplied by 7 and 13. The set and all 288 rows are the literal coordinate data at the start of `verify/verify-inverse.mjs`. Every vector used or supplied has weight at most 884. The largest weight used in an actual row is 490. The proof includes 173 scale and 115 angle rows.

The first verification checks the parents in order, integer fourth powers, momentum and the dyadic enclosure of (3). The second expands signed coordinate permutations, discards orientation of the rules as implications, reverses their ordering, and saturates by checking each fourth slot. It tests the projection of the cubic equations over the field with $p^2$ elements at $p=2147483647$ as detailed in Section 3. The real-zero implication in that argument holds for this prime as well. Each program also checks the inward axis steps for G. The input and intermediate coordinate ranges are below $10^6$, so dot products and squared norms used before passage to arbitrary precision are safe integers. Removing the last row makes both proofs fail, as does turning off the collinear exclusion for the lower test. Run

~~~sh
node verify-inverse.mjs
~~~

The exact check results are in `verify/inverse-checks.json`.

## Close tridents with a prescribed prime in the smallest weight

For positive integers $s>t$, put
$$
 b=s^2+t^2,\qquad a=b-st,\qquad d=b+st.
$$
A quartet consists of the two axis vectors $-a^2,d^2$ on one side and $b(2st\pm i(s^2-t^2))$ on the other. Both oblique vectors have length $b^2$, and $d^2-a^2=4bst$, $a+d=2b$. This is a trident of the type studied in [resonant water waves in a finite basin](https://arxiv.org/pdf/0803.3308). We use a special arithmetic choice of $s,t$.

Write $\delta=st/b$. For sufficiently small $\delta>0$ with $t/s$ small, the interaction is nonzero. Indeed, scale the vectors by $1/b^2$ and take $t/s\to0$. The limit is $(-1,0),(1,0)$ against $(0,1),(0,-1)$. In (3) of Section 3 the direct term is $-4$ and the three exchange terms are $0,-1,-1$. None of the denominators vanishes at this limit, giving the claim by continuity.

Fix $p=7$ or $13$. With $\zeta=e^{2\pi i/3}$ take $\alpha=3+\zeta$ or $4+\zeta$, respectively, so $|\alpha|^2=p$. The argument $\theta$ is strictly between 0 and $\pi/6$. It is an irrational multiple of $\pi$, since otherwise $\alpha/\bar\alpha$ would be a root of unity in $\mathbb Q(\sqrt{-3})$, whose only roots of unity are the sixth roots. For any small $\epsilon>0$ there are $k=O(\epsilon^{-1})$ and an integer $j$ with $0<|k\theta-j\pi|\le c_0\epsilon$ by pigeonholing multiples of $\theta$ modulo $\pi$. Here $c_0$ is an arbitrarily small fixed positive constant. Negating and conjugating $\alpha^k$ if necessary gives $s+t\zeta$ with this small positive argument. Thus $s>t>0$ and
$$
 a=s^2-st+t^2=p^k,\qquad 0<\delta\le\epsilon/4
$$
after choosing $c_0$ small enough. This uses $\tan(\arg(s+t\zeta))=\sqrt3\,t/(2s-t)$, so $\delta$ is comparable with that argument near zero.

For the quantitative statement, [Evertse's notes, Corollary 5.3 from Baker's theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio12-5.pdf#page=2), applied to $\alpha/\bar\alpha$ with exponent $k$, give
$$
 2|\sin(k\theta)|=|(\alpha/\bar\alpha)^k-1|\gg k^{-C}.
$$
The number is algebraic, nonzero and not a root of unity. Increasing $C$ to work for both primes yields $\delta\gg\epsilon^C$. For fixed relative width no logarithmic estimate is needed.

## Expanding the interval of available weights

Let $X=\sqrt R$, $Y=(1+\epsilon)X$ with $Y^2\le B$. For one of the primes and its trident, every Gaussian integer $z$ divisible by $a^{2m}$, with $|z|=n^2$ and
$$
 X(1-\delta)^m\le n\le Y,
 \tag{2}
$$
can be reached using only weights $\le Y$. Prove this by induction. The base $m=0$ is the initial annulus. If $n\ge X$ the claim is immediate. Otherwise multiply the trident by $-z/a^2$. The missing small vector is $z$. All three parents are divisible by $a^{2(m-1)}$. Their weights are $nb/a,nb/a,nd/a$, integers since $a^2\mid z$ implies $a\mid n$ by taking norms. They are at least $X(1-\delta)^{m-1}$, and at most $X(1+\delta)/(1-\delta)\le Y$ for $0<\epsilon\le1$ and $\delta\le\epsilon/4$. This proves the induction.

Choose, separately for each prime, $m=\lceil\log(1000)/\delta\rceil$. It follows that every vector of weight in $[X/1000,Y]$ divisible in both coordinates by $p^{2L_p}$ is available, where
$$
 L_p=km=O(\epsilon^{-(C+1)}).
$$
The statement does not require that all directions of a given length become free. Divisibility of the vector itself is used at every iteration.

## Passing from that interval to a fixed set

Build a finite binary tree of positive integer labels. Its root is 1. A node $\ell<X/6000$ has children $7\ell,13\ell$, and every other node is a leaf. For large $X$, every leaf $\ell$ satisfies
$$
 X/6000\le\ell<13X/6000 .
$$
The intended output at that node is $\ell^2 S$, which has weights between $6\ell$ and $68\ell$. These lie in $[X/1000,Y]$. Every leaf is of the form $7^u13^v$. If
$$
 \log(X/6000)>L_7\log 7+L_{13}\log 13,
 \tag{3}
$$
then either $u\ge L_7$ or $v\ge L_{13}$. In the former case every vector in $\ell^2 S$ has both coordinates divisible by $7^{2L_7}$, in the latter by $13^{2L_{13}}$. Thus (2) delivers all leaves. At each internal node apply (1) multiplied by $\ell^2$. Even including every starting vector, the weights needed are at most $884\ell<X$. This reaches $S$ and the three promised axis orbits at the root.

For fixed $\epsilon$, (3) holds for all sufficiently large $X$. To allow the stated shrinking width take $\epsilon=(\log R)^{-c}/3$ with $c=1/(2(C+1))$. Then $(1+\epsilon)^2\le 1+(\log R)^{-c}$ for large $R$ and the right side of (3) is $O(\sqrt{\log R})$. This proves (3) uniformly as required. In particular H reaches radius 36 and the barrier proves it is the minimum.

Finally G also permits collinear steps with weights $(a,b,c,d)$ satisfying $d^2-a^2=b^2+c^2$ and $a+d=b+c$. Use the rows
$$
 (3,6,6,9),\qquad (2,3,6,7),\qquad (1,2,2,3)
$$
in that order to supply each first entry from the last three. This reaches the fundamental mode. The result concerns the annular initial set and its actual iterated closure at the specified cutoff. It does not assert that the lower boundary is attainable at smaller widths than the sufficient bound, or that energy in an unforced solution must reach that boundary.


# How much frequency mismatch permits a cascade? {#sec-width}

This section uses elementary estimates, a finite replication certificate and the water-wave Hamiltonian through degree four. It uses none of the conditional inputs.

## Result and physical scope

Fix a depth $0<h<\infty$ in units where the fundamental wavenumber and gravitational acceleration are one. Consider two horizontal dimensions, pure gravity and the dispersion law
$$
 f(r)=\sqrt{r\tanh(hr)},\qquad f_\infty(r)=\sqrt r,\quad 0<r=|k|,\quad k\in\mathbb Z^2.
$$
Start with the full disk $D_R$ of nonzero modes of radius at most $R$. Allow a missing mode of a quartet if the other three are present and
$$
 k_1+k_2=k_3+k_4,\qquad
 |f(r_1)+f(r_2)-f(r_3)-f(r_4)|\le\delta.
 \tag{1}
$$
Call the rule G if this suffices and H if the quartic coefficient after removal of cubic terms must also be nonzero. For H use the time-one transformation specified in [the deep-water derivation](#sec-deep), with the finite-depth symbols in [the quartet example](#sec-quartet). We specify the off-resonance convention below. The choice matters away from exact resonance.

For each rule let $\delta_{\rm esc}$ be the infimum of nonnegative tolerances for which the closure on the full lattice is unbounded. Let $\delta_{\rm fill}$ be the infimum for which the closure contains all but finitely many lattice modes. These depend on $R,h$ and the rule. We also write $\delta_{\rm first}$ for the infimum for which even a single mode beyond $R$ becomes accessible.

**Theorem W.** For each fixed $h>0$ and for both rules,
$$
 \boxed{\displaystyle
 \lim_{R\to\infty}\frac{\log(1/\delta_{\rm first})}{R}
 =\lim_{R\to\infty}\frac{\log(1/\delta_{\rm esc})}{R}
 =\lim_{R\to\infty}\frac{\log(1/\delta_{\rm fill})}{R}
 =2h.}
$$
More precisely, for an absolute $c>0$ and all sufficiently large $R$ depending on $h$, put $L=R(1-\exp(-c\sqrt{\log R}))$. Then
$$
 \tfrac12\sqrt R\,e^{-2h(\sqrt R-1)^2}
 \ \le\ \delta_{\rm first}
 \ \le\ \delta_{\rm esc}
 \ \le\ \delta_{\rm fill}
 \ \le\ 8\sqrt R\,e^{-2hL}.
 \tag{2}
$$
The upper bound also suffices for the fraction of modes reached in the cutoff $D_B$ to tend to one as $B\to\infty$, with every step of the construction restricted to that cutoff. In particular **for every fixed $h>0$ and every positive tolerance, a sufficiently large finite disk gives asymptotic density one. At zero tolerance all sufficiently large disks are closed.** The latter assertion here concerns degree four and follows without any transcendence hypothesis.

The question of Zhang and Pan [[ZP22pre](#ref-ZP22pre)] is about exact cascades in deep water. Here we vary both depth and the allowed mismatch. [Nazarenko's discrete turbulence model](https://arxiv.org/pdf/nlin/0510054#page=4) compares a nonlinear resonance width to a grid spacing. This section treats an externally specified tolerance in (1). It does not identify that tolerance with a forcing amplitude. This is a result on the possible interactions and on a forced, truncated polynomial system, with no assertion of a turbulent spectrum or a spontaneous flux in the Euler equations.

## Every route out must use four large radii

Consider the first step leaving $D_R$, and sort the four radii as $1\le a\le b\le c_1\le R<d\le3R$. The letters here denote lengths, not fourth-root weights. All constants in this step can depend on the fixed depth. Momentum gives $d\le a+b+c_1$ and hence $c_1>R/3$. We need only consider mismatch at most $R^{-2}$.

For $r\ge1$, differentiation gives
$$
 f'(r)=\frac{\tanh(hr)+hr\,\operatorname{sech}^2(hr)}{2\sqrt{r\tanh(hr)}}\asymp_h r^{-1/2}.
$$
Distinct lattice radii $u<v$ have $v-u\ge1/(2v)$. Thus $f(d)-f(c_1)\gg_h R^{-3/2}$. Unless the pairing is $a,d$ against $b,c_1$ with $a<b$, the mismatch is already at least this large. With that pairing,
$$
 b^{-3/2}\ll_h f(b)-f(a)
 \le f(d)-f(c_1)+R^{-2}\ll_h b/\sqrt R .
$$
This forces $b\gg_h R^{1/5}$. We also need $a$ large. Since $b,c_1$ are large, the errors in replacing their frequencies by square roots are exponentially small in $R^{1/5}$. Using $d\le a+b+c_1$ and $b\le c_1$ gives
$$
 \sqrt a\ge f(a)
 \ge\sqrt b+\sqrt{c_1}-\sqrt{b+c_1}-\sqrt a-o(1)
 \ge (2-\sqrt2)\sqrt b-\sqrt a-o(1).
$$
Consequently $a\gg_h R^{1/5}$ as well. No near-zero mode can cause an exceptional sequence of first steps.

If the deep-water mismatch is nonzero, it is an algebraic integer in the field generated by four fourth roots of positive integers. The degree is at most $4^4=256$, and each conjugate has magnitude $\le4\sqrt{3R}$. Its nonzero norm gives the absolute lower bound $(4\sqrt{3R})^{-255}$. Since
$$
 \sqrt r-f(r)=\sqrt r\,e^{-2hr}(1+O(e^{-2hr})),
 \tag{3}
$$
the difference between the two mismatches, before taking their absolute values, is smaller than every fixed inverse power of $R$. The nonzero case therefore exceeds the proposed lower bound in (2).

The remaining possibility is an exact deep-water quartet. By the fourth-root argument in [the disk proof](#sec-deep), it is a scale quartet in a single fourth-power-free class $q$. In particular $a=\sqrt q\,n^2$, $b\ge\sqrt q\,(n+1)^2$. Thus $b-a\ge2\sqrt a+1$ and $a\le(\sqrt R-1)^2$. In (3) the other three corrections together are $o(\sqrt a\,e^{-2ha})$, uniformly in the quartet, by the separation and $a\gg_h R^{1/5}$. The mismatch is $(1+o(1))\sqrt a\,e^{-2ha}$. Since this expression without its error is decreasing for large $a$, (2) follows on the left.

## The coefficient convention

For signed legs $v_i=\epsilon_i k_i$, $w_i=\epsilon_i f(|k_i|)$ and $\epsilon=(1,1,-1,-1)$, write
$$
 \mu(r)=r\tanh(hr),\quad D_i=|k_i|^2/\mu(|k_i|),\quad
 P_{ij}=\mu(|v_i+v_j|).
$$
Use $F_{ij},G_{ij},A_{ij},U_{ij}$ from [the finite-depth coefficient calculation](#sec-quartet), with these signed legs. In detail, with $p=v_i+v_j$, $\nu=w_i+w_j$, $P=P_{ij}$, set
$$
 F_{ij}=p\cdot(v_i/w_i+v_j/w_j)-P\nu,\quad
 G_{ij}=-\frac{v_i\cdot v_j+\mu(|v_i|)\mu(|v_j|)}{w_i w_j},
$$
$$
 U_{ij}=\frac{F_{ij}-\nu G_{ij}}{\nu^2-P},\qquad A_{ij}=\nu U_{ij}+G_{ij}.
$$
Zero intermediate spatial modes are omitted. For nonzero intermediate modes the denominators do not vanish, by strict subadditivity. The coefficient used for H is nonzero exactly when $\mathcal R_h\ne0$, with
$$
 \mathcal R_h=
 \sum_{i<j}w_i w_j(D_i+D_j-P_{ik}-P_{i\ell})
 -\tfrac12\sum_{i<j}
 \left(G_{k\ell}A_{ij}+F_{k\ell}U_{ij}\right),
 \tag{4}
$$
where $k,\ell$ are the two remaining labels. The second sum includes **six** contractions, each with weight $1/2$. Away from exact resonance one cannot replace complementary contractions by one of them. Formula (4) follows from $H_4+\tfrac12dH_3(X_{K_3})$ without imposing frequency equality. This fixes a specific choice of coordinates before deleting any quartic terms.

Under a rotation and dilation of all vectors by a factor $\rho$, (4) is multiplied by $\rho^2$ with $h$ in the original formula replaced by $\rho h$. Thus on any fixed nondegenerate deep-water witness with nonzero coefficient, sufficiently large dilations have nonzero coefficient at fixed depth. A pair with zero spatial sum stays zero under these dilations, so its omitted contraction presents no problem.

## Reaching large modes from a thin annulus

It suffices for now to generate arbitrarily large modes in **each of the four residue classes modulo two in the two coordinates**. We do so by using exact deep-water quartets with every radius at least $L$. By (3) and monotonicity of $\sqrt r\,e^{-2hr}$ on this range, all have mismatch at most $8\sqrt R\,e^{-2hL}$ for large $R$.

Identify vectors with Gaussian integers. Fix an integer $s\ge2$ and put
$$
 b=s^2+1,\qquad a=b-s,\qquad d=b+s,\qquad \beta=s/b.
$$
The deep-water quartet
$$
 -a^2,\ d^2\quad\text{against}\quad b(2s+i(s^2-1)),\ b(2s-i(s^2-1))
 \tag{5}
$$
has frequencies $a,d,b,b$ and satisfies momentum. For every sufficiently large $s$ and sufficiently large minimum radius its scaled copies have nonzero (4), uniformly in $s$. To see this, divide the vectors by $b^2$ and take $s\to\infty$ and the rescaled depth to infinity. The limiting vectors are $-1,1,i,-i$. The direct sum in (4) tends to $-4$ and the three complementary pairs of contractions give $0,-1,-1$ after including their signs and weights. The pair sums tending to zero have limiting signed frequency sum of modulus two. Mixed pair sums have length tending to $\sqrt2$ and frequency sum tending to zero. Hence the denominators stay separated from zero. The replacement $\mu(r)\to r$ is uniform on bounded $r\ge0$, since $r(1-\tanh(Hr))=O(H^{-1})$ as $H\to\infty$. This proves the required uniformity. Fix a threshold $s_0$ for this purpose.

Suppose every vector divisible in both coordinates by an odd integer $P$ with radius in $[L,Y]$ is already present. If
$$
 ((1-\beta)/(1+\beta))^2 Y\ge L,
 \tag{6}
$$
then every vector divisible by $Pd^2$ with radius in $[L,Y(1+\beta)^2]$ is accessible. For a vector $z$ above $Y$ multiply (5) by the Gaussian integer $z/d^2$. Its three parents are divisible by $P$. Their lengths are between $|z|(a/d)^2$ and $|z|(b/d)^2$, within $[L,Y]$ by (6). Vectors at most $Y$ were already present. The integer $d=s^2+s+1$ is odd.

Begin with $P=1$ and $Y=R$. Set $u=\log(Y/L)$ and choose
$$
 s=\max(s_0,\lceil 8/u\rceil).
$$
Then $2\log((1+\beta)/(1-\beta))\le 8\beta\le u$, which gives (6). The new $u$ is $u+2\log(1+\beta)$. While $u$ is sufficiently small it increases by a factor at least $1+c_0$ for some absolute $c_0>0$, since $\beta\ge1/(2s)$. From any fixed positive value onward, only a bounded number of further steps is needed to reach $Y\ge C R$ for any prescribed fixed $C>1$. The final divisor satisfies
$$
 \log P=\sum 2\log d
 \le C_1(1+\log^2(1/u_{\rm initial}))
$$
for small $u_{\rm initial}$, since there are $O(1+\log(1/u_{\rm initial}))$ steps and each cost has that same upper bound. Choose the constant $c$ defining $L$ sufficiently small, after fixing $C$ below. Then $P\le R^{1/2}$ for all large $R$. The argument uses actual vectors throughout. Accessibility of one direction alone is never assumed to supply its whole circle.

Let $S$ be the full set of signed coordinate permutations of the 20 core vectors in the deep-water certificate (`verify/witness.mjs`). There is a derivation $S\to 9S$ of nonzero deep-water quartets. Let $r_-,r_+$ be the positive minimum and maximum radii among all vectors of this finite derivation, including the initial set. Choose $C>4r_+/r_-$. For each residue class $w\in(\mathbb Z/2)^2$ choose a Gaussian integer $\gamma$ divisible by $P$ with
$$
 2R/r_-\le|\gamma|\le3R/r_-,\qquad
 \gamma(338+169i)\equiv w\pmod 2 .
$$
Indeed $338+169i\equiv i$ is a unit modulo two, $P$ is odd, and the annular width in units of $2P$ tends to infinity. For instance fix the imaginary coordinate of $\gamma/P$ to have the required parity and value 0 or 1, then choose the real coordinate of the required parity. The set $\gamma S$ is available from the expanded interval. Its scaled replication, iterated at factors $9^j$, stays above $L$ and has nonzero coefficients for large $R$ by (4) and finiteness of the template. The vectors $9^j\gamma(338+169i)$ are unbounded and have the required residue. This proves the upper bound for escape.

## From escape to all sufficiently large modes

A positive tolerance permits short steps at large radii. In fact only low waves of radii $1,\sqrt2$ are needed. This section also applies directly at $h=\infty$ with $\mu(r)=r$.

Take one of the three displacements $\Delta$ or its negative, using the following two low vectors. For a negative displacement negate both low vectors.

| $\Delta$ | $p$ | $q$ |
|---|---|---|
| $(1,1)$ | $(1,0)$ | $(0,-1)$ |
| $(1,-1)$ | $(1,0)$ | $(0,1)$ |
| $(2,0)$ | $(1,1)$ | $(-1,1)$ |

Here $p-q=\Delta$, $|p|=|q|=T$ and $p\cdot q=0$. Put $n=(p+q)/|p+q|$ perpendicular to $\Delta$. For large $|K|$ consider
$$
 K+p=(K+\Delta)+q,\qquad K-q=(K+\Delta)-p.
 \tag{7}
$$
Both have frequency mismatch $|f(|K|)-f(|K+\Delta|)|=O_h(|K|^{-1/2})$. We show that at least one has nonzero coefficient (4) for $|u\cdot n|\ge1/5$ with $u=K/|K|$, once $|K|$ is sufficiently large. For G the coefficient argument may be skipped.

### An expansion for the two low-wave choices

Divide all vectors by $T$, so the effective depth is $hT$. Write
$$
 \begin{gathered}
 z=\sqrt{T/|K|},\quad l=p/T,\quad m=-q/T,\quad e=l+m=\Delta/T,\\
 W=\sqrt{\tanh(hT)},\quad X=u\cdot l,\quad Y=u\cdot m,\quad D=l\cdot m.
 \end{gathered}
$$
Use $W=1$ at infinite depth. For now retain $D$ as a variable. The signed spatial legs for both choices are $z^{-2}u,-z^{-2}u-e,l,m$. Signed low frequencies are $W,-W$ for the first and $-W,W$ for the second, after ordering the low slots. Let $J$ be half the difference of the two coefficients in this order after rescaling. We claim
$$
 J=\frac{2(X-Y)(W^4-D)}{W^3z}+O_h(z).
 \tag{8}
$$
For the tabulated choices $D=0$ and $X-Y=\sqrt2\,u\cdot n$, giving the desired nonvanishing.

To prove (8), the high frequencies can be replaced by $z^{-1}$ and $-z^{-1}\sqrt{|u+z^2e|}$ up to errors smaller than every power of $z$. The same applies to high or mixed intermediate multipliers, since all high magnitudes are $\asymp z^{-2}$. These replacements are uniform in $u$ for fixed $T,h$. The mixed denominators have leading terms $\pm 2W/z$. Reversal of all frequencies leaves (4) unchanged. Thus after replacement $J$ is the odd part in $z$. The split between the two high and the two low legs contributes zero to $J$ because each contraction there is unchanged under low reversal. Only terms with one high and one low slot contribute in the direct sum. Their large external and intermediate symbols cancel to leading order and the sum of their $z^{-1}$ coefficients is $2W(X-Y)$. For instance, put $P_0=\mu_{hT}(|e|)$ and $A=W^{-2}-P_0$. The parentheses in (4) for the positive high leg paired with $l$ and with $m$ have limits $A-Y$ and $A-X$, respectively. For the negative high leg paired with $l$ and with $m$ they have limits $A+Y$ and $A+X$, respectively. With the signed frequencies $(z^{-1},-z^{-1})$ of the high legs and $(W,-W)$ of $l,m$, the $z^{-1}$ coefficient is $W[(A-Y)-(A-X)-(A+Y)+(A+X)]=2W(X-Y)$.

For completeness the following calculation gives both orientations of the mixed contractions. A positive high leg paired with a positive low leg has high magnitude $z^{-2}+C+O(z^2)$, and projection of the high unit direction on the low unit vector $x+Hz^2+O(z^4)$. Write
$$
\begin{aligned}
 f_0&=x/W-W,& g_0&=-(x/W+W),& t_0&=1/W-xW,\\
 u_0&=x/W^2,& u_1&=(W^4+x^2)/(2W^3),&
 u_2&=(t_0-(W^2-x)u_1)/(2W).
\end{aligned}
$$
Use the following eight entries as a function of $(x,C,H,W)$,
$$
\begin{aligned}
 f&= f_0,& f'&= t_0+C f_0+H/W,\\
 g&= g_0,& g'&= Cg_0/2-H/W,\\
 v&=u_0,& v'&=u_2+Cu_0/2+H/W^2,\\
 b&=u_0,& b'&=u_2+W u_1+C u_0+H/W^2 .
\end{aligned}
$$
These are coefficients of $F$ at powers $-2,0$, of $G$ at $-1,1$, of $U$ at $-1,1$ and of $A$ at $-2,0$. Indeed for high magnitude $r$ and projection $x$ use $P=r+x+O(r^{-1})$ and $\nu=\sqrt r+W$. Then $F=r f_0+t_0+O(r^{-1/2})$, $G=\sqrt r\, g_0$, and division gives $U=\sqrt r\,u_0+u_1+u_2/\sqrt r+O(r^{-1})$. Substitute the expansions of the high magnitude and projection in these formulas and $A=\nu U+G$.

Use the entries at $(X,0,0,W)$ for the first pair. Denote by bars the entries at
$$
 (-Y,X+Y,(X+Y)Y-1-D,W).
$$
These are for the complementary pair after reversing both frequencies, by expanding the magnitude and direction of $-z^{-2}u-e$. Undoing the reversal negates $F,U$ and retains $G,A$. Both orientations therefore give, after averaging and before subtraction from the direct sum, the following coefficient at $z^{-1}$,
$$
 B(X,Y,W)=\tfrac12(\bar g b'+\bar g' b-\bar f v'-\bar f' v
                     +g\bar b'+g'\bar b-f\bar v'-f'\bar v).
$$
The worst possible pole is of order three, with coefficient $(\bar g b-\bar f v+g\bar b-f\bar v)/2=2XY/W^3$. The other split interchanges $X,Y$ and negates $W$, cancelling the cubic pole. Substituting the entries above gives
$$
 B(X,Y,W)+B(Y,X,-W)=2D(X-Y)/W^3.
$$
Subtracting from the direct sum proves (8). The expansions are uniform over the compact circle of directions because the mixed denominators multiplied by $z$ stay away from zero. The formulas can also be checked symbolically with `verify/verify-width.py`. An independent six-contraction check with rational Laurent series is in `verify/coefficient_series.py`.

### Lattice paths

The three unoriented directions of the displacements are separated by at least $45$ degrees. For every $u$ at least two of them have $|u\cdot n|\ge1/4$, since $2\arcsin(1/4)<45$ degrees. Every two steps form a basis of the lattice $\{(a,b):a+b\text{ even}\}$. Each step $(1,1)$ or $(1,-1)$ in either sign is either available directly or is the sum of two available steps. In the latter case the direction at the intermediate point differs by $O(1/|K|)$, so the $1/5$ condition still applies for large $|K|$. For fixed $\delta>0$ the mismatch bound in (7) also holds on that exterior region.

Thus all diagonal steps of unit coordinate increments are available outside a sufficiently large disk, with an intermediate deviation of at most two. Within each parity of the coordinate sum choose a reached mode at least twenty units of radius beyond this disk, possible by Section 7.4. Join it to any sufficiently far target of the same parity by radial segments and a circular arc staying between the two radii. Round the continuous path to the square grid spanned by $(1,1),(1,-1)$ translated to that parity class. A grid cell boundary crossing gives one step, and a corner crossing gives at most two. One can perturb the path by less than one to avoid following grid boundaries. Even after the two-step replacements every intermediate point is within ten of the continuous path. This also proves the cutoff assertion. Once $B$ exceeds the peaks of the two chosen derivations and their final radii by twenty, every target between a fixed inner radius and $B-20$ is reached inside $D_B$. The omitted boundary strip contains $O(B)$ lattice points by covering them with disjoint unit squares. The disk contains $\asymp B^2$ points. This completes (2) and the density limit.

### Deep water at arbitrarily small tolerance

**Theorem J.** At $h=\infty$ fix either rule and let $s_*$ be its threshold in Theorem D. There exists $\delta_0>0$ such that for every $0<\delta<\delta_0$ the least initial disk radius yielding unbounded closure is exactly $s_*$. At or above $s_*$, *every* positive tolerance gives cofinite closure and cutoff density tending to one. At tolerance zero, even the unbounded closures have density zero.

To prove this, start below $s_*$. The closure of the entire strict disk under the exact rule is a fixed finite set. There are finitely many triples from this set, each with one candidate output by momentum. Among exits that meet the coefficient rule no mismatch is zero. Their positive minimum, or any positive number when there are no such exits, gives a suitable $\delta_0$.

At $s_*$ the exact replications already supply unbounded sequences in both parities. For G use the axis weights 3 and 4 multiplied by powers of 3. For H use $(338,169)$ and $(128,64)$ multiplied by powers of 9. In each case $D_{s_*}$ includes the two low circles in (7). The argument just given applies directly with $W=1$. Finally, at zero tolerance there are only finitely many fourth-power-free classes from any fixed initial disk. Each contributes $O(\sqrt B)$ distinct radii in $D_B$ and any one circle has $O(B)$ lattice points by fixing the horizontal coordinate. Even this elementary bound yields $O_s(B^{3/2})$ points and density tending to zero.

## A dynamical interpretation and its limitations

In a Galerkin cutoff keep the diagonal linear Hamiltonian and only two-against-two quartic terms obeying (1), with their cubic-elimination coefficients given by (4). This is a specified polynomial model. All terms are paired with their complex conjugates and retain the common phase symmetry. Allow arbitrary piecewise constant complex additive controls on $D_R$. The proof of [Theorem C](#sec-control) applies also with the diagonal linear drift. The latter preserves each coordinate space and the norm. In the rescaled fast-translation step it contributes $O(\tau^{2/3})$ on compact sets for a pulse of duration $\tau$ and displacement scale $\tau^{-1/3}$. All other steps are unchanged. The smallest invariant coordinate space and the exactly reachable space at every prescribed positive time are therefore the H closure in that cutoff.

Below the left side of (2) no exterior coordinate can be excited in this model for large $R$. At the tolerance on the right the fraction of controllable modes tends to one. Neither the control amplitudes nor the time needed without such controls are bounded by this argument. The nonzero-coefficient test concerns the specified normal variables and convention. The result for G uses only momentum, frequencies and the geometry of the permitted quadruples.


# A uniquely tuned quartet and the space of all frequency relations {#sec-quartet}

Theorem I below is unconditional. Theorem L and the rigidity lemma are **conditional on input S** (Section [12](#sec-inputs)).

## One example

Take a square periodic domain, use wavenumber units with lattice $\mathbb Z^2$, put $g=1$, and take zero surface tension. Write $w_r(h)=\sqrt{r\tanh(hr)}$ for the frequency at radius $r$. Consider the four traveling modes
$$
 a=(-1,1),\qquad b=(3,1),\qquad c=(-1,0),\qquad d=(3,2).
$$
Their incoming and outgoing momenta are both $(2,2)$. Their radii in order are $\sqrt2,\sqrt{10},1,\sqrt{13}$. Define
$$
 f(h)=w_{\sqrt2}(h)+w_{\sqrt{10}}(h)-w_1(h)-w_{\sqrt{13}}(h).
$$

**Theorem I.** There is precisely one $h_*>0$ for which $f(h_*)=0$. In these units
$$
 0.119474205615703228<h_*<0.119474205615703229.
$$
In the exact quartic resonant Hamiltonian the four modes form an invariant coordinate subspace, and energy can flow between their radii. These statements have two elementary interval checks below.

**Theorem L (conditional on input S).** Every finite linear relation with algebraic coefficients among the distinct positive shell frequencies of the *whole lattice* at $h_*$ is a scalar multiple of $f(h_*)=0$. This applies at arbitrary order. No other shell can change its total resonant action. The coordinate subspace of these four vectors stays invariant under every translation-invariant exactly resonant Hamiltonian polynomial, including higher-degree ones. Input S is Theorem 1.1 of [[OAI-S](#ref-OAI-S)]. No $abc$ statement is used in this part.

This separates three questions. A geometric crossing needs a zero of $f$. A dynamical exchange requires a nonzero coefficient. The exclusion of all other radial frequency relations is an arithmetic assertion about infinitely many modes and orders.

## Rigidity for three or more squarefree families

The following more general statement proves the arithmetic part. Let $Q$ be positive definite with rational entries and $P$ a polynomial with algebraic coefficients positive at the positive radii. Define $\omega_r=\sqrt{P(r)\tanh(hr)}$ for fixed $0<h<\infty$. Choose a positive integer $D$ with $D^2 Q$ integral. Every radius then has the unique form $r=n\sqrt{j}/D$ for $n\ge1$ and $j$ positive squarefree. A family means all radii with the same $j$. This is the squarefree part of the **squared length**, distinct from the fourth-power-free classification used at infinite depth.

**Lemma (rigidity; conditional on input S).** If there is a nonzero algebraic-coefficient linear relation among the frequencies, every nonzero relation uses exactly the same finite set of families. If that set has at least three members, the space of all relations over $\overline{\mathbb Q}$ has dimension one. The conclusion in the last sentence also holds if we allow a constant term in addition to a relation already known to use at least three families.

**Proof.** Write $K=\overline{\mathbb Q}$ and $X_j=\exp(2h\sqrt j/D)$. For every finite family set $J$, S implies
$$
 \operatorname{trdeg}_{K} K(X_j:j\in J)\ \ge\ |J|-1 .
 \tag{1}
$$
Indeed the square roots of distinct squarefree integers are rationally independent by the square-class argument, and the arguments of the exponentials are algebraic over $K(h)$, which has transcendence degree at most one. A frequency from family $j$ is
$$
 \sqrt{P(n\sqrt j/D)}\ \sqrt{\frac{X_j^n-1}{X_j^n+1}}.
$$
When $X$ is transcendental over $K$, the radicals indexed by positive $n$, together with 1, are linearly independent over $K(X)$. Their square classes are those of the nonconstant squarefree polynomials $X^{2n}-1$ and the trivial class. These are distinct, since the degrees differ and the polynomials are squarefree. Consequently a nonempty linear combination from one family with nonzero algebraic coefficients is a nonconstant element of an algebraic extension of $K(X)$. The variable $X$ is algebraic over the field generated by that element, by the transcendence-degree formula.

Let $J$ be the family support of a relation, and group its terms as $\sum_{j\in J} F_j=0$. Each $X_j$ is algebraic over the field generated by the other variables in $J$. This is automatic for algebraic $X_j$. Otherwise apply the preceding observation to $F_j=-\sum_{i\ne j} F_i$. Hence (1) is an equality, and removal of any one variable leaves an algebraically independent set. By applying (1) to any finite enlargement of $J$, all variables added from outside $J$ are algebraically independent over $K(X_j:j\in J)$. A second relation cannot contain such a variable, and it cannot be supported on a proper subset of $J$. The same argument permits a constant on the right hand side.

Suppose now $|J|\ge3$. In particular each $X_j$ is transcendental and every pair is algebraically independent. Adjoin the radical terms occurring in two relations to the field of the $X_j$. This is a finite algebraic extension. In characteristic zero its differentials over $K$ are spanned by the $dX_j$ and have dimension $|J|-1$. Explicitly, choose all but one of the variables as a transcendence basis. Their partial derivatives extend uniquely through finite algebraic extensions by differentiating the minimal polynomial, whose derivative is nonzero. The differentials of the basis remain independent, and every other differential is a linear combination of them.

For $\sum F_j=0$ and a second relation $\sum G_j=\text{constant}$, differentiation gives the two vectors of coefficients $(F'_j)$ and $(G'_j)$ of a dependence among the $dX_j$. Here $F'_j$ is ordinary algebraic-function differentiation with respect to $X_j$. It is nonzero because $F_j$ is nonconstant in characteristic zero, and similarly for $G_j$. The space of dependences is one-dimensional, so $G'_j/F'_j=\lambda$ is independent of $j$. The ratio belongs to the algebraic closure of $K(X_j)$ for every $j$. Its common value must be in $K$, since a transcendental common value would make two independent variables algebraic over the same field of transcendence degree one. Thus each $G_j-\lambda F_j$ is a constant in $K$. Univariate radical independence including 1 forces each of these constants to be zero and the coefficients to agree up to $\lambda$. This proves the lemma.

**Density consequence (conditional on input S).** Fix any $m\ge3$ particular radii from distinct families, in increasing order $r_1<\cdots<r_m$. There is a countable dense set of positive depths where the unique relation up to scaling is supported on exactly those radii. To see this consider
$$
 A(h)=\sum_{i<m}\frac{\omega_{r_i}(h)}{\omega_{r_m}(h)}.
$$
Its summands are strictly increasing since $\partial_h\log\omega_r=r/\sinh(2hr)$ strictly decreases in $r$. For every rational $p/q$ in its range, in lowest terms, the unique inverse image satisfies
$$
 q\sum_{i<m}\omega_{r_i}=p\,\omega_{r_m}.
$$
Every open depth interval therefore contains such a depth, with arbitrarily large denominator if desired. The rigidity lemma applies at each one, so the least possible total absolute weight of a nonzero integer relation there is $(m-1)q+p$. Doubling the displayed relation permits momentum matching by taking opposite wavevectors in pairs. This last construction is kinematic and asserts no nonzero coefficient at its possibly very high degree.

Conversely the depths carrying any rational linear relation form at most a countable set. For each nonzero finite list of rational coefficients, the frequency sum as a function of depth is real analytic and not identically zero. If its infinite-depth limit vanishes, the first nonzero correction from the smallest supported radius is a nonzero multiple of $e^{-2hr_{\min}}$ as $h\to\infty$. The zero set is discrete on the open half-line. There are only countably many lists. The countability argument uses none of the conditional inputs.

## Verifying the example

The shallow-water sign is negative because
$$
 \lim_{h\downarrow0} f(h)/\sqrt h=\sqrt2+\sqrt{10}-1-\sqrt{13}<0.
$$
The deep-water sign is positive since $2^{1/4}+10^{1/4}-1-13^{1/4}>0$. Both signs can be checked by squaring or by rational root bounds. Below are more precise checks that also prove uniqueness.

### Depth and uniqueness

The program `verify/verify-depth.mjs` encloses the values at both stated endpoints, and encloses the derivative throughout the interval using
$$
 w'_r(h)=\frac{r^2-w_r(h)^4}{2w_r(h)}.
$$
At the lower endpoint $f<0$, and at the upper endpoint $f>0$. Throughout the interval $0.152<f'<0.153$. Thus it contains exactly one zero. Shifting the interval one unit in the last decimal place to the right invalidates the bracket, as checked in the program.

For global uniqueness note that $w_r(h)$ increases, $w_r(h)/\sqrt h$ decreases from $r$, and $w'_r(h)$ decreases. The middle assertion follows from strict decrease of $\tanh x/x$, and the last follows from the formula above. The separate program `verify/verify-unique-depth.mjs` bounds each term at the two ends of every cell, using the unfavorable endpoint for each sign. The following grid uses units of $10^{-4}$.

| Left | Right | Step | Test on every cell |
|---:|---:|---:|---|
| 0 | 1000 | 10 | $f(h)/\sqrt h<0$ with the continuous extension at zero |
| 1000 | 1500 | 2 | $f'(h)>0$ |
| 1500 | 2500 | 5 | $f(h)>0$ |
| 2500 | 4500 | 25 | $f(h)>0$ |
| 4500 | 12500 | 100 | $f(h)>0$ |

For $h\ge1.25$, the positive terms at $1.25$ exceed the absolute sum of the two negative terms even at infinite depth. This final inequality is also checked. The 710 cells and the tail cover all positive depths.

### Nonzero interaction

The finite-depth expansion is stated by Craig, Guyenne and Sulem in [§3.2 of their Hamiltonian treatment](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/0/6223/files/2022/03/WM10.pdf#page=7). The following direct derivation fixes the convention. For a flat-surface trace $u$ of a harmonic potential with reflecting bottom at $-h$, its first three vertical derivatives at zero are $Mu,D^2u,D^2Mu$, where $D$ has symbol $r$ and $M$ has symbol $\mu(r)=r\tanh(hr)$. This follows by extending each mode by $\cosh(r(z+h))/\cosh(rh)$. Taylor expansion of the potential on $z=\eta$ gives
$$
 \xi=u+\eta Mu+\tfrac12\eta^2 D^2u+O(\eta^3).
$$
Invert to obtain $u=\xi-\eta M\xi+\eta M\eta M\xi-\tfrac12\eta^2D^2\xi+O(\eta^3)$. The normal derivative with the surface Jacobian included is $(1+|\nabla\eta|^2)\partial_z\phi|_{z=\eta}-\nabla\eta\cdot\nabla\xi$. Substitution gives the first two nonlinear operator terms
$$
 -\nabla\cdot\eta\nabla-M\eta M,\qquad
 M\eta M\eta M-\tfrac12(D^2\eta^2 M+M\eta^2D^2).
$$
In the second identity the product rule combines the terms involving $D^2=-\Delta$ on the left. Thus in the derivation of [the deep-water coefficient](#sec-deep), replace every occurrence of the flat Dirichlet–Neumann multiplier $D$ by $M$, **keeping each $D^2$ equal to $-\Delta$**. The dispersion is strictly increasing with $\omega(r)/r$ strictly decreasing, so the three-wave denominators are nonzero for nonzero intermediate and external wavevectors.

In detail, let $v_i,w_i$ be the signed vectors and frequencies as there, put $\mu_i=\mu(|v_i|)$, $D_i=|v_i|^2/\mu_i$ and $P_{ij}=\mu(|v_i+v_j|)$. Use (2) of Section 3 with $P=P_{ij}$ and
$$
 F_{ij}=p\cdot(v_i/w_i+v_j/w_j)-P\nu,\qquad
 G_{ij}=-(v_i\cdot v_j+\mu_i\mu_j)/(w_iw_j).
$$
Then the exchange part of (3) is unchanged in form, and the direct part is
$$
 \sum_{i<j} w_iw_j(D_i+D_j-P_{ik}-P_{i\ell}).
$$
At the root the resulting polarized number satisfies
$$
 -204.024<\mathcal R<-204.023 .
$$
The normalization is for a unit surface elevation on each labeled leg. Nonvanishing is independent of canonical linear leg factors.

For the independent projection calculation set $K$ to the target vector and use $R=\mu(|K|)$ in the formulas for $F_3,G_3$ in [Section 3](#sec-deep). In products with the intermediate symbol or in a quadratic numerator, use $\mu_\ell$ in place of the deep length $r_\ell$. In the direct cubic terms the expressions in parentheses are $P_{\ell i}+P_{\ell j}-D_\ell-D_{\rm out}$ and $P-D_i$, $P-D_j$. This distinguishes $D^2$ from $M^2$. The second test projects onto the other outgoing leg, with the incoming legs interchanged. At an exact resonance the polarized coefficient is $(F_3-\omega_{\rm out}G_3)/\omega_{\rm out}$, by projection onto the incoming and outgoing linear modes. Equivalently this identity follows by substituting (2) in (3) and using $w_1+w_2+w_3=\omega_{\rm out}$. The second test independently certifies the nonzero projection. The two expressions need only agree at the root.

Both tests also enumerate all ordered triples from the four modes. Of the $4^3$ triples, 28 would produce an external nonzero wavevector by momentum. In every one of the 28 cases the frequency mismatch interval excludes zero. The first check directly evaluates the triples and the second matches pair sums. Therefore the four-mode coordinate plane is invariant for the exact quartic equations independently of S.

**Arithmetic used in the checks.** One verifier encloses $e^x$ by the positive series through degree 48 and twice the next term for the upper remainder. The other encloses $e^{-x}$ by its odd and even Taylor polynomials of degrees 47 and 48, using nested evaluation. In the local checks $0\le x\le4$ and in the global checks $0\le x\le10$. The positive tail has ratio at most $10/50$, and the alternating tail decreases in absolute value. Both arguments give rigorous enclosures. One implementation uses units $2^{-112}$, the other $10^{-42}$. All divisions and square roots round outwards with integers. The raw local intervals are in `verify/depth-enclosures.json`. Run

~~~sh
node verify-depth.mjs
node verify-unique-depth.mjs
~~~

## From a frequency relation to motion

Assuming S, the four distinct squarefree families $2,10,1,13$ in the displayed relation trigger the rigidity lemma. Write $\rho=(1,1,-1,-1)$, extended by zero to all other radii. In any resonant monomial the shell count difference is an integer multiple of $\rho$. Thus every other shell action commutes with it. If a term could generate a fifth vector $e$ from the four modes, its Hamiltonian monomial would have exactly one external slot. A new radius is impossible. If $e$ is on one of the four radii, replace it by the listed vector on that radius. The signed momentum of the resulting list is a multiple of $a+b-c-d=0$, by the count condition. Subtract the original momentum equality. It forces the single replacement to be identical, a contradiction. This proves invariance to all orders for exactly resonant translation-invariant polynomials.

This proves Theorem L. For the quartic system, unconditionally, this argument can be replaced by the 28 explicit exclusions. On the four modes the Hamiltonian has the form
$$
 H=H_{\rm diag}(|z_a|^2,|z_b|^2,|z_c|^2,|z_d|^2)
   +Tz_a z_b\bar z_c\bar z_d+\overline{Tz_a z_b\bar z_c\bar z_d},\qquad T\ne0 .
$$
Indeed the four vectors are the vertices of a nondegenerate parallelogram, so the only nontrivial pair-sum equality inside them is the given one. Start with $z_a z_b z_c\ne0$ and $z_d=0$. Then
$$
 \dot z_d(0)=-iT z_a(0)z_b(0)\overline{z_c(0)},\qquad
 |z_d(t)|^2=|T z_a(0) z_b(0) z_c(0)|^2t^2+O(t^3).
$$
The other actions change in the proportions fixed by $\rho$. The outgoing mode of largest radius gains energy. The three independent linear combinations of actions orthogonal to $\rho$ commute with the Hamiltonian and with one another. The quartic Hamiltonian is independent of these combinations wherever its derivative in the active phase is nonzero, giving the elementary one-degree-of-freedom reduction after the three phase symmetries.

Multiplying all four vectors by an integer $L>0$ and replacing $h_*$ by $h_*/L$ rescales every frequency by $\sqrt L$ and the polarized coefficient by $L^2$. The family indices remain unchanged. This gives examples at arbitrarily large radii as the depth decreases, so the finite exception list cannot be bounded uniformly over all positive depths.


# Finitely many exceptional wave shells at every positive finite depth (conditional on S and B) {#sec-depth}

**Everything in this section is conditional on inputs S and B, except the remark on algebraic data at the end of Step 1 and the example in the last subsection** (Section [12](#sec-inputs)), which are unrefereed preprints. We do not establish those inputs. See [Section 8](#sec-quartet) for an explicit exchange of energy, and [Section 11](#sec-shear) for a one-dimensional extension. We do not claim that Theorem F answers a question posed in the literature; the closest earlier discussion we know is Kartashova's Remark 2 cited at the end of this section.

## The statement

Let $Q$ be any fixed real symmetric positive definite $d\times d$ matrix, $d\ge1$. Write
$$
 \mathcal L_Q=\{\sqrt{k^T Qk}:0\ne k\in\mathbb Z^d\}
$$
for the set of *distinct* radii of its Fourier lattice. Fix $0<h<\infty$, and let $P$ be a real polynomial positive on $\mathcal L_Q$. Define
$$
 \omega_r=\sqrt{P(r)\tanh(hr)}.
$$
Finite-depth gravity and capillary waves give $P(r)=gr+\sigma r^3$ with $g,\sigma\ge0$ and $g+\sigma>0$. The general polynomial statement is mathematical. The water-wave interpretation uses the corresponding fluid model, including one or two horizontal dimensions.

**Theorem F (conditional on inputs S and B).** For every such choice of real parameters there exists a finite $E\subset\mathcal L_Q$ such that
$$
 \sum_{r\in\mathcal L_Q} c_r\omega_r=0,\quad
 c_r\in\mathbb Q,\quad \#\operatorname{supp}c<\infty
 \quad\Longrightarrow\quad
 \operatorname{supp}c\subseteq E.
 \tag{F}
$$
The order of the relation and the size of its coefficients are unrestricted. There is no deletion of a measure-zero parameter set. No uniform bound as the parameters vary is asserted.

For a resonant Hamiltonian monomial $z^\alpha\bar z^\beta$, the difference between its two multiplicities on a shell is
$$
 c_r=\sum_{k:\,|k|_Q=r}(\alpha_k-\beta_k).
$$
The frequency condition is exactly the hypothesis in (F). For every $r\notin E$ each monomial is invariant under multiplying that entire shell by $e^{i\theta}$. Equivalently the shell action
$$
 J_r=\sum_{|k|_Q=r}|z_k|^2
$$
Poisson commutes with every resonant monomial. Thus for any finite resonant Hamiltonian polynomial every such action is conserved. At the level of a formal normal form the conclusion is coefficientwise. A finite seed can activate only its own radii and those in $E$, since a new radius would occur in the single missing slot. Each radius contains finitely many lattice vectors by positive definiteness. The result is valid even without imposing momentum in (F).

For real resonant polynomial flows, $H_2=\sum_r\omega_r J_r$ is conserved. It controls the finitely many remaining actions. For example, in every finite truncation, with $\langle r\rangle=(1+r^2)^{1/2}$,
$$
 \sum_r\langle r\rangle^{2s}J_r(t)
 \le \sum_{r\notin E}\langle r\rangle^{2s}J_r(0)
 +\left(\max_{r\in E}\frac{\langle r\rangle^{2s}}{\omega_r}\right)
 \sum_{r\in E}\omega_r J_r(0),
$$
where the last term is zero for empty $E$. This is a bound for the exact resonant reduction. An estimate on small nonzero divisors, on a normal-form remainder or on the full water-wave equation needs additional analysis.

## Inputs and what they contribute

* **S.** For every finite list of rationally independent complex numbers $z_1,\ldots,z_m$, the transcendence degree of the field generated over $\mathbb Q$ by the numbers and their exponentials is at least $m$. This is the case of rationally independent entries of Theorem 1.1 of [[OAI-S](#ref-OAI-S)].
* **B.** For a fixed number field $K$, a fixed finite set $S_0$ of places containing the archimedean places and $\eta>0$, any $S_0$-unit $x\ne1$ satisfies
$$
 \sum_{\mathfrak p\notin S_0:\,v_{\mathfrak p}(x-1)>0}
 \frac{\log N\mathfrak p}{[K:\mathbb Q]}
 \ \ge\ (1-\eta)\,\mathrm h(x)-O_{K,S_0,\eta}(1).
 \tag{B}
$$
Here $\mathrm h$ is absolute logarithmic height and $v_{\mathfrak p}$ is the integral valuation. Apply Theorem B of [[OAI-B](#ref-OAI-B)] (moving binary forms) with $r=3$ to the squarefree form $XY(X+Y)$ at $(x:-1)$; the derivation is in Section [12](#sec-inputs). Outside $S_0$ the factors $X,Y$ are units. The omitted finite places have bounded total weight. The fixed-number-field scope here is essential.

The source preprints attribute both statements to a method they call arithmetic tensor geometry. We use only the two stated consequences. A check of the integer $abc$ inequality alone would not validate the number-field application (B).

Two earlier inputs are used in the proof. Ruyong Feng's [Definition 2.1 and Theorem 2.16, arXiv:1708.07944v5](https://arxiv.org/pdf/1708.07944#page=10) allow a specialization of any finitely generated $\overline{\mathbb Q}$-subalgebra $A\subset\mathbb C$ into $\overline{\mathbb Q}$ which is injective on each of finitely many specified finitely generated subgroups of $(A,+)$ and $(A^\times,\cdot)$. Indeed, use the irreducible affine variety with coordinate ring $A$, take the subgroups inside the ring and intersect their basic open conditions as in [§2](https://arxiv.org/pdf/1708.07944#page=4). The theorem gives a dense set of algebraic points in this intersection. We only need one. Corvaja and Zannier's [Corollary 1 and (1.3), arXiv:math/0311030v2](https://arxiv.org/pdf/math/0311030#page=2) give the common-divisor estimate specified in Step 4 below.

## Proof

**A square-root observation.** In a field $L$ of characteristic zero, adjoin the square roots of a finite collection of nonzero elements. The resulting finite Galois group acts on each square root by a character with values $\pm1$. Two characters agree exactly when the quotient of the two radicands is a square in $L$. Therefore radicals belonging to distinct square classes are linearly independent over $L$, counting $1$ for the trivial class. This holds even when the square classes are dependent as vectors over $\mathbb F_2$. One proof is to take a shortest relation, act by a group element distinguishing two characters and subtract the appropriate multiple of the relation.

### Step 1. The exceptional radii lie in a finite-dimensional rational space

Let $F$ be the field over $\mathbb Q$ generated by the entries of $Q$, $h$, and the coefficients of $P$. Its transcendence degree $t$ is finite and the radii are algebraic over $F$. Choose a rational basis $(b_i)$ of the span of all radii from the radii themselves. Put $a_i=e^{2hb_i}$. For a finite index set $I$, input S on $2hb_i$ gives
$$
 0\le |I|-\operatorname{trdeg}_F F(a_i:i\in I)\le t.
$$
Choose a finite $I_0$ attaining the maximum integer on the left, including the option $I_0=\varnothing$. Maximality applied to $I_0\cup J$ shows that every finite set indexed by $J$ outside $I_0$ is algebraically independent over the algebraic closure $L$ of $F(a_i:i\in I_0)$ in $\mathbb C$. Set $V=\operatorname{span}_{\mathbb Q}\{b_i:i\in I_0\}$.

Consider any finite relation. Clear the finitely many denominators in its basis coordinates by a positive integer $D$. For the external indices that occur, $X_i=e^{2hb_i/D}$ are algebraically independent over $L$. Each $a_r=e^{2hr}$ is $c_rX^{v_r}$ with $c_r\in L^\times$ positive, $v_r$ an integer vector, and $v_r=0$ exactly on $V$. Here $c_r$ is a monomial coefficient, unrelated to the coefficients of (F). If $r\in V$, $\omega_r\in L$. Otherwise, over the rational function field $L(X)$,
$$
 \omega_r^2=P(r)\frac{a_r^2-1}{(a_r+1)^2}
$$
has the square class of $c_r^2X^{2v_r}-1$.

Each of those Laurent binomials is a squarefree nonunit. A logarithmic derivative in a variable with nonzero exponent is a unit in the Laurent ring, ruling out a repeated factor. Two equal square classes would have identical irreducible supports in this unique factorization domain. They would therefore be associates. Comparing the two exponents and the ratio of coefficients yields either $v_s=v_r$, $c_s^2=c_r^2$ or $v_s=-v_r$, $c_s^2=c_r^{-2}$. Evaluating gives $e^{4hs}=e^{4hr}$ or $e^{4hs}=e^{-4hr}$. For distinct positive radii neither is possible. The square-root observation eliminates every radius outside $V$ from the relation.

If $Q,h,P$ have algebraic data, $t=0$ and $E$ can be empty. This case also follows from the classical Lindemann–Weierstrass theorem without S or B, by expanding any polynomial in the exponentials into a linear combination at distinct algebraic arguments.

### Step 2. A common denominator in the exceptional space

Write $b_1,\dots,b_m$ for the selected basis of $V$, returning immediately if $m=0$. A priori the coordinates of the infinitely many possible radii in $V$ are rational and could have varying denominators. We show that
$$
 r=\frac1{D_0}\sum_{j=1}^m n_j b_j,\qquad n_j\in\mathbb Z,
 \tag{2}
$$
with one fixed $D_0$ for every such radius.

Use Feng's specialization on the algebra generated over $\overline{\mathbb Q}$ by $Q_{ij}, b_j$, preserving the additive subgroup generated by the $b_j$. The images $b'_j$ are rationally independent by clearing denominators. All images of these finitely many generators lie in one number field $K_0$. If $r=\sum z_j b_j$, $z_j\in\mathbb Q$, then $r'=\sum z_j b'_j$ satisfies $(r')^2=k^TQ' k$. Choose a single integer $C>0$ clearing the denominators of all $Q'_{ij}$. Thus $(Cr')^2$ is an algebraic integer and so is $Cr'$, by integrality. In an integral basis of $K_0$, the matrix whose columns are $C b'_j$ has a rational left inverse by independence. Applying this inverse to the integer column for $Cr'$ bounds the denominators of all $z_j$ by a common denominator. The coordinates are those of the original radius. This proves (2) without a rationality assumption on the torus.

### Step 3. A single arithmetic specialization preserves every candidate relation

Let $u_j=e^{2hb_j/D_0}$. These are multiplicatively independent since $h>0$ and the $b_j$ are rationally independent. Write $a_r=u^n$ as in (2) and express $P(r)$ as a polynomial $P_0(n)$ of the integer coordinates. Use a **new** specialization of the algebra over $\overline{\mathbb Q}$ generated by all $u_j^{\pm1}$ and the coefficients of $P_0$, preserving both the multiplicative subgroup generated by $u_j$ and the additive subgroup generated by the polynomial coefficients. It follows that the specialized generators $U_j$ remain multiplicatively independent and the specialized values $p_n$ of $P_0(n)$ are nonzero for every lattice radius under consideration.

These finitely many generators and coefficients after specialization belong to one number field $K$. Enlarge a fixed finite set of places $S_0$ to contain the archimedean ones and make each $U_j$ an $S_0$-unit. The specialized $A_n=U^n$ cannot be $\pm1$ for a nonzero $n$. Set $x_n=A_n^2$. Distinct radii have distinct coordinate vectors, so the $x_n$ are distinct as well. We have
$$
 H_n=\mathrm h(x_n)\asymp\|n\|,\qquad
 \mathrm h(p_n)=O(\log(2+\|n\|)).
 \tag{3}
$$
For the first assertion use the vector of logarithms of normalized absolute values at $S_0$. Its values on the generated group form a discrete subgroup, since bounded logarithms give bounded height and a number field contains only finitely many numbers of bounded height. The kernel on the group is trivial, since a kernel element has bounded-height powers and hence is a root of unity. A discrete subgroup with a free basis has real-linearly independent basis vectors. Indeed, if the real span has dimension $e<m$, then the $(N+1)^m$ distinct log vectors from integer coordinates in $[0,N]^m$ would lie in a ball of radius $O(N)$ in dimension $e$, contradicting uniform separation. Height is proportional to the sum of absolute logarithms by the product formula. This proves the claimed comparison. The second estimate follows from the standard sum and product height inequalities for a fixed polynomial.

The specialization need not act on the individual square roots. For a candidate relation $\sum_i d_i\sqrt{Y_i}=0$, take the product of $\sum_i \epsilon_i d_i\sqrt{Y_i}$ over all independent signs $\epsilon_i$. It is a polynomial in the $Y_i$ with rational coefficients and it vanishes. Here $Y_i=P(r_i)(a_{r_i}^2-1)/(a_{r_i}+1)^2$. Clear denominators and apply the same specialization. The denominators remain nonzero. At least one sign choice must then give a relation between square roots over an algebraic closure of $K$, with the **same nonzero support**. Thus it suffices to separate the square classes in $K$ of
$$
 D_n=p_n(x_n-1).
$$

### Step 4. Separate all but finitely many square classes

Put $w_{\mathfrak p}=\log N\mathfrak p/[K:\mathbb Q]$ and fix $\eta=1/16$. By (B) the support weight of $x_n-1$ outside $S_0$ is at least $(1-\eta)H_n-O(1)$. Its weight with multiplicities is at most $\mathrm h(x_n-1)\le H_n+\log 2$. Hence the primes at which $v_{\mathfrak p}(x_n-1)=1$ have total weight at least
$$
 (1-2\eta)H_n-O(1).
 \tag{4}
$$
Indeed twice the support weight minus the total multiplicity is a lower bound for the simple weight. Removing primes dividing the numerator or denominator of $p_n$ costs at most $2\mathrm h(p_n)$.

Compare distinct coordinate vectors $n,m$ with $H=H_n\ge H_m$. The common support weight of $x_n-1$ and $x_m-1$ outside $S_0$ has two bounds.

1. If $x_n,x_m$ are multiplicatively independent, apply Corvaja–Zannier (1.3) to the finitely generated product group generated in each coordinate by the $U_j$. At a common prime outside $S_0$ the negative logarithm contributes at least $w_{\mathfrak p}$ in absolute value. Dropping other nonpositive summands therefore gives common weight $\le\eta H$ outside finitely many pairs. The exceptional pairs have bounded $H$.
2. Otherwise $n,m$ are rationally proportional. Since the corresponding original radii in (2) are positive, the proportionality factor is positive. Write $n=av$, $m=bv$ with $v$ primitive, $a>b>0$ by the height ordering, and $z=U^{2v}$. Any common prime outside $S_0$ divides $z^{\gcd(a,b)}-1$, by taking orders in the residue field. Its support bound is at most $\gcd(a,b)\,\mathrm h(z)+\log2\le H/2+\log2$, since $\gcd(a,b)$ is a proper divisor of $a$.

Remove these common primes from (4), as well as the numerator and denominator primes of **both** $p_n,p_m$. The latter cost $O(\log(2+H))$ by (3). The remaining weight is at least $3H/8-O(\log(2+H))$, positive for all sufficiently large $H$. At any remaining prime $D_n$ has valuation one and $D_m$ valuation zero. Thus $D_n$ is nonsquare and its class differs from that of $D_m$. Nonsquareness on its own follows directly from (4) and (3), including the case of a singleton.

The prime used may depend on the pair. The square-root observation needs distinct characters, so pairwise separation suffices. There is a single height threshold above which every class is nontrivial and differs from every other class, comparing the larger height first. By (3) only finitely many integer coordinate vectors are below this threshold. Step 3 eliminates every other radius, completing the proof of (F).

## What the result leaves open

A simple example demonstrates why (F) is compatible with extremely close frequency matches. Multiply $(-9,0),(49,0),(20,15),(20,-15)$ by a positive integer $L$ and take pure gravity with $g=1$. At infinite depth the mismatch is zero. At fixed finite $h$, as $L\to\infty$,
$$
 \sqrt{L}\left(3\sqrt{\tanh(9hL)}
 +7\sqrt{\tanh(49hL)}-10\sqrt{\tanh(25hL)}\right)
 =-3\sqrt L\,e^{-18hL}(1+o(1)).
$$
This follows from $\sqrt{\tanh x}=1-e^{-2x}+O(e^{-4x})$. In particular no polynomial lower bound on all nonzero four-wave mismatches is possible in this pure-gravity case. The conditional theorem produces an exact obstruction with a nonconstructive finite exceptional set.

Elena Kartashova [proposed exponential methods for the finite-depth law in Remark 2](https://arxiv.org/pdf/0905.0050#page=6). That is important prior work for the algebraic case. The role of S here is to reduce arbitrary real data to finite rational rank. The role of B is to exclude arbitrarily many square-class collisions inside that rank. For a different, quantitative result with a generic capillarity parameter see [Berti, Maspero and Murgante, Theorem B.1](https://arxiv.org/pdf/2212.12255#page=121).


# Deep water with both gravity and surface tension {#sec-mixed}

Theorem M and the transcendental and rational cases of Theorem R use only published results. Theorem U, the radius comparison (2) and the algebraic irrational case of Theorem R are **conditional on input V**; Corollary M$'$ is **conditional on inputs S and B** (Section [12](#sec-inputs)).

## Theorems

Write $r=\sqrt{k^TQk}$, with $Q$ any real symmetric positive definite matrix in finite dimension, $0\ne k\in\mathbb Z^d$. In deep water the intrinsic frequency is $\sqrt{gr+\sigma r^3}$, with $g,\sigma\ge0$ not both zero. An exact activation step uses a signed list of wavevectors whose signed sum and signed frequency sum vanish. One missing slot may be filled from the other active slots, with repetitions allowed. This is a kinematic rule. The claims about conserved quantities require only that the monomials retained are exactly resonant.

**Theorem M.** For $g\sigma>0$ the radii partition into finite sets such that every finite rational frequency relation splits as a sum of relations supported within the individual sets. In particular every finite initial support has finite closure, even allowing all interaction degrees in the same iteration. In any exactly resonant Hamiltonian polynomial, the quadratic energy on each of the finite sets is conserved.

For $g\sigma=0$ at infinite depth, every nonzero lattice ray contains a seed of four modes with unbounded kinematic closure under a fixed order of 16.

**Corollary M$'$ (conditional on inputs S and B).** Combining Theorem M and the last assertion with [Theorem F](#sec-depth) gives the following equivalence on every fixed flat torus.

$$
 \boxed{\ \text{Every finite seed has finite closure at all orders}\ 
 \Longleftrightarrow\ h<\infty\ \text{or}\ g\sigma>0.\ }
$$

Here $0<h\le\infty$. In the pure infinite-depth cases the construction does not test the degree-16 coefficient. For pure deep gravity on the square lattice the nonzero-coefficient result at degree four is in [Section 3](#sec-deep).

**Theorem U (conditional on input V).** In the mixed case $g\sigma>0$ there is a constant $B$ depending only on $Q$ and $g/\sigma$ such that every class in Theorem M contains at most $B$ distinct radii. From $N$ initial radii at most $BN$ radii can be activated, with no restriction on the interaction degrees, the starting frequency or the cutoff.

**Theorem R (algebraic irrational case conditional on input V).** Let $Q$ be rational and $g\sigma>0$. Choose $D$ a positive integer with $DQ$ integral. Set $x=Dr^2\in\mathbb Z_{>0}$ and $\lambda=Dg/\sigma$. Up to a common positive factor the frequency is
$$
 \nu_x=(x(x+\lambda)^2)^{1/4}.
$$
Consider all positive integers $x$, including any that do not occur as squared radii.

* If $\lambda$ is transcendental, there are no nonzero rational linear relations.
* (Conditional on input V.) If $\lambda$ is algebraic irrational, there is a **single finite set of integers supporting every rational linear relation**.
* For rational $\lambda$ a single exceptional set for all orders can fail, even on the square lattice. At $\lambda=4$ we exhibit exact activations between arbitrarily large distinct shells. For each fixed order bound, relations involving exactly two distinct shells after collecting terms do have finite exceptional support. We leave the fixed-order question for three or more distinct shells open here.

The statements concern exact matches. There is no claim of a bound on approximate resonances.

## Proof of Theorem M

Remove the common factor $\sqrt{\sigma}$, put $\ell=g/\sigma>0$, and write $x=k^T Qk$. Then $f(x)=x(x+\ell)^2$ is the fourth power of the rescaled frequency. Let $F=\mathbb Q(Q_{ij},\ell)\subset\mathbb R$, and put $x\sim y$ if $f(x)/f(y)$ is a fourth power in $F(i)$. Equivalently the positive fourth root of that ratio lies in $F$, since $F(i)$ contains the fourth roots of unity and its real part field is $F$.

In a finite splitting field over $F(i)$ the fourth roots have Galois characters. Two agree exactly when their ratio belongs to the base field. Grouping a rational relation by these characters shows that the sum from each class is separately zero. This follows from the same shortest-relation argument as in [the deep-water proof](#sec-deep). Consequently an activated radius is in a class already present. The weighted energy
$$
 E_C=\sum_{k:\, k^T Q k\in C}\omega_k |z_k|^2
$$
for each class $C$ Poisson commutes with every resonant monomial, since its bracket is proportional to the signed frequency sum within $C$.

It remains to prove finiteness of every class, including for transcendental lattice data. Normalize the finitely generated $\mathbb Q$-algebra $\mathbb Q[Q_{ij},\ell]$ in $F$. The resulting integrally closed domain $A$ is finitely generated over $\mathbb Q$ by the [finiteness of normalization over a field, Stacks Project 0BXR](https://stacks.math.columbia.edu/tag/0BXR). Extend the coefficient ring to the subalgebra $\overline{\mathbb Q}[A]\subset\mathbb C$ only for the purpose of specialization. As in Step 2 of [the finite-depth proof](#sec-depth), use [Feng's specialization theorem](https://arxiv.org/pdf/1708.07944#page=10) preserving the additive subgroup generated by the entries of $Q$ and $\ell$. Denote specialization by a prime. All images of $A$ belong to one number field $K$ because $A$ has finitely many generators over $\mathbb Q$. Distinct $x$ have distinct $x'$, and $x',\ell',x'+\ell'$ are nonzero. It is important to take the original field $F$ before adjoining algebraic constants.

Fix $y$ in one class. If $x\sim y$, then the positive ratio $u=(f(x)/f(y))^{1/4}$ lies in $F$, and $u f(y)$ is integral over $A$ since its fourth power is $f(x)f(y)^3$. Hence $u f(y)\in A$. After specialization and division by the nonzero $f(y)'$, the ratio $u'$ lies in $K$. In a single finite extension containing a fourth root of $f(y)'$, put
$$
 v=u' f(y)'^{1/4},\qquad t=\frac{v^2}{x'+\ell'} .
$$
Then
$$
 t^2=x',\qquad v^2=t^3+\ell't .
$$
All $x'$ are integral outside a fixed finite set of places, since they are integral linear combinations of finitely many entries. Enlarge the set to include the denominators of $\ell'$. The equations $v^4=x'(x'+\ell')^2$ and $t^2=x'$ give integrality of $t,v$ outside the same set. The cubic is nonsingular because $\ell'\ne0$. [Siegel's theorem for integral points, in its number-field form](https://link.springer.com/article/10.1007/s00209-022-03030-7), gives finitely many $(t,v)$ on this genus-one curve. Thus there are finitely many $x'$, hence finitely many $x$ in the class. No finite-depth input was used.

For either pure infinite-depth limit, fix $k\ne0$ and take the modes $k_j=(n+j)^2k$, $0\le j\le4$. Coordinates are polynomials of degree two in $j$. Frequencies are constant multiples of $n+j$ for pure gravity and $(n+j)^3$ for pure capillarity. The weights $(1,-4,6,-4,1)$ annihilate every polynomial of degree below four. Put positive coefficients on one side and negatives on the other, with their absolute multiplicities. This is an eight-against-eight match with the last slot appearing once. Starting at $k,4k,9k,16k$, induction reaches every $n^2k$. This proves the kinematic converse.

## Input V

We use Theorem A of [[OAI-V](#ref-OAI-V)], stated exactly in Section [12](#sec-inputs). For the special case needed here take a product of $n$ projective lines over a fixed number field $K$, each carrying $q$ distinct finite marks defined over $K$ and the mark at infinity. Their inverse images under the projections give a reduced normal crossings divisor $D$. The logarithmic canonical bundle has multidegree $(q-1,\dots,q-1)$. Take the ample bundle of multidegree $(1,\dots,1)$ and points rational over $K$, so the discriminant term is constant. Write $H=\sum_i\mathrm h(x_i)$ using absolute logarithmic height. For every positive rational $\eta$, outside a proper algebraic subset one has
$$
 (q-1-\eta)H \ \le\
 N^{(1)}+O(1),\qquad
 N^{(1)}=\sum_{\mathfrak p\notin S:\, (x_i)\bmod \mathfrak p\in D}
 \frac{\log N\mathfrak p}{[K:\mathbb Q]} .
 \tag{V}
$$
Each prime ideal counts **once for the entire tuple**, even if several coordinates hit marks. The exclusion set $S$ is fixed and contains the bad primes and archimedean places. All uses here refer to the mathematical statement of the preprint; we do not verify it.

At a finite prime put $w_{\mathfrak p}=\log N\mathfrak p/[K:\mathbb Q]$ and normalize the valuation to have value group $\mathbb Z$. For a nonzero $S$-integer $z$ we use
$$
 \sum_{\mathfrak p\notin S}v_{\mathfrak p}(z)w_{\mathfrak p}
 \le \mathrm h(z), \qquad
 \mathrm h(z+\alpha)\le\mathrm h(z)+O_\alpha(1).
$$
The first inequality follows by applying the height formula to $1/z$. In the arguments below, if an extra inequality gives bounded $H$ outside the exceptional set, those extra points lie in a finite set by bounded degree and bounded height. Include them in the proper closed set.

## Proof of Theorem U

Use the single specialization of Theorem M. Denote the specialized $\ell'$ by $l$. Enlarge $S$ once so that the images of all entries of $Q$ are $S$-integers and $l$ is an $S$-unit. All $x'$ in any one class are $S$-integers different from $0,-l$ and have the same value of $x'(x'+l)^2$ modulo fourth powers in $K^\times$. The number field and all exclusions are independent of the class.

Write $x_1,x_2,x_3$ for **any** three such images, allowing repetition. Apply (V) with $q=2$, marks $0,-l,\infty$ on each line and $\eta=1/12$. For each prime outside $S$ put
$$
 a_i=v_{\mathfrak p}(x_i),\qquad b_i=v_{\mathfrak p}(x_i+l).
$$
These nonnegative integers satisfy $a_i b_i=0$. The three integers $a_i+2b_i$ agree modulo four. Every prime counted satisfies
$$
 1\le \tfrac13\sum_i a_i+\tfrac12\sum_i b_i.
 \tag{1}
$$
In fact, if the residue is zero, a contact requires at least $a_i=4$ or $b_i=2$. For a nonzero residue each of the three coordinates must have a contact and contributes at least $1/3$. Thus $N^{(1)}\le (5/6)H+O(1)$, while (V) gives $(11/12)H-O(1)$ as a lower bound away from the exceptional set.

All such triples lie in a single proper closed subset. A nonzero polynomial $G$ on the affine chart vanishes there. If a class had more elements than the maximum of the three separate degrees of $G$, then $G$ would vanish on its full threefold Cartesian product. Successive univariate interpolation would give $G=0$. This contradiction bounds every class. The injectivity in Theorem M transfers the bound back to the original lattice.

The uniformity question for stably integral points on elliptic curves has a longer history. By the proof of Theorem M, each class lies, after one specialization, on a fixed elliptic curve over a number field, with a fixed set of excluded primes. Abramovich [[Abr95](#ref-Abr95)] proved that the Lang–Vojta conjecture implies a uniform bound on the number of stably integral points on an elliptic curve over a number field; see also Pacelli [[Pac99](#ref-Pac99)]. Results of that kind may give a bound of the type in Theorem U under that different hypothesis; we have not checked this implication in detail. The argument here instead uses a three-coordinate counting inequality for this particular fourth-power map under input V. We do not claim a new general uniformity principle for elliptic curves.

### A quantitative comparison of radii (conditional on input V)

There is a related bound on how far a single class can reach. With $x,y$ two of its specialized values, for every $\epsilon>0$,
$$
 \mathrm h(x)\le (5+\epsilon)\mathrm h(y)+O_\epsilon(1).
 \tag{2}
$$
Indeed use (V) on the single coordinate $x$ with the same marks. At any counted prime, write $a_x,b_x,a_y,b_y$ as above. Then
$$
 1\le \tfrac14 a_x+\tfrac12 b_x+\tfrac34 a_y+\tfrac12 b_y.
$$
For residue zero this follows from the $x$-contact alone. For odd residue both $a$'s are positive. For residue two the $x$-part and $y$-part each contribute at least $1/2$. The upper bound on the count is therefore $\tfrac34\mathrm h(x)+\tfrac54\mathrm h(y)+O(1)$. Take the positive tolerance in (V) sufficiently small. The single-line exceptional set is finite, so it also satisfies (2) after adjustment of the constant.

For a rational metric, the specialized values $x$ are the original squared radii with fixed bounded denominators. If the starting radii are at most $L$, every reachable radius is $O_\epsilon((1+L)^{5+\epsilon})$. More generally put $e=[K:\mathbb Q]$. For $x=(k^TQk)'$ with original radius $r$ we have
$$
 \frac2e\log(1+r)-O(1)\le\mathrm h(x)\le 2\log(1+r)+O(1).
$$
For the upper bound use a fixed denominator, positive definiteness of the original $Q$ and the bound $O((1+r)^2)$ at every embedding. For the lower bound, the original real evaluation is a rational-linear map on the span of the specialized entries by injectivity on the generated additive group. Extend it to a rational-linear map $K\to\mathbb R$ and then real-linearly to $K\otimes_{\mathbb Q}\mathbb R$. Its norm is bounded in the maximum embedding norm, so at least one embedding has modulus $\gg r^2$. This gives a radius bound $O_\epsilon((1+L)^{e(5+\epsilon)})$ for arbitrary $Q$. The exponent is an upper estimate, with no optimality claim.

## Proof of Theorem R

### Transcendental ratio

Work over $\overline{\mathbb Q}(\lambda)$ with the square roots of $\sqrt x(x+\lambda)$ for the distinct integers $x$. The valuation at $\lambda=-x$ separates each square class from the rest. Thus the frequencies are rationally independent.

### Algebraic irrational ratio (conditional on input V)

Put $d=[\mathbb Q(\lambda):\mathbb Q]\ge2$, let $\lambda_1,\ldots,\lambda_d$ be the conjugates, and put $f_j(T)=T(T+\lambda_j)^2$. Let $K$ be a fixed Galois number field containing the conjugates and $i$. By the character argument of Theorem M over $\mathbb Q(\lambda,i)$, it suffices to show that only finitely many off-diagonal positive integer pairs $x,y$ have
$$
 f_j(x)/f_j(y)\in K^{\times4}\qquad(1\le j\le d).
 \tag{3}
$$
Indeed if two positive fourth roots are proportional over $\mathbb Q(\lambda,i)$, all conjugate ratios satisfy (3). No marked value is a positive integer.

**Descent to curves.** Take the same $q=d+1$ finite marks $0,-\lambda_1,\ldots,-\lambda_d$ on each factor of $(\mathbb P^1)^2$. Exclude the finitely many primes needed for the marks to be integral and distinct after reduction. At any remaining counted prime, the sum of the contact multiplicities with the finite marks across both coordinates is at least two. Otherwise a single simple contact would give valuation $\pm1$ or $\pm2$ in at least one ratio in (3). Accordingly
$$
 N^{(1)}\le \frac{d+1}2\big(\mathrm h(x)+\mathrm h(y)\big)+O(1).
$$
By (V) with $\eta=1/4$, the coefficient in the lower estimate is $d-1/4>(d+1)/2$. Thus all pairs satisfying (3) lie in a proper closed subset of the surface.

Suppose there are infinitely many distinct off-diagonal pairs. Select a geometrically irreducible affine curve carrying infinitely many. Each Galois conjugate contains the same infinite set of rational points, so the curve is defined over $\mathbb Q$ since two distinct irreducible plane curves can meet only finitely often. Neither coordinate is constant. Indeed fixing either gives, for the other, a single fourth-power class in $K$ and the elliptic-curve argument of Theorem M applies directly with $l=\lambda_1$.

**The points above infinity.** On the smooth projective completion of the normalization of the curve the union of the pole sets of $x,y$ has one or two geometric points, and the genus is zero, by Siegel's theorem as recalled in §1.2 of [[Zan22](#ref-Zan22)]. The normalization has rational points, by discarding the finitely many singular points. Thus it is a projective line over $\mathbb Q$. In the two-point case the poles must be conjugate over $\mathbb Q$. Indeed if both are rational, let $t$ be a rational coordinate with its zero and pole at these points. Both $t$ and $1/t$ are regular on the affine normalization, hence integral over the coordinate ring $\mathbb Q[x,y]$ using the two coordinate functions on the curve. Clear the denominators of the two monic equations. At integer pairs both $t$ and $1/t$ then have bounded rational denominators. To see this directly, multiply each root by a common denominator of its monic equation, making it a rational algebraic integer. This allows only finitely many values of $t$, a contradiction. Hence $x,y$ have the same pole support and proportional pole divisors, since each nonconstant rational function over $\mathbb Q$ must have a pole and its orders at conjugate points agree.

Pass to the affine cover adjoining
$$
 z_j^4=f_j(x)f_j(y)^3 \quad (1\le j\le d).
$$
It is finite, and (3) supplies lifts in $K$ integral outside a fixed set of primes, since the new coordinate equations are monic. Some geometric component has infinitely many such points and dominates the original curve. Work over a finite extension if necessary. Its smooth projective normalization $C$ again has genus zero and $t_0\le2$ points over infinity by Siegel. The pole sets are precisely the preimages of the old ones, by finiteness, and the two pole divisors remain proportional. On $C$, the functions $z_j/f_j(y)$ are fourth roots of the ratios. In particular all orders of each ratio are divisible by four.

**Counting the finite fibers.** Write $M=\deg(x)\ge N=\deg(y)>0$, interchanging the coordinates if needed. Proportional pole divisors imply $\deg(x-y)\le M$ if $x-y$ is nonconstant. In any case $x-y$ is nonzero and has at most $M$ zeros counted with multiplicity. The [Riemann–Hurwitz formula in characteristic zero](https://stacks.math.columbia.edu/tag/0C1B) gives total ramification $2M-2$ for $x$, with $M-t_0$ at its poles. If $L$ counts distinct points above the $d+1$ finite marks, then
$$
 L\ \ge\ (d+1)M-(M+t_0-2)=dM+2-t_0.
$$
At any of these points where $x\ne y$, the multiplicity of the marked value under $x$ is at least two.

* If $x=0$, use an index $j$ for which $y\ne-\lambda_j$. Such an index exists since $d\ge2$. The order of $x$ is then a multiple of four.
* If $x=-\lambda_j$ and $y\ne0$, the fourth-power condition for $j$ makes the order of $x+\lambda_j$ even. If $y=0$, a different index first gives that the order of $y$ is a multiple of four. The same evenness follows.

Let $J$ be the number of these points where $x=y$. Counting multiplicities in the marked fibers gives
$$
 2dM\le2L\le(d+1)M+J\le(d+2)M .
$$
This is impossible for $d>2$. For $d=2$ every inequality must be an equality. There are two poles, every shared point is simple for $x$, and every unshared point has multiplicity two. A zero of $x$ cannot be unshared, since that would force multiplicity at least four. Thus all $M$ zeros of $x$ are simple and are also zeros of $y$. It follows that $N=M$, that the zero divisors agree, and by proportionality that the pole divisors agree. Hence $x=c y$ for a constant $c$ positive on account of the original integer pairs.

If $c\ne1$, neither of the two nonzero marked fibers can be shared at equal values. Both fibers consist entirely of double points for $x$ and also for $y$ by symmetry. For $x$ those two fibers use $M$ units of ramification, exhausting the ramification away from the two poles. Since $x=c y$, both fibers of $x$ over $-c\lambda_1,-c\lambda_2$ must be ramified as well. Hence multiplication by $c$ permutes the two nonzero marks, forcing $c=1$ by positivity. This contradicts the off-diagonal choice. The finiteness assertion follows.

### Rational ratio

For fixed nonzero coefficients in a two-term relation, write the ratio of the two positive frequencies as $\rho>0$. If $\rho=1$ the integers agree by strict increase. Otherwise the plane cubic
$$
 x(x+\lambda)^2=\rho^4 y(y+\lambda)^2
$$
is absolutely irreducible. A factorization would give a line. A vertical or horizontal line is impossible. An identity on $x=ay+b$ with $a\ne0$ would match the simple roots and then the double roots, forcing $b=0$, $a=1$ and $\rho^4=1$. The three distinct roots of the leading binary cubic give three smooth points at infinity. Siegel's theorem gives only finitely many integer pairs. There are finitely many coefficient ratios for any fixed order bound.

The restriction to a fixed order in that argument matters. On the square lattice take $\lambda=4$ and, for a positive integer $t$, set
$$
 u=2+2t^2,\quad v=(u-1,2t),\quad m=|v|^2=u^2-3,\quad n=|u^2v|^2=u^4m.
$$
Then
$$
 n+4=(m+4)(u^2-2)^2,\qquad
 \nu_n/\nu_m=u(u^2-2)=p.
$$
Take $(p+u^2)/2$ copies of $v$ and $(p-u^2)/2$ copies of $-v$ on one side and the single vector $u^2v$ on the other. The multiplicities are nonnegative integers, and both momentum and frequency agree. This yields unboundedly many distinct shell pairs and unbounded interaction degrees. It also shows that a universal exponent below three in the rational metric radius estimate is impossible when all degrees and arbitrary finite starting supports are allowed.

One must distinguish the two-term cubic from a supposed pairwise separation at every degree. Even for rational data, the fourth-power condition on $x(x+\lambda)^2/[y(y+\lambda)^2]$ only forces $x/y$ to be a rational square. For example $\lambda=2$, $x=4$, $y=1$ give frequency ratio $2$ and $x/y=4$. No inference that the latter ratio is a fourth power is used here.


# Finite depth with a constant-vorticity current (conditional on B) {#sec-shear}

This extension treats one horizontal dimension and distinguishes a shell from a direction. **Theorem V is conditional on input B** (Section [12](#sec-inputs)), the fixed-number-field $abc$ statement, and uses also the published specialization theorem of [Section 9](#sec-depth). The answer about direction depends on whether $e^{2h}$ is algebraic.

## Results

Take $g>0$, $\kappa\ge0$, $h>0$ finite, and a real nonzero vorticity $\gamma$. For $n=1,2,\ldots$ put
$$
 a=e^{2h},\quad t_n=\frac{a^n-1}{a^n+1},\quad P_n=gn+\kappa n^3,\quad b=\gamma^2/4,
 \qquad W_n=\sqrt{P_n t_n+b t_n^2}.
$$
The frequencies are $\Omega_{\pm n}=W_n\pm\gamma t_n/2$ in the convention of [Berti, Maspero and Murgante, equation (1.9)](https://arxiv.org/pdf/2212.12255#page=4). The following concerns exact equalities. Their [Theorem B.1](https://arxiv.org/pdf/2212.12255#page=121) gives quantitative nonresonance under a different generic parameter hypothesis.

**Theorem V (conditional on input B).** For any finitely supported integer relation $\sum_{j\ne0}c_j\Omega_j=0$, the following hold.

1. There is a fixed $N$ depending only on $g,\kappa,h,\gamma$ such that $c_n+c_{-n}=0$ for $n>N$. This is simultaneous at every order.
2. For every fixed bound $M$ on $\sum_j |c_j|$ there is $N_M$ such that $c_n=c_{-n}=0$ for $n>N_M$. Thus a resonant Hamiltonian of fixed degree preserves both directional actions at every sufficiently high frequency.
3. A uniform cutoff for the directional assertion in 2, independent of $M$, exists **if and only if $a$ is transcendental**. In the algebraic case one can arrange violations beyond any fixed cutoff while preserving momentum and equal total numbers of incoming and outgoing slots.

The last clause about violations asserts the existence of frequency and momentum matches, without asserting a nonzero Hamiltonian coefficient for each.

## Radial balance

Write
$$
 Y_n=(a^n-1)\big((P_n+b)a^n+P_n-b\big),\qquad
 W_n=\frac{\sqrt{Y_n}}{a^n+1}.
$$
Apply the specialization from [Feng's Definition 2.1 and Theorem 2.16](https://arxiv.org/pdf/1708.07944#page=10) to the algebra over $\overline{\mathbb Q}$ generated by $a^{\pm1},g,\kappa,\gamma$. Preserve the multiplicative subgroup generated by $a$ and the additive subgroup generated by $g,\kappa,\gamma,b$. Denote their images by $A,g',\kappa',\gamma',b'$ and put $p_n=g'n+\kappa'n^3$. Then $A$ is not a root of unity, $b'\ne0$ and the polynomial $p_n$ is nonconstant with $p_n\ne0$ for every $n>0$. All specialized parameters lie in a number field $K$. Take a finite set $S_0$ containing the archimedean places such that $A,2,b'$ are units outside it and the polynomial coefficients are integral there.

The original relation groups into rational multiples of $W_n$, with coefficients $c_n+c_{-n}$, and a term in the base field generated by the shifts. Form the product over all signs of the radicals with this base term included. The product vanishes and after clearing the denominators $a^n+1$ is a polynomial in the data. Its specialization vanishes. Thus there is a signed relation over $K$ between the specialized radicals and a scalar in $K$. Any zero radicands drop out. A specialized radicand
$$
 Z_n=(A^n-1)((p_n+b')A^n+p_n-b')
$$
which is nonzero, nonsquare, and in a square class distinct from every other nonzero one forces $c_n+c_{-n}=0$ by the square-root observation in Section 9.

Here is why every sufficiently large $n$ has this property. Use the weights $w_{\mathfrak p}=\log N\mathfrak p/[K:\mathbb Q]$ and let $H=n\,\mathrm h(A)$, linear in $n$ with positive slope. As in (4) of the finite-depth proof, input B gives weight at least $7H/8-O(1)$ of simple primes of $A^n-1$ outside $S_0$. On these primes the second factor of $Z_n$ reduces to $2p_n$. The primes dividing $p_n$ cost $O(\log(2+n))$. In particular the second factor cannot vanish for large $n$.

Compare any $m<n$. Primes also dividing $A^m-1$ have weight at most $H/2+\log2$ by the proper divisor $\gcd(n,m)$. To handle the second factor of $Z_m$, discard any $m$ for which $Z_m=0$. If $p_m+b'$ or $p_m-b'$ vanishes, this factor is a unit outside $S_0$. Otherwise put
$$
 C_m=\frac{b'-p_m}{b'+p_m}.
$$
At a prime where the second factor of $Z_m$ vanishes modulo $\mathfrak p$, $p_m+b'$ must be a unit since $2b'$ is, so $A^m\equiv C_m$ there. For all but finitely many $m$, $C_m$ is not an $S_0$-unit. Indeed, if it were, $b'\pm p_m$ would both be units outside $S_0$, since they are integral there and their sum is $2b'$. Then $x=(b'+p_m)/(2b')$ and $1-x$ would be $S_0$-units. Input B bounds $\mathrm h(x)$ since its radical sum is zero. A bounded-height subset of $K$ is finite, and the polynomial is nonconstant. This proves the claim. The finitely many excluded $m$ with $Z_m\ne0$ cost only a fixed finite prime weight.

For the other $m$, choose $1\le\ell\le\lceil\sqrt n\rceil$ and an integer $j$ such that $|\ell m-jn|\le\sqrt n$, by pigeonholing the residues of multiples of $m$ modulo $n$ into $\lceil\sqrt n\rceil$ equal intervals. A common prime of $A^n-1$ and the second factor of $Z_m$ divides
$$
 A^{\ell m-jn}-C_m^\ell .
$$
This difference cannot vanish since $C_m$ is not an $S_0$-unit. Its height is $O(\sqrt n\log(2+n))$ uniformly in $m<n$, by $\mathrm h(C_m)=O(\log(2+m))$. The same upper bound holds for common prime weight. At least
$$
 3H/8-O(\sqrt n\log(2+n))
$$
weight remains at which $Z_n$ has valuation one and $Z_m$ has valuation zero. This is positive for large $n$ uniformly in $m$. Pairwise comparison with the larger index first proves assertion 1.

## Direction at fixed degree

Suppose assertion 2 fails at some fixed $M$. After passing to a subsequence, all terms with bounded index have constant indices and coefficients. The remaining absolute indices $n_1,\ldots,n_k$ are distinct, tend to infinity, and can be assumed to have fixed nonzero coefficients at the positive indices. By 1 the opposite coefficients have the opposite sign. Since $\gamma\ne0$, the equation reduces to
$$
 \sum_{i=1}^k d_i\frac{a^{n_i}-1}{a^{n_i}+1}=C
 \tag{1}
$$
for fixed $d_i\ne0$ and fixed $C$. Multiplying by the denominators produces a fixed finite sum $\sum_\lambda b_\lambda a^{\lambda\cdot n}=0$ with real constant coefficients and exponent vectors $\lambda\in\{0,1\}^k$.

Pass to a subsequence on which every difference of two integer exponents is constant or tends to $+\infty$ or $-\infty$. Group the terms whose differences are constant. In each group factor out one power. Its remaining coefficient is constant. Divide by the representative power of the largest group and take the limit, using $a>1$. Its coefficient must vanish exactly. Remove it and repeat, so every group coefficient is zero. Consequently the identity holds for all integer vectors preserving the differences within each group.

Choose two vectors on this subsequence with second strictly larger than first in every coordinate. Write them as $p$ and $p+v$ with $v_i>0$. Then every $p+tv$, $t\ge0$ integer, preserves the within-group differences. Hence the rational function of $X$
$$
 \sum_i d_i\frac{a^{p_i}X^{v_i}-1}{a^{p_i}X^{v_i}+1}-C
$$
vanishes at all $X=a^t$ and must vanish identically. Take an index with maximal $v_i$. Its pole $a^{-p_i/v_i}e^{i\pi/v_i}$ is absent from every term with smaller $v$, by its argument, and from every term with the same $v$ but different $p$, by its modulus. The $p_i$ are distinct. This uncancelled pole is impossible, proving 2.

## Uniform directional balance

If $a$ is transcendental, the $t_n$ are rationally linearly independent. For the rational functions $(X^n-1)/(X^n+1)$, a largest index in a finite relation gives a pole at $e^{i\pi/n}$ absent from smaller indices. Evaluation at a transcendental point preserves rational identities and nonidentities. By 1, every relation reduces above $N$ to a rational linear combination of $t_n$ lying in the finite-dimensional rational span of $\Omega_{\pm m}/\gamma$, $m\le N$. Its intersection with the span of $t_n$ for $n>N$ is finite-dimensional. Take a basis of this intersection and the finite union of its supports in the independent family. No high index outside that union can appear.

If $a$ is algebraic, write $s=[\mathbb Q(a):\mathbb Q]$. Choose any $s+2$ distinct indices above a prescribed threshold. The vectors $(t_n,n)$ belong to the rational space $\mathbb Q(a)\times\mathbb Q$ of dimension $s+1$. A nontrivial integer dependence gives $\sum b_n t_n=\sum n b_n=0$. Put $c_n=b_n$ and $c_{-n}=-b_n$. The frequency mismatch is $\gamma\sum b_n t_n=0$, the signed momentum is $2\sum n b_n=0$, and $\sum c_j=0$. This proves the converse.

For a concrete check take $a=2$ and $n=1,2,3$. Then $(t_1,t_2,t_3)=(1/3,3/5,7/9)$. The integer coefficients $(b_1,b_2,b_3)=(11,-10,3)$ give $11/3-10(3/5)+3(7/9)=0$ and $11-20+9=0$. The relation moves between signs while conserving each shell total.


# The conditional inputs {#sec-inputs}

The three inputs below are taken from preprints released by OpenAI in the repository <https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2>, dated 9 December 2026 (Schanuel) and 11 December 2026 (abc, Vojta) and added to the repository on 12 December 2026 (its history file lists them under that date), read at that commit (file `build/main.tex` of each preprint). To our knowledge none of them has been refereed. We do not verify them, and every statement that uses one carries its letter. Statements not marked conditional use none of them.

**Input S** [[OAI-S](#ref-OAI-S)], Theorem 1.1 (labelled "Schanuel's conjecture" there): for any $z=(z_1,\dots,z_m)\in\mathbb C^m$,
$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_1,\dots,z_m,e^{z_1},\dots,e^{z_m})\ \ge\ \operatorname{rk}_{\mathbb Q} z ,
$$
where $\operatorname{rk}_{\mathbb Q}z$ is the dimension of the rational span of the entries. We use only the case of rationally independent entries, where the bound is $m$. *Used in:* Theorem F (Step 1), Theorem L, the rigidity lemma and its density consequence, Corollary M$'$.

**Input B** [[OAI-B](#ref-OAI-B)], Theorem B ("Moving binary forms"): fix integers $d\ge1$, $r\ge3$ and a real $\eta>0$. For every number field $K$ of degree at most $d$, every squarefree binary form $F$ of degree $r$ over $K$ and every $P\in\mathbb P^1(K)$ off its zero divisor,
$$
(r-2-\eta)\,\mathrm h(P)\ \le\ N_K(F,P)+C_{d,r,\eta}\bigl(1+\mathrm h(F)+\delta_K\bigr),
$$
where $\mathrm h$ is the absolute logarithmic height, $\delta_K=\log|\operatorname{Disc}K|/[K:\mathbb Q]$ and $N_K(F,P)$ is the sum of $\log N\mathfrak p/[K:\mathbb Q]$ over the finite primes at which $F$ vanishes at the reduction of $P$, each prime counted once. *Specialization used here.* Take one fixed $K$, $r=3$, $F=XY(X+Y)$ and $P=(x:-1)$ for an $S_0$-unit $x\ne1$. Then $\mathrm h(P)=\mathrm h(x)$ and $\mathrm h(F)=0$. A prime outside $S_0$ is counted exactly when $v_{\mathfrak p}(x-1)>0$, and the primes in $S_0$ have bounded total weight. This gives inequality (B) of Section [9](#sec-depth). *Used in:* Theorem F (Step 4), Theorem V, Corollary M$'$.

**Input V** [[OAI-V](#ref-OAI-V)], Theorem A ("Effective truncated Vojta inequality"): let $X$ be smooth, proper and integral over a number field $K$, $D$ a reduced divisor with geometric normal crossings and $A$ a big line bundle. For an integer $r\ge1$ and rational $\epsilon>0$ there are a proper closed subset $Z\subset X$ containing $D$ and a constant $C$ such that
$$
h_{K_X+D}(x)\ \le\ d(F)+N^{(1)}_S(D,x)+\epsilon\,h_A(x)+C
$$
for every $x\in(X\setminus Z)(\overline K)$ with $F=K(x)$ and $[F:K]\le r$. Here $d(F)=\log|\operatorname{Disc}F|/[F:\mathbb Q]$ and $N^{(1)}_S(D,x)$ is the truncated counting function, in which each place of $F$ outside a fixed finite set is counted at most once when the reduction of $x$ meets $D$. *Specialization used here.* Take $X=(\mathbb P^1)^n$ over a fixed $K$, $D$ the inverse image of $q$ finite marks and the point at infinity on each factor, $A=\mathcal O(1,\dots,1)$ and $K$-rational points. Then $K_X+D$ has multidegree $(q-1,\dots,q-1)$ and $d(F)=d(K)$ is constant, which gives inequality (V) of Section [10](#sec-mixed). *Used in:* Theorem U, inequality (2) of Section [10](#sec-mixed), the algebraic irrational case of Theorem R.

The preprints attribute these statements to a method they call arithmetic tensor geometry. If any input fails, the statements that use it are unproved; the unconditional statements are unaffected.

# Verification {#sec-verify}

The archive contains the programs in `verify/`. From that directory, with Python 3, SymPy and Node.js installed, run

~~~sh
python3 check.py
python3 verify-width.py
python3 stress.py
~~~

`check.py` replays the three witness lists of Theorem D with exact integer arithmetic, runs the two independent disk programs (`verify-a.mjs`, `verify-b.mjs`), the inward construction of Theorem A (`verify-inverse.mjs`), the depth enclosures of Theorem I (`verify-depth.mjs`, `verify-unique-depth.mjs`) and the arithmetic examples of Section [10](#sec-mixed), and asserts the published counts, peaks, the normalized coefficient bound $1/37778$ and the largest chord-test integer. It prints "Replayed both disk tests, the inward construction, depth enclosures and arithmetic examples." only after all assertions hold. `verify-width.py` checks the Laurent coefficients of Section [7](#sec-width), including a separate calculation with exact fractions (`coefficient_series.py`), and the contact inequalities of Section [10](#sec-mixed). `stress.py` checks that every Python verifier refuses to run with `python -O`, runs the base cases, runs three mutated controls that must fail (the bridge of Theorem D started one squared unit lower, and two altered expected series coefficients), and runs `stress.mjs`, which must reject sixteen damaged witnesses for the intended reason. The damage includes a changed grid coordinate, removed steps, a removed shell or orbit, a quartet with zero coefficient, a composite field modulus, a zero vector appended to the replication core, a duplicated core orbit and a halved coefficient. It also checks two permutations of each of the 1,005 forward rows by intervals and by a finite-field projection.

The finite computations use integer or rational arithmetic. Square roots in the interval checks are enclosed by outward integer rounding. The finite-field computations test polynomial identities after clearing denominators that are checked to be nonzero. Logs of a run from a fresh unzip, with timings and the software versions used, are in `logs/`. On the development machine the three commands take about 8, 1 and 4 seconds, single-threaded. No precomputed success flags are read. The files `depth-enclosures.json` and `inverse-checks.json` record raw outputs for inspection and are not read by the checks.

What the programs do not check: the reductions from the mathematical statements to the finite computations (the fourth-root classification, the first-exit argument, the replication lemma, the coefficient formula and its nonvanishing criterion), the limit arguments, the probability statements and all conditional deductions are written proofs in this paper.

# Scope and limits {#sec-scope}

* The results concern exact resonant reductions, activation rules and specified forced or randomly forced polynomial systems. Terms with nonzero mismatch, nonresonant terms, dissipation laws other than the one stated, boundary conditions and truncation errors of the full free-surface equations are not treated. No statement asserts an unbounded cascade in one unforced solution of the free-surface Euler equations.
* Theorem Q gives lower limits of time averages inside each cutoff, uniform over larger cutoffs. It does not assert that the averages converge, and it gives no bound uniform in the observed radius, the noise strength or the damping.
* The computer-assisted statements (Theorems D, A, I and W) depend on the stated finite certificates; the two programs for Theorem D share the integer witness and so certify the same object.
* The conditional statements depend on three unrefereed preprints (Section [12](#sec-inputs)). We do not claim that Theorem F answers a question posed in the literature.
* The earlier version of this work was checked by an independent AI-based review of the files; it has not been peer reviewed by human referees.
* All proofs are on paper and computer checks; nothing is formalized in Lean.

# AI disclosure {.unnumbered}

Text and code were produced with substantial help from AI systems; the author directed the work and is responsible for its content.

# References {.unnumbered}

[]{#ref-Abr95}**[Abr95]** D. Abramovich, Uniformity of stably integral points on elliptic curves, arXiv:alg-geom/9505038 (1995).

[]{#ref-Bed24}**[Bed24]** J. Bedrossian, A note on cascade flux laws for the stochastically-driven nonlinear Schrödinger equation, arXiv:2306.03251v2 (2024).

[]{#ref-BMM22}**[BMM22]** M. Berti, A. Maspero and F. Murgante, Hamiltonian Birkhoff normal form for gravity-capillary water waves with constant vorticity: almost global existence, arXiv:2212.12255v1 (2022); equation (1.9) and Theorem B.1.

[]{#ref-CGS10}**[CGS10]** W. Craig, P. Guyenne and C. Sulem, A Hamiltonian approach to nonlinear modulation of surface water waves, Wave Motion 47 (2010) 552–563, doi:10.1016/j.wavemoti.2010.04.002; §3.2.

[]{#ref-CZ03}**[CZ03]** P. Corvaja and U. Zannier, A lower bound for the height of a rational function at S-unit points, arXiv:math/0311030v2 (2003); Corollary 1 and inequality (1.3).

[]{#ref-DZ11}**[DZ11]** A. I. Dyachenko and V. E. Zakharov, Compact equation for gravity waves on deep water, JETP Letters 93 (2011) 701–705, doi:10.1134/S0021364011120058.

[]{#ref-Eve}**[Eve]** J.-H. Evertse, Linear forms in logarithms, chapter 5 of lecture notes on Diophantine equations, Leiden, <https://pub.math.leidenuniv.nl/~evertsejh/dio12-5.pdf>; Corollary 5.3.

[]{#ref-Fen17}**[Fen17]** R. Feng, Difference Galois groups under specialization, arXiv:1708.07944v5; Definition 2.1 and Theorem 2.16.

[]{#ref-GHM17}**[GHM17]** N. E. Glatt-Holtz, D. P. Herzog and J. C. Mattingly, Scaling and saturation in infinite-dimensional control problems with applications to stochastic partial differential equations, arXiv:1706.01997v2 (2018).

[]{#ref-GKS21}**[GKS21]** P. Guyenne, A. Kairzhan and C. Sulem, Hamiltonian Dysthe equation for 3D deep-water gravity waves, arXiv:2108.10822v1 (2021); equations (2.2)–(2.4) and (4.1).

[]{#ref-HM11}**[HM11]** M. Hairer and J. C. Mattingly, A theory of hypoellipticity and unique ergodicity for semilinear stochastic PDEs, arXiv:0808.1361v2 (2011).

[]{#ref-JK85}**[JK85]** V. Jurdjevic and I. Kupka, Polynomial control systems, Mathematische Annalen 272 (1985) 361–368, doi:10.1007/BF01455564.

[]{#ref-Kar09}**[Kar09]** E. Kartashova, Nonlinear resonances of water waves, arXiv:0905.0050v2 (2009); Remark 2.

[]{#ref-KNR08}**[KNR08]** E. Kartashova, S. Nazarenko and O. Rudenko, Resonant interactions of nonlinear water waves in a finite basin, Physical Review E 78 (2008) 016304, doi:10.1103/PhysRevE.78.016304, arXiv:0803.3308v2.

[]{#ref-LNP06}**[LNP06]** Y. V. Lvov, S. Nazarenko and B. Pokorni, Discreteness and its effect on water-wave turbulence, Physica D 218 (2006) 24–35, doi:10.1016/j.physd.2006.04.003, arXiv:math-ph/0507054v5; Figure 1.

[]{#ref-MTV02}**[MTV02]** P. A. Milewski, E. G. Tabak and E. Vanden-Eijnden, Resonant wave interaction with random forcing and dissipation, Studies in Applied Mathematics 108 (2002) 123–144, doi:10.1111/1467-9590.01427.

[]{#ref-Naz06}**[Naz06]** S. Nazarenko, Sandpile behaviour in discrete water-wave turbulence, Journal of Statistical Mechanics (2006) L02002, doi:10.1088/1742-5468/2006/02/L02002, arXiv:nlin/0510054v4.

[]{#ref-OAI-B}**[OAI-B]** OpenAI, The abc conjecture, preprint dated 11 December 2026, added to the repository on 12 December 2026, <https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex>; Theorem B. Not refereed.

[]{#ref-OAI-S}**[OAI-S]** OpenAI, Schanuel's conjecture, preprint dated 9 December 2026, added to the repository on 12 December 2026, <https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Schanuels-conjecture-December-11-2026/build/main.tex>; Theorem 1.1. Not refereed.

[]{#ref-OAI-V}**[OAI-V]** OpenAI, Vojta's conjecture and strong Bombieri–Lang, preprint dated 11 December 2026, added to the repository on 12 December 2026, <https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex>; Theorem A. Not refereed.

[]{#ref-Pac99}**[Pac99]** P. Pacelli, Uniform bounds for stably integral points on elliptic curves, Proceedings of the American Mathematical Society 127 (1999) 2535–2546, doi:10.1090/S0002-9939-99-05429-5.

[]{#ref-Sar11}**[Sar11]** A. Sarychev, Controllability of the cubic Schroedinger equation via a low-dimensional source term, arXiv:1105.1728v3 (2011).

[]{#ref-Stacks}**[Stacks]** The Stacks Project, Tag 0BXR (finiteness of normalization) and Tag 0C1B (Riemann–Hurwitz), <https://stacks.math.columbia.edu>, consulted 20 December 2026.

[]{#ref-Zan22}**[Zan22]** U. Zannier, Integral points on curves (f(X)−f(Y))/(X−Y), Mathematische Zeitschrift 301 (2022) 3609–3616, doi:10.1007/s00209-022-03030-7; §1.2.

[]{#ref-ZP22}**[ZP22]** Z. Zhang and Y. Pan, Forward and inverse cascades by exact resonances in surface gravity waves, Physical Review E 106 (2022) 044213, doi:10.1103/PhysRevE.106.044213.

[]{#ref-ZP22pre}**[ZP22pre]** Z. Zhang and Y. Pan, Do surface gravity waves have a frozen turbulence state?, arXiv:2205.15459v1 (2022).
