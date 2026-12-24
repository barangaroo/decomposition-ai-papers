---
title: "An 11-colouring of the plane with no two points of the same colour at distance between 1 and 1.73724"
author: "Aditya Reddy Pullagurla (decomposition.ai, ORCID 0009-0005-2870-4637)"
date: "24 December 2026 · DOI 10.5281/zenodo.25592511 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{xurl}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{2em}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\Z}{\mathbb Z}
---

**Abstract.** For an integer $k$, ask for the largest $d$ such that the plane can be coloured with $k$ colours so that no two points of the same colour are at a distance in the interval $[1,d]$. For $k=11$ the best value in the table of J. Parts [Par23, Table 1] is $\sqrt3\approx1.732051$, the value of a $9$-colouring, and Parts names breaking the threshold $\sqrt3$ for $10$ and $11$ colours as the most obvious goal [Par23, Sections 6 and 7]. We give an explicit periodic $11$-colouring with $d=1.73724$. Each colour class is a lattice of translates of one convex polygon, so the colouring belongs to the class of tilings with one fixed tile shape per colour that Parts searched without success for $10$ and $11$ colours [Par23, Section 3]; the $11$ polygons are the Voronoi cells of $11$ points with rational coordinates in a rational period lattice. The proof is computer-assisted: three programs, using different algorithms, compute the cells, the largest cell diameter and the smallest distance between two cells of the same colour in exact rational arithmetic, and agree on the exact value $d_0^2\approx3.0180094563$, so every $d<d_0\approx1.7372419$ is attained. The $10$-colour case remains open.

# 1. The question and the result

A $k$-colouring of the plane *avoids the interval* $[1,d]$ if no two points of the same colour are at a Euclidean distance in $[1,d]$. Scaling shows that only the ratio of the interval's endpoints matters. Following Parts [Par23, Section 1], we regard the chromatic number as a function of $d\ge1$. Table 1 of [Par23] records, for each number of colours, the largest $d$ for which a colouring was known and the threshold beyond which a finite graph shows that the colours do not suffice. For $10$ and for $11$ colours the largest known $d$ was $\sqrt3$, attained by the $9$-colouring of the tiling by regular hexagons of diameter $1$, which Chybowska-Sokół, Junosza-Szaniawski and Węsek credit to Ivanov [CJW22, Figure 4 and Table 2; Iva07]. In the search of de Grey and Parts, which they describe as not exhaustive, tilings in which all tiles are congruent hexagons and the colour classes are congruent to one another did worse with $11$ colours: the best they found gives $d\approx1.674155$ [dGP22, Sections 2–3 and Table 1]. Parts then searched tilings with tiles of different shapes, giving each colour its own fixed tile shape, and found better tilings for $8$, $14$ and $15$ colours, but none of his attempts for $10$ and $11$ colours succeeded [Par23, Section 3; see also Section 6]. He names breaking the threshold $\sqrt3$ for $10$ and $11$ colours, or proving that this is impossible, as the most obvious goal [Par23, Sections 6 and 7]. Chybowska-Sokół, Junosza-Szaniawski and Węsek also note that no $10$- or $11$-colouring avoiding $[1,b]$ with $b>\sqrt3$ was known [CJW22, Section 6].

**Theorem 1.** *There is an $11$-colouring of the plane in which no two points of the same colour are at a distance in $[1,\,1.73724]$. More precisely, for every $d<d_0$ a suitable scaling of the colouring of Section 3 avoids $[1,d]$, where $d_0^2=\delta^2/D^2$ is the exact rational number computed in Computational result 3, $d_0^2\approx3.0180094563$ and $d_0\approx1.7372419$.*

Since $1.73724>\sqrt3$, Theorem 1 answers the $11$-colour part of Parts's question. The colouring lies in the class Parts searched: each colour is one polygon and its translates, and the polygons are not all congruent (Figure 1). It does not decide the exact chromatic number for any interval: in [Par23, Table 1], $11$ colours are needed for every $d>1.858032$, so an island of certainty for $11$ colours would need an $11$-colouring with $d$ above $1.858032$.

Table 1 places the result next to the neighbouring entries of [Par23, Table 1]. Figure 1 shows the colouring.

| Colours $k$ | Largest $d$ with a known $k$-colouring | Source | $k$ colours do not suffice for $d>$ |
|---|---|---|---|
| 9 | $1.732051$ ($\sqrt3$) | [Par23, Table 1] | $1.764000$ |
| 10 | $1.732051$ ($\sqrt3$) | [Par23, Table 1] | $1.858032$ |
| 11 | $1.732051$ ($\sqrt3$) | [Par23, Table 1] | $1.941451$ |
| **11** | $\mathbf{1.73724}$ ($d_0\approx1.7372419$) | **Theorem 1** | (unchanged) |
| 12 | $2.000000$ | [Par23, Table 1] | $2.149463$ |

: Bounds for colourings of the plane avoiding $[1,d]$, from [Par23, Table 1]: the second column is the largest $d$ for which a $k$-colouring was known (Parts's column $d_{\max}$ in row $k$, equal to $d_{\mathrm{lb}}$ in row $k+1$); the last column is Parts's column $d_{\mathrm{ub}}$ in row $k$, the threshold above which a finite graph shows that $k$ colours are not enough (this reading follows from Parts's definition of islands of certainty, $d_{\min}(\chi)=d_{\mathrm{ub}}(\chi-1)$, $d_{\max}(\chi)=d_{\mathrm{lb}}(\chi+1)$). The only new entry is the row marked Theorem 1.

\begin{figure}[h]
\centering
% generated by make_fig1.py from verify/k11_colouring.json; do not edit
\begin{tikzpicture}[scale=1.45]
\definecolor{k0}{HTML}{E6194B}
\definecolor{k1}{HTML}{3CB44B}
\definecolor{k2}{HTML}{FFE119}
\definecolor{k3}{HTML}{4363D8}
\definecolor{k4}{HTML}{F58231}
\definecolor{k5}{HTML}{911EB4}
\definecolor{k6}{HTML}{46F0F0}
\definecolor{k7}{HTML}{F032E6}
\definecolor{k8}{HTML}{BCF60C}
\definecolor{k9}{HTML}{FABEBE}
\definecolor{k10}{HTML}{9A6324}
\filldraw[fill=k0!55, draw=black, line width=0.3pt] (-2.7710,1.8731) -- (-2.6653,1.3752) -- (-2.1890,1.2062) -- (-1.8601,1.4603) -- (-1.9036,1.9639) -- (-2.3588,2.1916) -- cycle;
\node[font=\scriptsize] at (-2.2913,1.6784) {1};
\filldraw[fill=k0!55, draw=black, line width=0.3pt] (-1.1683,-0.2006) -- (-1.0627,-0.6986) -- (-0.5864,-0.8676) -- (-0.2575,-0.6134) -- (-0.3009,-0.1099) -- (-0.7562,0.1179) -- cycle;
\node[font=\scriptsize] at (-0.6887,-0.3954) {1};
\filldraw[fill=k0!55, draw=black, line width=0.3pt] (-0.1367,2.2528) -- (-0.0311,1.7548) -- (0.4452,1.5858) -- (0.7741,1.8399) -- (0.7306,2.3435) -- (0.2754,2.5713) -- cycle;
\node[font=\scriptsize] at (0.3429,2.0580) {1};
\filldraw[fill=k0!55, draw=black, line width=0.3pt] (0.4343,-2.2743) -- (0.5399,-2.7723) -- (1.0163,-2.9413) -- (1.3451,-2.6871) -- (1.3017,-2.1836) -- (0.8464,-1.9558) -- cycle;
\node[font=\scriptsize] at (0.9140,-2.4691) {1};
\filldraw[fill=k0!55, draw=black, line width=0.3pt] (1.4659,0.1790) -- (1.5715,-0.3189) -- (2.0478,-0.4879) -- (2.3767,-0.2338) -- (2.3333,0.2698) -- (1.8780,0.4975) -- cycle;
\node[font=\scriptsize] at (1.9455,-0.0157) {1};
\filldraw[fill=k10!55, draw=black, line width=0.3pt] (-1.9534,-0.8073) -- (-1.5247,-1.0533) -- (-1.4678,-1.0503) -- (-1.0627,-0.6986) -- (-1.1683,-0.2006) -- (-1.5777,-0.0563) -- cycle;
\node[font=\scriptsize] at (-1.4591,-0.6444) {11};
\filldraw[fill=k10!55, draw=black, line width=0.3pt] (-0.9218,1.6460) -- (-0.4931,1.4001) -- (-0.4362,1.4031) -- (-0.0311,1.7548) -- (-0.1367,2.2528) -- (-0.5461,2.3970) -- cycle;
\node[font=\scriptsize] at (-0.4275,1.8090) {11};
\filldraw[fill=k10!55, draw=black, line width=0.3pt] (-0.3508,-2.8810) -- (0.0779,-3.1270) -- (0.1348,-3.1240) -- (0.5399,-2.7723) -- (0.4343,-2.2743) -- (0.0250,-2.1301) -- cycle;
\node[font=\scriptsize] at (0.1435,-2.7181) {11};
\filldraw[fill=k10!55, draw=black, line width=0.3pt] (0.6808,-0.4277) -- (1.1095,-0.6737) -- (1.1664,-0.6706) -- (1.5715,-0.3189) -- (1.4659,0.1790) -- (1.0565,0.3233) -- cycle;
\node[font=\scriptsize] at (1.1751,-0.2648) {11};
\filldraw[fill=k9!55, draw=black, line width=0.3pt] (-3.0704,1.0235) -- (-2.5880,0.3993) -- (-2.1456,0.7026) -- (-2.1890,1.2062) -- (-2.6653,1.3752) -- cycle;
\node[font=\scriptsize] at (-2.5317,0.9413) {10};
\filldraw[fill=k9!55, draw=black, line width=0.3pt] (-1.4678,-1.0503) -- (-0.9854,-1.6744) -- (-0.5430,-1.3711) -- (-0.5864,-0.8676) -- (-1.0627,-0.6986) -- cycle;
\node[font=\scriptsize] at (-0.9290,-1.1324) {10};
\filldraw[fill=k9!55, draw=black, line width=0.3pt] (-0.4362,1.4031) -- (0.0462,0.7789) -- (0.4886,1.0823) -- (0.4452,1.5858) -- (-0.0311,1.7548) -- cycle;
\node[font=\scriptsize] at (0.1025,1.3210) {10};
\filldraw[fill=k9!55, draw=black, line width=0.3pt] (1.1664,-0.6706) -- (1.6488,-1.2948) -- (2.0912,-0.9915) -- (2.0478,-0.4879) -- (1.5715,-0.3189) -- cycle;
\node[font=\scriptsize] at (1.7052,-0.7528) {10};
\filldraw[fill=k8!55, draw=black, line width=0.3pt] (-1.9004,-1.8043) -- (-1.8242,-1.9030) -- (-1.0027,-1.7287) -- (-0.9854,-1.6744) -- (-1.4678,-1.0503) -- (-1.5247,-1.0533) -- cycle;
\node[font=\scriptsize] at (-1.4509,-1.5357) {9};
\filldraw[fill=k8!55, draw=black, line width=0.3pt] (-0.8689,0.6491) -- (-0.7926,0.5504) -- (0.0289,0.7246) -- (0.0462,0.7789) -- (-0.4362,1.4031) -- (-0.4931,1.4001) -- cycle;
\node[font=\scriptsize] at (-0.4193,0.9177) {9};
\filldraw[fill=k8!55, draw=black, line width=0.3pt] (0.7338,-1.4247) -- (0.8100,-1.5233) -- (1.6315,-1.3491) -- (1.6488,-1.2948) -- (1.1664,-0.6706) -- (1.1095,-0.6737) -- cycle;
\node[font=\scriptsize] at (1.1833,-1.1560) {9};
\filldraw[fill=k8!55, draw=black, line width=0.3pt] (1.7653,1.0287) -- (1.8416,0.9300) -- (2.6631,1.1042) -- (2.6804,1.1586) -- (2.1980,1.7827) -- (2.1411,1.7797) -- cycle;
\node[font=\scriptsize] at (2.2149,1.2973) {9};
\filldraw[fill=k7!55, draw=black, line width=0.3pt] (-2.4927,-0.1862) -- (-2.0103,-0.8103) -- (-1.9534,-0.8073) -- (-1.5777,-0.0563) -- (-1.6539,0.0424) -- (-2.4754,-0.1319) -- cycle;
\node[font=\scriptsize] at (-2.0272,-0.3249) {8};
\filldraw[fill=k7!55, draw=black, line width=0.3pt] (-1.4611,2.2672) -- (-0.9787,1.6430) -- (-0.9218,1.6460) -- (-0.5461,2.3970) -- (-0.6224,2.4957) -- (-1.4438,2.3215) -- cycle;
\node[font=\scriptsize] at (-0.9957,2.1284) {8};
\filldraw[fill=k7!55, draw=black, line width=0.3pt] (-0.8900,-2.2599) -- (-0.4077,-2.8841) -- (-0.3508,-2.8810) -- (0.0250,-2.1301) -- (-0.0513,-2.0314) -- (-0.8728,-2.2056) -- cycle;
\node[font=\scriptsize] at (-0.4246,-2.3987) {8};
\filldraw[fill=k7!55, draw=black, line width=0.3pt] (0.1415,0.1934) -- (0.6239,-0.4307) -- (0.6808,-0.4277) -- (1.0565,0.3233) -- (0.9803,0.4220) -- (0.1588,0.2478) -- cycle;
\node[font=\scriptsize] at (0.6070,0.0547) {8};
\filldraw[fill=k6!55, draw=black, line width=0.3pt] (-2.6053,0.3450) -- (-2.4754,-0.1319) -- (-1.6539,0.0424) -- (-1.6903,0.4748) -- (-2.1456,0.7026) -- (-2.5880,0.3993) -- cycle;
\node[font=\scriptsize] at (-2.1931,0.3054) {7};
\filldraw[fill=k6!55, draw=black, line width=0.3pt] (-1.5738,2.7984) -- (-1.4438,2.3215) -- (-0.6224,2.4957) -- (-0.6588,2.9282) -- (-1.1140,3.1560) -- (-1.5565,2.8527) -- cycle;
\node[font=\scriptsize] at (-1.1615,2.7587) {7};
\filldraw[fill=k6!55, draw=black, line width=0.3pt] (-1.0027,-1.7287) -- (-0.8728,-2.2056) -- (-0.0513,-2.0314) -- (-0.0877,-1.5989) -- (-0.5430,-1.3711) -- (-0.9854,-1.6744) -- cycle;
\node[font=\scriptsize] at (-0.5905,-1.7684) {7};
\filldraw[fill=k6!55, draw=black, line width=0.3pt] (0.0289,0.7246) -- (0.1588,0.2478) -- (0.9803,0.4220) -- (0.9439,0.8545) -- (0.4886,1.0823) -- (0.0462,0.7789) -- cycle;
\node[font=\scriptsize] at (0.4411,0.6850) {7};
\filldraw[fill=k6!55, draw=black, line width=0.3pt] (1.6315,-1.3491) -- (1.7614,-1.8260) -- (2.5829,-1.6517) -- (2.5465,-1.2193) -- (2.0912,-0.9915) -- (1.6488,-1.2948) -- cycle;
\node[font=\scriptsize] at (2.0437,-1.3887) {7};
\filldraw[fill=k5!55, draw=black, line width=0.3pt] (-1.6903,0.4748) -- (-1.6539,0.0424) -- (-1.5777,-0.0563) -- (-1.1683,-0.2006) -- (-0.7562,0.1179) -- (-0.7926,0.5504) -- (-0.8689,0.6491) -- (-1.2782,0.7933) -- cycle;
\node[font=\scriptsize] at (-1.2233,0.2964) {6};
\filldraw[fill=k5!55, draw=black, line width=0.3pt] (-0.6588,2.9282) -- (-0.6224,2.4957) -- (-0.5461,2.3970) -- (-0.1367,2.2528) -- (0.2754,2.5713) -- (0.2390,3.0037) -- (0.1627,3.1024) -- (-0.2466,3.2467) -- cycle;
\node[font=\scriptsize] at (-0.1917,2.7497) {6};
\filldraw[fill=k5!55, draw=black, line width=0.3pt] (-0.0877,-1.5989) -- (-0.0513,-2.0314) -- (0.0250,-2.1301) -- (0.4343,-2.2743) -- (0.8464,-1.9558) -- (0.8100,-1.5233) -- (0.7338,-1.4247) -- (0.3244,-1.2804) -- cycle;
\node[font=\scriptsize] at (0.3794,-1.7774) {6};
\filldraw[fill=k5!55, draw=black, line width=0.3pt] (0.9439,0.8545) -- (0.9803,0.4220) -- (1.0565,0.3233) -- (1.4659,0.1790) -- (1.8780,0.4975) -- (1.8416,0.9300) -- (1.7653,1.0287) -- (1.3560,1.1730) -- cycle;
\node[font=\scriptsize] at (1.4109,0.6760) {6};
\filldraw[fill=k4!55, draw=black, line width=0.3pt] (-1.8242,-1.9030) -- (-1.7878,-2.3355) -- (-1.3325,-2.5632) -- (-0.8900,-2.2599) -- (-0.8728,-2.2056) -- (-1.0027,-1.7287) -- cycle;
\node[font=\scriptsize] at (-1.2850,-2.1660) {5};
\filldraw[fill=k4!55, draw=black, line width=0.3pt] (-0.7926,0.5504) -- (-0.7562,0.1179) -- (-0.3009,-0.1099) -- (0.1415,0.1934) -- (0.1588,0.2478) -- (0.0289,0.7246) -- cycle;
\node[font=\scriptsize] at (-0.2534,0.2874) {5};
\filldraw[fill=k4!55, draw=black, line width=0.3pt] (0.8100,-1.5233) -- (0.8464,-1.9558) -- (1.3017,-2.1836) -- (1.7442,-1.8803) -- (1.7614,-1.8260) -- (1.6315,-1.3491) -- cycle;
\node[font=\scriptsize] at (1.3492,-1.7864) {5};
\filldraw[fill=k4!55, draw=black, line width=0.3pt] (1.8416,0.9300) -- (1.8780,0.4975) -- (2.3333,0.2698) -- (2.7757,0.5731) -- (2.7930,0.6274) -- (2.6631,1.1042) -- cycle;
\node[font=\scriptsize] at (2.3808,0.6670) {5};
\filldraw[fill=k3!55, draw=black, line width=0.3pt] (-2.1890,1.2062) -- (-2.1456,0.7026) -- (-1.6903,0.4748) -- (-1.2782,0.7933) -- (-1.3838,1.2913) -- (-1.8601,1.4603) -- cycle;
\node[font=\scriptsize] at (-1.7578,0.9881) {4};
\filldraw[fill=k3!55, draw=black, line width=0.3pt] (-0.5864,-0.8676) -- (-0.5430,-1.3711) -- (-0.0877,-1.5989) -- (0.3244,-1.2804) -- (0.2188,-0.7824) -- (-0.2575,-0.6134) -- cycle;
\node[font=\scriptsize] at (-0.1552,-1.0856) {4};
\filldraw[fill=k3!55, draw=black, line width=0.3pt] (0.4452,1.5858) -- (0.4886,1.0823) -- (0.9439,0.8545) -- (1.3560,1.1730) -- (1.2504,1.6709) -- (0.7741,1.8399) -- cycle;
\node[font=\scriptsize] at (0.8764,1.3677) {4};
\filldraw[fill=k3!55, draw=black, line width=0.3pt] (2.0478,-0.4879) -- (2.0912,-0.9915) -- (2.5465,-1.2193) -- (2.9586,-0.9008) -- (2.8530,-0.4028) -- (2.3767,-0.2338) -- cycle;
\node[font=\scriptsize] at (2.4790,-0.7060) {4};
\filldraw[fill=k2!55, draw=black, line width=0.3pt] (-2.9351,-0.4895) -- (-2.8917,-0.9930) -- (-2.4154,-1.1620) -- (-2.0103,-0.8103) -- (-2.4927,-0.1862) -- cycle;
\node[font=\scriptsize] at (-2.5490,-0.7282) {3};
\filldraw[fill=k2!55, draw=black, line width=0.3pt] (-1.9036,1.9639) -- (-1.8601,1.4603) -- (-1.3838,1.2913) -- (-0.9787,1.6430) -- (-1.4611,2.2672) -- cycle;
\node[font=\scriptsize] at (-1.5175,1.7251) {3};
\filldraw[fill=k2!55, draw=black, line width=0.3pt] (-0.3009,-0.1099) -- (-0.2575,-0.6134) -- (0.2188,-0.7824) -- (0.6239,-0.4307) -- (0.1415,0.1934) -- cycle;
\node[font=\scriptsize] at (0.0852,-0.3486) {3};
\filldraw[fill=k2!55, draw=black, line width=0.3pt] (0.7306,2.3435) -- (0.7741,1.8399) -- (1.2504,1.6709) -- (1.6555,2.0226) -- (1.1731,2.6468) -- cycle;
\node[font=\scriptsize] at (1.1167,2.1048) {3};
\filldraw[fill=k2!55, draw=black, line width=0.3pt] (2.3333,0.2698) -- (2.3767,-0.2338) -- (2.8530,-0.4028) -- (3.2581,-0.0511) -- (2.7757,0.5731) -- cycle;
\node[font=\scriptsize] at (2.7194,0.0310) {3};
\filldraw[fill=k1!55, draw=black, line width=0.3pt] (-2.4154,-1.1620) -- (-2.3098,-1.6600) -- (-1.9004,-1.8043) -- (-1.5247,-1.0533) -- (-1.9534,-0.8073) -- (-2.0103,-0.8103) -- cycle;
\node[font=\scriptsize] at (-2.0190,-1.2162) {2};
\filldraw[fill=k1!55, draw=black, line width=0.3pt] (-1.3838,1.2913) -- (-1.2782,0.7933) -- (-0.8689,0.6491) -- (-0.4931,1.4001) -- (-0.9218,1.6460) -- (-0.9787,1.6430) -- cycle;
\node[font=\scriptsize] at (-0.9874,1.2371) {2};
\filldraw[fill=k1!55, draw=black, line width=0.3pt] (0.2188,-0.7824) -- (0.3244,-1.2804) -- (0.7338,-1.4247) -- (1.1095,-0.6737) -- (0.6808,-0.4277) -- (0.6239,-0.4307) -- cycle;
\node[font=\scriptsize] at (0.6152,-0.8366) {2};
\filldraw[fill=k1!55, draw=black, line width=0.3pt] (1.2504,1.6709) -- (1.3560,1.1730) -- (1.7653,1.0287) -- (2.1411,1.7797) -- (1.7124,2.0257) -- (1.6555,2.0226) -- cycle;
\node[font=\scriptsize] at (1.6468,1.6168) {2};
\draw[dashed, line width=0.8pt] (-1.8329,-1.4165) -- (0.8013,-1.0369) -- (1.8329,1.4165) -- (-0.8013,1.0369) -- cycle;
\end{tikzpicture}
\caption{The $11$-colouring of Theorem 1 near one period, with the cells scaled to diameter $1$. Each cell carries its colour $1,\dots,11$; cells of the same colour are translates of each other by the period lattice. The dashed parallelogram is spanned by the period vectors $B_0,B_1$ of Table 2. Drawn from the certificate by \texttt{paper/figures/make\_fig1.py} (coordinates rounded for drawing only).}
\end{figure}

# 2. Periodic Voronoi colourings

Let $B_0,B_1\in\R^2$ be linearly independent, $\Lambda=\Z B_0+\Z B_1$, and let $s_1,\dots,s_N\in\R^2$ lie in pairwise different cosets of $\Lambda$. The *sites* are the points of $X=\bigcup_i (s_i+\Lambda)$. The Voronoi cell of a site $x$ is $V(x)=\{p\in\R^2:\ |p-x|\le|p-y|\ \text{for all } y\in X\}$. Since $X$ is a discrete periodic set, each $V(x)$ is a compact convex polygon, the cells cover the plane, two different cells meet at most in boundary points, and $V(s_i+t)=V(s_i)+t$ for $t\in\Lambda$. Given colours $\kappa:\{1,\dots,N\}\to\{1,\dots,k\}$, colour each point $p$ by $\kappa(i)$ for one cell $V(s_i+t)$ containing $p$ (for a point on several cells, choose any of them).

Let $D$ be the largest diameter of a cell, and let $\delta$ be the infimum of $\operatorname{dist}(V(s_i+t),V(s_j+u))$ over all pairs of different cells with $\kappa(i)=\kappa(j)$. By translation invariance it is enough to take $t=0$; only finitely many $u$ give a distance below any fixed bound, so $\delta$ is a minimum.

**Lemma 2.** *If $\delta>0$, then for every $d$ with $d<\delta/D$ the plane has a $k$-colouring avoiding $[1,d]$.*

*Proof.* Let $p,q$ be points of the same colour. If they were coloured from the same cell, then $|p-q|\le D$. Otherwise they lie in two different cells of the same colour, so $|p-q|\ge\delta$. Since $d<\delta/D$, there is $\lambda$ with $d/\delta<\lambda<1/D$. Scale the colouring by $\lambda$ (colour $\lambda p$ as $p$). Two points of the same colour of the scaled colouring are at distance at most $\lambda D<1$ or at least $\lambda\delta>d$, so no such distance lies in $[1,d]$. $\square$

In the colouring of Theorem 1, $N=k=11$ and $\kappa$ is a bijection, so each colour class is the union of the translates of a single cell by $\Lambda$.

# 3. The colouring

All coordinates of the certificate have denominator $10^6$. The period vectors are
$$B_0=(2.634204,\ 0.379625),\qquad B_1=(1.031569,\ 2.453361),$$
and the sites are $s_i=f_{i,0}B_0+f_{i,1}B_1$ with the fractional coordinates of Table 2. The same data are in the archive as `verify/k11_colouring.json`, as exact fractions.

| Site | Colour | $10^6 f_{i,0}$ | $10^6 f_{i,1}$ |
|---|---|---|---|
| 1 | 1 | 281026 | 379374 |
| 2 | 11 | 978667 | 355145 |
| 3 | 10 | 302130 | 51918 |
| 4 | 9 | 169474 | 919250 |
| 5 | 8 | 741149 | 490926 |
| 6 | 7 | 605365 | 728447 |
| 7 | 6 | 955312 | 705088 |
| 8 | 5 | 305258 | 681729 |
| 9 | 4 | 629597 | 30802 |
| 10 | 3 | 608493 | 358258 |
| 11 | 2 | 931956 | 55031 |

: The certificate: fractional coordinates of the $11$ sites with respect to $B_0,B_1$, and their colours.

**Computational result 3.** *For the sites of Table 2, with $\kappa$ as in Table 2:*

1. *the $11$ Voronoi cells of one period are eight hexagons, two pentagons (colours $3$ and $10$) and one octagon (colour $6$), and their areas add up to $|\det(B_0,B_1)|$;*
2. *$D^2\approx1.0000015754$, attained by the cell of colour $11$;*
3. *$\delta^2\approx3.0180142109$, attained by the cell of colour $4$ and its translate by $-B_0+B_1$;*
4. *$d_0^2=\delta^2/D^2$ is a rational number whose numerator and denominator have $136$ digits each, $d_0^2\approx3.0180094563>1.73724^2=3.0180028176$.*

*The exact fractions $D^2$, $\delta^2$ and $d_0^2$ are printed in full in the replay logs `logs/check_halfplane.log` and `logs/check_minkowski.log`.*

*Proof of Theorem 1.* By Computational result 3, $\delta>0$ and $\delta/D=d_0>1.73724$. Lemma 2 applied with $d=1.73724$, and with any $d<d_0$, gives the colourings. $\square$

The search that found the colouring is described in Section 5. The float optimum of that search is about $1.737245$; the certificate rounds it to denominator $10^6$ and loses about $3\cdot10^{-6}$. We make no claim that $d_0$ is optimal for $11$ colours, even among colourings of this type.

# 4. How Computational result 3 is checked

Three programs in `verify/` compute $D^2$, $\delta^2$ and their ratio from the certificate. They use Python's exact rational numbers only; no floating-point value enters any decision. Each ends with an assertion that $d_0^2>3.0180028176$ and prints its success line only after all assertions hold. The programs use different algorithms for each step; the third was written later than the first two and shares no code with them.

| Step | `check_halfplane.py` | `check_delaunay.py` | `check_minkowski.py` |
|---|---|---|---|
| Cells | a large square clipped by bisector half-planes | hulls of circumcentres of site triples with empty circumcircles | enumeration of feasible intersections of pairs of bisector lines |
| Why no site is missed | every cell vertex lies within half the search radius of its site | window size proved from the smallest eigenvalue of the Gram matrix; area identity | as in the first column |
| Tiling check | areas add up to $|\det(B_0,B_1)|$ | areas add up to $|\det(B_0,B_1)|$ | areas add up; each site strictly inside its cell |
| Distance of two cells | vertex-to-edge distances | edge-to-edge distances | distance from $0$ to the Minkowski difference |
| Which translates | all with centre distance up to an explicit bound, and $\delta^2<16D^2$ asserted | integer box from the Gram eigenvalue bound, and $\delta^2<16D^2$ asserted | two passes, the second with a radius computed from the first minimum |

: The three exact checkers.

The cell computation of the first and third checkers is sound for the following reason. Suppose a convex polygon $P$ containing $s_i$ is the intersection of the half-planes $\{p: |p-s_i|\le|p-y|\}$ for all sites $y$ within distance $\rho$ of $s_i$, and every vertex of $P$ lies within distance $r<\rho/2$ of $s_i$. Then for a site $y$ with $|y-s_i|>\rho$ and any $p\in P$, $|p-y|\ge|y-s_i|-|p-s_i|>2r-r\ge|p-s_i|$, so $y$ does not cut $P$, and $P=V(s_i)$. For the pair search, a cell lies in the disc of radius $r$ around its site, so two cells at distance below $\delta_1$ have sites at distance below $\delta_1+2r$; this bounds the translates that must be examined once some same-colour pair at distance $\delta_1$ is known. The second checker instead computes Voronoi vertices directly; every vertex it accepts is a true Voronoi vertex, so each hull is contained in the true cell, and the area identity then forces equality.

The stress test `verify/stress.py` checks that all three programs return the same exact fraction for $d_0^2$; that they return the known values $1/2$ and $2$ for the colourings of the square grid by $2\times2$ and $3\times3$ blocks of unit squares (whose Voronoi diagrams have four cells at each vertex); that a change of period basis, a common translation of the sites and a uniform scaling leave $d_0^2$ unchanged; and that eleven mutated inputs are rejected (a claimed bound just above the true value, two colours merged, five sites moved by $10^{-3}$ in fractional coordinates, the lattice stretched by $1.001$ in one direction, a repeated site, a site outside the period, a missing colour). Last, it samples $1500$ points, colours each by its nearest site (no cell computation is used for the colouring), and checks in floating point that every pair of sampled points of the same colour obeys one of the two distance bounds in the proof of Lemma 2.

# 5. How the colouring was found

We searched periodic Voronoi colourings with a fixed number $N$ of sites per period and $k$ colours: random sites and lattice, a SAT solver to choose the colour of each site, and local optimisation (sequential quadratic programming) of the sites and the lattice with the colouring fixed, maximising the smallest same-colour cell distance subject to cell diameter at most $1$. With $N=k=11$, one of $17$ random starts moved past $\sqrt3$, and twelve restarts of the local optimisation from it converged to the same value $1.737245$. The same search with $10$ colours, and with $22$ sites and $11$ colours, did not exceed $\sqrt3$. These search observations are not claims. The idea behind the search was to free the colouring from congruent tiles: the cells are not all congruent; they include pentagons, hexagons and an octagon of several different areas (Figure 1).

# 6. Scope

Theorem 1 is a lower bound for one number of colours. We do not know whether $1.73724$ is close to the best possible for $11$ colours, and we do not claim any statement about $10$ colours, where $\sqrt3$ remains the best value we know. Parts describes a configuration of three tiles around a vertex that blocked his attempts for $11$ colours [Par23, Section 6]; we have not analysed how the colouring here avoids it. The proof of Theorem 1 rests on Computational result 3, which is checked by the programs above and not by hand.

**Search for earlier work.** On 24 December 2026 we searched arXiv, OpenAlex (with citing works of [Par23] and [CJW22]), a theorem-statement index, zbMATH Open, Zenodo (by title and by relevance), GitHub (repositories, code, issues and pull requests, including google-deepmind/formal-conjectures), the Hexagon repository and the web, for colourings of the plane avoiding a distance interval with $10$ or $11$ colours. We found no colouring with $11$ colours and $d>\sqrt3$. The works citing [Par23] that we could read do not treat this question. One citing work could not be checked: A. Soifer's 2024 survey book on colouring problems (Springer), whose chapters we could not access. The archive contains the dated search log. This is not a claim of priority.

# 7. Verification

The archive contains the certificate, the three checkers, the stress test and replay logs from a fresh unzip. With Python 3 (standard library only; no `-O`):

```
cd verify
python3 check_halfplane.py
python3 check_delaunay.py
python3 check_minkowski.py
python3 stress.py
```

On the development machine these take about 1.2, 17, 1.2 and 80 seconds. What the code does not check: Lemma 2 and the soundness arguments of Section 4 are proved on paper; the values quoted from [Par23], [CJW22] and [dGP22] are read from those papers; [Iva07] was not accessible to us and is cited as credited in [CJW22].

**Author contributions and tools.** The search, the checkers and the text were produced with substantial help from AI systems; the author directed the work and is responsible for the content.

# References

- [CJW22] J. Chybowska-Sokół, K. Junosza-Szaniawski and K. Węsek, Coloring distance graphs on the plane, arXiv:2201.04499v1 (12 January 2022); Discrete Mathematics 346(7) (2023) 113441, doi:10.1016/j.disc.2023.113441. Section numbers refer to the arXiv version.
- [dGP22] A. D. N. J. de Grey and J. Parts, Tiling the plane with hexagons: improved separations for $k$-colourings, arXiv:2206.12635v1 (25 June 2022). Section and table numbers refer to this version.
- [Iva07] L. L. Ivanov, On the chromatic numbers of $\mathbb{R}^2$ and $\mathbb{R}^3$ with intervals of forbidden distances, Electronic Notes in Discrete Mathematics 29 (2007) 159–162, <https://doi.org/10.1016/j.endm.2007.07.026>. Not accessible to us; cited as credited in [CJW22].
- [Par23] J. Parts, More certainty in coloring the plane with a forbidden distance interval, arXiv:2303.14722v1 (26 March 2023); Geombinatorics 32(4) (2023) 159–185. Table and section numbers refer to the arXiv version.
