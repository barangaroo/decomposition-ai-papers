---
title: "The Largest Total Area of Four Congruent Squares Carried Rigidly Around a Corner"
subtitle: "In a corridor of unit width the maximum is $(3+2\\sqrt2)/4$, attained by a staircase (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "27 December 2026 · doi:10.5281/zenodo.25679848 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

Let $M_n$ be the supremum of the total area of $n$ congruent closed squares with pairwise disjoint interiors that can be moved, as one rigid assembly, around the right-angled corner of an L-shaped corridor of unit width. M. Jaccon asked on MathOverflow whether a staircase of three squares is optimal; the question also pictures a four-square arrangement and describes it as conjectured optimal; Z. He proved the three-square case. We prove that
$$M_4=\frac{3+2\sqrt2}{4}=1.4571\ldots,$$
attained, for example, by four parallel squares, two adjacent central squares on the floor and one raised outer square on each side. Equivalently, four unit squares in some fixed arrangement can turn the corner of a corridor of width $w$ exactly when $w\ge 4(\sqrt2-1)$. The squares may have any orientations and need not form a connected set, and the motion may turn back and forth. The proof adapts He's placement criterion, compulsory angle and separation argument. For four squares the obstruction compares two points, one in each central square, whose horizontal order is fixed by the sections of the two squares on a common horizontal line; the points themselves need not lie on that line. After a half-angle substitution the separation inequality becomes 16 polynomials in two variables, and the two motion inequalities become two quartics in one variable. These are certified by sign checks of 1066 exact coefficients in $\mathbb Z[\sqrt2]$, done by two programs that compute the coefficients in different ways. Everything else is proved on paper. Not peer reviewed.

# 1. Introduction and prior work

The moving-sofa problem asks for the largest planar region that can be carried around the corner of an L-shaped corridor of unit width; Gerver [3] constructed a candidate region, and Baek [4, Theorem 1.1.1] gives a proof that Gerver's region has the largest area among such regions, which are required to be connected [4, Definition 1.1.2]. Jaccon [1] asked the question for a rigid assembly of congruent squares. For $n\ge1$ let $M_n$ be the supremum of the total area of $n$ congruent closed squares with pairwise disjoint interiors that can pass the corner of a unit-width L-shaped corridor as a single rigid assembly. Jaccon states $M_1=1$ and $M_2=1.162\ldots$, the latter as a root of an explicit polynomial of degree eight with an outline of the proof, gives the lower bound $M_3\ge(36+24\sqrt2)/49$ from a staircase of three squares, notes that deleting a square gives $M_n\le\frac{n}{n-1}M_{n-1}$ for $n\ge2$, and asks whether the staircase is optimal. In the sentence that introduces the second picture of the question, the pictured configurations for three and four squares are described as conjectured to be optimal. No value is given for four squares. He [2, Theorem 1] proved $M_3=(36+24\sqrt2)/49$.

We determine $M_4$. An optimal assembly is the four-square arrangement of Jaccon's picture, made exact: unit squares centred at $(\pm\tfrac12,0)$ and $(\pm\tfrac32,d)$ with $d=4\sqrt2-5$ (Figure 1). We follow the structure of He's proof: a criterion for fitting at a fixed orientation [2, §2], an orientation that every crossing of a corridor narrower than the optimum must pass [2, §3], and a separation inequality for neighbouring squares in the incoming strip [2, §4]. He's obstruction uses one point of the middle square. With two central squares the analogous single point is not available. We use one point in each central square. A common horizontal line meets both central squares; disjointness orders the two sections, and each point is chosen with abscissa on the inner side of its section's inner endpoint, which orders the points horizontally although they generally lie off the line.

![The staircase of four unit squares in the corridor of least width $W=4(\sqrt2-1)$, drawn to scale from the exact formulas. (a) The incoming pose: the assembly has height $W$. (b) At angle $\pi/4$ the boundary of the assembly passes through the inner corner (dot); the estimate in the proof of Proposition 7 holds with equality there. (c) The outgoing pose. The two raised outer squares are hatched. Section 4 proves that the turn is possible at every angle $0\le\theta\le\pi/2$; Theorem 1 shows that no assembly of four unit squares passes a narrower corridor.](figures/fig1_motion.pdf){width=96%}

Table 1 places the result among the known values. Deleting one square from an optimal four-square assembly gives an assembly of three, so $M_4\le\frac43M_3=(48+32\sqrt2)/49=1.9031\ldots$ follows from He's theorem; Theorem 1 gives the exact value $1.4571\ldots$. We found no earlier statement of the value of $M_4$ or of its optimality. We searched arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH, Zenodo, DataCite, TheoremSearch, Hexagon, the World Research State index, MathOverflow and GitHub on 27 December 2026. This is not a claim of priority.

| Source | $n$ | Statement |
|:---------------|:---|:----------------------------------------------|
| Jaccon [1] | 1, 2 | $M_1=1$; $M_2=1.162\ldots$, a root of an explicit octic, with a proof outline |
| Jaccon [1] | 3 | staircase lower bound $M_3\ge(36+24\sqrt2)/49=1.4273\ldots$; asks whether it is optimal |
| Jaccon [1] | $n\ge2$ | $M_n\le\frac{n}{n-1}M_{n-1}$ by deleting a square |
| He [2, Thm. 1] | 3 | $M_3=(36+24\sqrt2)/49$ |
| Jaccon [1] | 4 | a four-square arrangement pictured and conjectured optimal; no value stated |
| this paper, Thm. 1 | 4 | $M_4=(3+2\sqrt2)/4=1.4571\ldots$; least corridor width for unit squares $4(\sqrt2-1)$ |

: Known values of $M_n$. The bound $M_4\le\frac43 M_3=1.9031\ldots$ follows from the third and fourth rows.

# 2. Results

Throughout, a square is closed, and an assembly of squares is held in a fixed relative position. A crossing is a continuous rigid motion of the assembly in the closed corridor from a pose wholly in one arm to a pose wholly in the other.

**Theorem 1.** Four congruent closed squares with pairwise disjoint interiors, in arbitrary fixed relative positions and orientations, can cross the corner of an L-shaped corridor of unit width only if their total area is at most
$$M_4=\frac{3+2\sqrt2}{4}.$$
The staircase assembly of Figure 1 attains this area. Equivalently, four unit squares in some fixed arrangement can cross the corner of a corridor of width $w$ if and only if $w\ge W:=4(\sqrt2-1)$.

The squares may touch each other and the walls, need not form a connected set, and need not have parallel sides; the motion may rotate in either direction and reverse. The equivalence holds because scaling a crossing of unit squares in width $w$ by $1/w$ gives a crossing of squares of side $1/w$ in width one, with total area $4/w^2$, and $4/W^2=(3+2\sqrt2)/4$.

# 3. Proof of the lower bound on the width

Scale the squares to side one. Put
$$W=4(\sqrt2-1)=1.6568\ldots,\qquad d=W-1=4\sqrt2-5=0.6568\ldots .$$
Then $4-W=\sqrt2\,W$ and $0<d<0.66<1/\sqrt2$. The corridor of width $w$ is
$$\{(x,y): x\le0,\ y\ge0,\ \text{and}\ (x\ge-w\ \text{or}\ y\le w)\},$$
with incoming arm $\{x\le 0,\ 0\le y\le w\}$ and outgoing arm $\{-w\le x\le 0,\ y\ge0\}$; a crossing in the opposite direction is the same motion in reverse time. Suppose that four unit squares cross a corridor of width $w<W$. A unit square fits only if $w\ge1$, so $1\le w<W$. We derive a contradiction. Table 2 shows how the steps fit together.

| Step | Statement | Where proved | Evidence |
|:-----------|:------------------------------------|:--------|:------|
| Lemma 1 | a pose fits iff every point has a deficit at most $w$ | §3.1 | paper |
| Lemma 2 | if $w<W$, every crossing passes the angle $+\pi/4$ | §3.2 | paper |
| Lemma 3 | at $+\pi/4$, two ordered points with large deficits give a contradiction | §3.3 | paper |
| Lemma 4 | inequality (1) on the whole range of tilts | §3.4, §5 | code |
| Lemma 5 | separation of neighbouring squares; with Lemma 4 gives inequality (2) | §3.4 | paper |
| Lemma 6 | the two ordered points exist; with Lemmas 3–5 this contradicts $w<W$ | §3.5 | paper |
| Proposition 7 | the staircase crosses width $W$ | §4 | paper |
| Lemma 8 | the two motion inequalities used in Proposition 7 | §4, §5 | code |

: Map of the proof of Theorem 1. Lemmas 1–6 show that $w<W$ is impossible; Proposition 7 with Lemma 8 shows that $w=W$ is possible.

## 3.1 Fitting at a fixed orientation

Fix the orientation of the assembly and consider it before translation. Let $X$ be its largest abscissa and $Y_0$ its smallest ordinate. A point $(x,y)$ of the assembly has the two **deficits** $X-x$ and $y-Y_0$.

**Lemma 1.** The assembly, at the given orientation, can be translated into the corridor of width $w$ if and only if every point has a deficit at most $w$. The numbers $X$ and $Y_0$ depend continuously on the orientation.

*Proof.* This is He's criterion [2, §2, (2)] in our coordinates. A translation that keeps the assembly in $x\le0$, $y\ge0$ moves every point to abscissa at most $x-X$ and ordinate at least $y-Y_0$. The point lies in the corridor exactly when its abscissa is at least $-w$ or its ordinate at most $w$. Translation by $(-X,-Y_0)$ puts every point with a deficit at most $w$ in the corridor; conversely a point whose two deficits both exceed $w$ lies outside the corridor after every admissible translation. $X$ and $Y_0$ are maxima and minima of finitely many vertex coordinates, which are continuous in the orientation. $\square$

## 3.2 The compulsory orientation

In the incoming pose each square contains its inscribed disk of radius $1/2$, and these disks have disjoint interiors, so any two centres are at distance at least one. Every centre is at least $1/2$ from both lines bounding the strip $0\le y\le w$, so any two centre ordinates differ by at most $w-1<d$. Order the squares $1,2,3,4$ by increasing centre abscissa and write $(x_i,y_i)$ for the centres. Each gap $x_{i+1}-x_i$ is at least $\sqrt{1-d^2}>3/4$, since $1-d^2>9/16$; hence $x_4-x_1>9/4$.

Let $\theta$ be a continuous real angle of the rotation of the assembly relative to its incoming pose, with $\theta=0$ at the start and positive angles counterclockwise. The relative motion preserves orientation, because the orientation sign of a continuous path of isometries is constant.

**Lemma 2.** If $w<W$, every crossing passes an orientation with $\theta=+\pi/4$.

*Proof.* Let $(\Delta x,\Delta y)=(x_4-x_1,y_4-y_1)$, so $\Delta x>9/4$ and $|\Delta y|<d$. For $|\theta|\le\pi/4$ the horizontal component of the rotated vector is $\Delta x\cos\theta-\Delta y\sin\theta>(9/4-d)/\sqrt2>d$. In the outgoing strip all centre abscissae differ by at most $w-1<d$. So the final value of $\theta$ lies outside $[-\pi/4,\pi/4]$, and by continuity $\theta$ takes the value $\pi/4$ or $-\pi/4$.

At $\theta=-\pi/4$ the point $(x,y)$ goes to $((x+y)/\sqrt2,(y-x)/\sqrt2)$, so the rotated centre of square 4 lies to the right of and below the rotated centre of square 1 by more than $(9/4-d)/\sqrt2$ in each coordinate. Take the point of the inscribed disk of square 1 at displacement $(-1,1)/(2\sqrt2)$ from its rotated centre. Square 4 extends at least $1/2$ to the right of and below its centre. Both deficits of the chosen point therefore exceed $(9/4-d)/\sqrt2+1/2+1/(2\sqrt2)>W$, so by Lemma 1 the angle $-\pi/4$ is infeasible. Hence $\theta$ takes the value $+\pi/4$. The argument uses only continuity of $\theta$, so it applies to motions that reverse or wind. $\square$

## 3.3 The deficits at the angle $+\pi/4$

At $\theta=\pi/4$ the point $(x,y)$ goes to $((x-y)/\sqrt2,(x+y)/\sqrt2)$. For a point $p$ of the incoming pose the two deficits, multiplied by $\sqrt2$, are
$$R(p)=\max_q(q_x-q_y)-(p_x-p_y),\qquad L(p)=(p_x+p_y)-\min_q(q_x+q_y),$$
where $q$ ranges over the assembly.

**Lemma 3.** Suppose there are points $p_2$ of square 2 and $p_3$ of square 3 with $p_{2,x}\le p_{3,x}$, $L(p_2)>\sqrt2W$ and $R(p_3)>\sqrt2W$. Then the orientation $\theta=\pi/4$ is infeasible for every $w<W$.

*Proof.* From the definitions,
$$R(p_2)+L(p_3)-L(p_2)-R(p_3)=2(p_{3,x}-p_{2,x})\ge0,$$
so $R(p_2)+L(p_3)>2\sqrt2W$ and one of $R(p_2)$, $L(p_3)$ exceeds $\sqrt2W$. If $R(p_2)>\sqrt2W$, both deficits of $p_2$ exceed $W>w$; otherwise both deficits of $p_3$ do. Lemma 1 finishes the proof. $\square$

## 3.4 Separation of neighbouring squares

Represent the orientation of a square modulo a quarter-turn by an angle in $[-\pi/4,\pi/4]$, its signed tilt; its absolute value is the **tilt**. For $t\in[0,\pi/2]$ put $h(t)=(\cos t+\sin t)/2$. A square of tilt $v$ has horizontal and vertical half-widths $h(v)$, and its support function relative to its centre in each of the directions of $x+y$ and $x-y$ equals $\cos v$.

Consider square 1 with tilt $u$ and square 2 with tilt $v$, in the incoming pose, and let $a=x_2-x_1>0$. Put
$$D=W-h(u)-h(v),\qquad B=\tfrac12+h(|u-v|).$$
Both centres lie in $h(\cdot)\le y\le w-h(\cdot)$, so $|y_2-y_1|\le w-h(u)-h(v)<D$, and $D\le W-1=d<1$.

Fix a cut height $\lambda\in\{d,\ 1/\sqrt2\}$ and put $f(v)=(1-\tan v)\tan v\,(\cos v-\lambda)$ for $v\in[0,\pi/4]$; then $f(v)\ge0$, because $\lambda\le1/\sqrt2\le\cos v$.

**Lemma 4.** For both cut heights $\lambda=d$ and $\lambda=1/\sqrt2$, for all tilts $u,v\in[0,\pi/4]$ and for each $t\in\{u,\pi/2-u,v,\pi/2-v\}$,
$$B-D\sin t+\cos t\,\bigl(\cos u+\cos v+h(u)+h(v)-4-f(v)\bigr)\ge0. \tag{1}$$

The proof is the exact sign computation of Section 5. Equality holds at $u=v=t=0$, where $B=1$, $D=d$ and the bracket equals $-1$. Either cut height suffices for the rest of the argument; the computation certifies both.

**Lemma 5.** For some $t\in\{u,\ \pi/2-u,\ v,\ \pi/2-v\}$ we have $\cos t>0$ and
$$a\cos t+D\sin t\ge B .$$
Consequently, by Lemma 4,
$$a+\cos u+\cos v+h(u)+h(v)\ge4+f(v). \tag{2}$$
The same separation statement holds for squares 2 and 3, and for squares 3 and 4 after reflecting the horizontal coordinate.

*Proof.* We repeat He's separation argument [2, §4]. The difference of the two centres lies outside the interior of the Minkowski sum of the two squares translated to have centre $0$: a point in the interior of this sum, after a slight dilation within the sum and contraction of both summands, is a difference of interior points, which would contradict disjointness. A point outside the interior of this convex polygon lies on or beyond the supporting line of one of its edges. An exposed edge of the sum is the sum of the faces of the two squares exposed in its normal direction, one of which has positive length, so the normal is an edge normal of one of the two squares. Along an edge normal of the square of tilt $u$ the two half-widths sum to $\tfrac12+h(\delta)$, where $\delta$ is the difference of the signed tilts folded into $[0,\pi/2]$; it equals $|u-v|$ when the signs agree and $u+v$ when they differ. For $u\ge v\ge0$, $h(u+v)-h(u-v)=\sin v(\cos u-\sin u)\ge0$, and symmetrically for $v\ge u$, so the sum is at least $B$. The same holds for the edge normals of the other square. So the projection of the centre difference on this normal has absolute value at least $B$. The normal has direction angle $\pm t$ or $\pi\pm t$ with $t$ as listed, so that projection has absolute value at most $a|\cos t|+|y_2-y_1|\sin t$; hence $a\cos t+D\sin t\ge B$. If $\cos t=0$ this would give $D\ge B\ge1$, which is false. Adding $a\cos t+D\sin t\ge B$ to (1) gives $\cos t\,(a+\cos u+\cos v+h(u)+h(v)-4-f(v))\ge0$, which gives (2). $\square$

For the two central squares the same argument gives a separating line whose normal $n$, oriented from square 2 to square 3, satisfies $n\cdot(c_3-c_2)\ge B\ge1$, where $c_i$ are the centres. Since $|y_3-y_2|<1$, the horizontal component of $n$ is positive. Consequently, on every horizontal line meeting both squares, the right endpoint of the section of square 2 lies at or to the left of the left endpoint of the section of square 3.

## 3.5 Two ordered points

**Lemma 6.** Points $p_2$, $p_3$ as in Lemma 3 exist. Hence, by Lemmas 2 and 3, no crossing of width $w<W$ exists.

*Proof.* Consider square 2, with tilt $v$, and use local coordinates $(\xi,\eta)$ centred at its centre, with $\xi$ pointing horizontally towards square 3 and $\eta$ upwards. Write $c=\cos v$, $s=\sin v$, $H=h(v)$, and let $Y=y_2-H$ be the height of its lowest point above the floor. Then $0\le Y\le w-c-s<W-c-s\le d$, so the horizontal line at height $\lambda$ meets the square, with $0<\lambda-Y\le c$ (since $\lambda\le1/\sqrt2\le c$). We choose a point of the square whose $\xi$-coordinate is at most the largest $\xi$ on this cut and with
$$\xi+\eta\ge c-Y-f(v). \tag{3}$$

*Signed tilt $-v$ in these coordinates, $v>0$.* The rightmost vertex is $(H,(c-s)/2)$, at height $Y+c\ge\lambda$. Below it the boundary on the right is the edge to the lowest vertex $((c-s)/2,-H)$, along which $\xi$ decreases by $s/c$ per unit of descent, so the cut ends at $\xi=H-b$ with $b=(s/c)(c+Y-\lambda)$. Instead of the cut endpoint, take the point on the upper edge, which runs from the rightmost vertex to the top vertex $(-(c-s)/2,H)$, at horizontal distance $b$ to the left of the rightmost vertex. This is possible because $0\le b\le s\le c$. Along the upper edge $\xi+\eta$ decreases by $1-s/c$ per unit of horizontal distance, so at the chosen point
$$\xi+\eta=c-\Bigl(1-\frac sc\Bigr)b=c-f(v)-\Bigl(1-\frac sc\Bigr)\frac sc\,Y\ge c-f(v)-Y,$$
and its $\xi$-coordinate equals the cut endpoint.

*Signed tilt $+v$, $v>0$.* Take the top vertex $((c-s)/2,H)$, where $\xi+\eta=c\ge c-Y-f(v)$, because $f(v)\ge0$. Let $q=\lambda-Y$ be the height of the cut above the lowest vertex $(-(c-s)/2,-H)$; the rightmost vertex $(H,-(c-s)/2)$ is at height $s$. If $q\ge s$, the cut ends on the upper right edge at $\xi=H-(s/c)(q-s)\ge H-s=(c-s)/2$, because $q\le c$. If $q<s$, it ends on the lower right edge at $\xi=-(c-s)/2+qc/s$, which is at least $(c-s)/2$ because $q>\lambda-W+c+s\ge s-s^2/c$; the last inequality is equivalent to $\lambda+1/c\ge W$, true for both cut heights since $1/c\ge1$ and $\lambda+1\ge W$.

*Tilt $0$.* Take the upper right vertex, where $\xi=1/2$ is the cut endpoint and $\xi+\eta=1=c$.

Do the same for square 3, with $\xi$ pointing to the left. Both cuts lie on the line at height $\lambda$, so the section order of §3.4 gives $p_{2,x}\le p_{3,x}$. Let $u$ be the tilt of square 1. The minimum of $q_x+q_y$ over square 1 equals $x_1+y_1-\cos u$, and $p_2=(x_2+\xi,y_2+\eta)$, so
$$L(p_2)\ge a+y_2-y_1+\cos u+\xi+\eta\ge a+h(v)+h(u)-w+\cos u+\cos v-f(v)\ge4-w,$$
using $y_1\le w-h(u)$, $y_2=Y+h(v)$, (3), and then (2) from Lemma 5. Reflecting the horizontal coordinate gives $R(p_3)\ge4-w$, using square 4. Both exceed $4-W=\sqrt2W$, as Lemma 3 requires. $\square$

# 4. The staircase crosses the corridor of width $W$

**Proposition 7.** Unit squares with centres $(\pm\tfrac12,0)$ and $(\pm\tfrac32,d)$ and sides parallel to the axes have disjoint interiors and cross the corridor of width $W$.

*Proof.* The interiors are disjoint because the open horizontal projections are disjoint. The assembly has height $1+d=W$ and width $4\ge W$. Rotate it counterclockwise through $\theta\in[0,\pi/2]$ and translate each rotated copy by $(-X,-Y_0)$ as in Lemma 1. Reflecting the unrotated assembly in the vertical axis maps it to itself; if a point goes to $(x,y)$ under rotation by $\theta$, its mirror image goes to $(-y,-x)$ under rotation by $\pi/2-\theta$, which interchanges the two deficits. So it suffices to show for $0\le\theta\le\pi/4$ that every point has a deficit at most $W$.

Put $C=\cos\theta$, $S=\sin\theta$ and $H=(C+S)/2$, the half-width of each rotated square in both coordinates. The rotated centres are $(\pm\tfrac12C,\pm\tfrac12S)$ and $(\pm\tfrac32C-dS,\ \pm\tfrac32S+dC)$, with matching signs. Since $C-dS>0$,
$$X=H+\tfrac32C-dS,\qquad Y_0=-H+\min\bigl(-\tfrac12S,\ -\tfrac32S+dC\bigr).$$
The right outer square attains $X$, so its points have $X-x\le 2H=C+S\le\sqrt2<W$. The lowest point of the left outer square is $\max(0,dC-S)$ above $Y_0$, so its points have $y-Y_0\le C+S+\max(0,dC-S)$, which is $WC\le W$ or $C+S\le\sqrt2$. For a point of a central square at rotated position $(x,y)$, the smaller deficit is at most the weighted average (the weights are those of He [2, §6])
$$\frac{S(X-x)+C(y-Y_0)}{C+S}=\frac{SX-CY_0+(-Sx+Cy)}{C+S}\le\frac{SX-CY_0+\tfrac12}{C+S},$$
because $-Sx+Cy$ is the ordinate of the point before rotation, at most $1/2$ on the central squares. With the two expressions for $Y_0$, the numerator $SX-CY_0+\tfrac12$ equals
$$1+3SC-dS^2\qquad\text{or}\qquad 1+4SC-d,$$
and by Lemma 8 both are at most $W(C+S)$. So every point has a deficit at most $W$ at every angle $0\le\theta\le\pi/2$. The translations $(-X,-Y_0)$ depend continuously on $\theta$. At $\theta=0$ the translated assembly lies in the incoming strip and reaches this pose by a horizontal translation from far inside the incoming arm; at $\theta=\pi/2$ it has width $W$ and leaves by a vertical translation into the outgoing arm. These pieces form a crossing. $\square$

At $\theta=\pi/4$ the point $(0,\tfrac12)$ of the assembly, the upper endpoint of the common vertical edge of the two central squares, goes to $(-\tfrac1{2\sqrt2},\tfrac1{2\sqrt2})$, while $X=(\tfrac52-d)/\sqrt2$ and $Y_0=(d-\tfrac52)/\sqrt2$; both of its deficits equal $(3-d)/\sqrt2=W$, so after translation it lies at the inner corner (Figure 1(b), Figure 2).

**Lemma 8.** For $0\le\theta\le\pi/4$, with $C=\cos\theta$ and $S=\sin\theta$,
$$1+3SC-dS^2\le W(C+S)\qquad\text{and}\qquad 1+4SC-d\le W(C+S).$$

The proof is the exact sign computation of Section 5. Proposition 7 and Lemma 8 complete the proof of Theorem 1, together with Lemma 6.

![The largest smaller deficit over the staircase assembly as it turns, in units of the side length, computed from the formulas of Section 4 at 401 angles in floating point for drawing. It stays at most $W=4(\sqrt2-1)$ and equals $W$ at $0$, $\pi/4$ and $\pi/2$. The program `motion.py` checks the same quantity in exact arithmetic at 2002 angles; the proof covers all angles $0\le\theta\le\pi/2$.](figures/fig2_deficit.pdf){width=78%}

# 5. Exact polynomial certificates for Lemmas 4 and 8

We work in $\mathbb Z[\sqrt2]$, reducing $(\sqrt2)^2$ to $2$. A polynomial on $[0,1]$ in a variable $x$ is mapped to a polynomial in $X\ge0$ by $x=X/(1+X)$ and multiplication by $(1+X)^n$ for a degree bound $n$; the monomial $x^j$ becomes $X^j(1+X)^{n-j}$. If every coefficient in $X$ (and in $Y$, for two variables) is nonnegative, the original polynomial is nonnegative on $[0,1)$, and at $x=1$ by continuity. An element $e+g\sqrt2$ is compared with zero exactly, by comparing $e^2$ with $2g^2$ when $e$ and $g$ have opposite signs. The coefficient of $X^kY^l$ for a polynomial with coefficients $a_{ij}$ and degree bounds $m,n$ is
$$\sum_{i=0}^k\sum_{j=0}^l a_{ij}\binom{m-i}{k-i}\binom{n-j}{l-j}.$$

Write $r=\sqrt2-1=\tan(\pi/8)$. Angles in $[0,\pi/4]$ are parametrised by their half-angle tangents in $[0,r]$.

*Lemma 8.* Put $p=rx$ and $(T,C,S)=(1+p^2,\,1-p^2,\,2p)$, so that $C/T$ and $S/T$ are the cosine and sine of $\theta$. Lemma 8 is the nonnegativity of
$$WT(C+S)-T^2-3SC+dS^2\qquad\text{and}\qquad WT(C+S)-(1-d)T^2-4SC$$
for $x\in[0,1]$. With degree bound four, after the substitution these have five and three positive coefficients respectively, and all others vanish.

*Lemma 4.* Put $a=\tan(u/2)$ and $b=\tan(v/2)$. Two charts cover $[0,r]^2$ including its boundary: $(a,b)=(rx,rxy)$ for $a\ge b$ and $(a,b)=(rxy,rx)$ for $a\le b$, with $x,y\in[0,1]$. Put
$$\begin{aligned}
 (A,C,S)&=(1+a^2,\,1-a^2,\,2a),& (V,E,J)&=(1+b^2,\,1-b^2,\,2b),\\
 K&=AV+CE+SJ+|SE-CJ|,& H&=(C+S)V+(E+J)A,\\
 G&=2WAV-H,& M&=2CV+2EA+H-8AV .
\end{aligned}$$
Since $SE-CJ=2(a-b)(1+ab)$, the absolute value is $SE-CJ$ in the first chart and $CJ-SE$ in the second. The four choices of $t$ correspond, in order, to $(Q,P,N)=(A,C,S)$, $(A,S,C)$, $(V,E,J)$, $(V,J,E)$, with $\cos t=P/Q$ and $\sin t=N/Q$. Then $K/(2AV)=B$, $G/(2AV)=D$, $M/(2AV)=\cos u+\cos v+h(u)+h(v)-4$ and $J/E=\tan v$, so the left side of (1) times $8AVE^2Q>0$ equals
$$4E^2\bigl[QK-NG+PM\bigr]-8PA(E-J)J(E-\lambda V). \tag{4}$$
Each of $A,C,S,V,E,J$ is, after clearing, homogeneous of degree 2 in $(X,1+X)$, and the three belonging to the smaller half-angle tangent are in addition homogeneous of degree 2 in $(Y,1+Y)$. Every term of (4) is a product of five such factors, which gives degree at most 10 in $x$ and the degree bound in $y$ shown in Table 3 (for example, in the first chart $E^2QK$ has $y$-degree $4+0+2$ for $Q=A$ and $4+2+2$ for $Q=V$). All coefficients after the substitution are nonnegative; Table 3 counts the positive ones.

| Chart | $(Q,P,N)$ | Degree bound in $y$ | Positive, $\lambda=1/\sqrt2$ | Positive, $\lambda=d$ | Negative |
|:--|:--|--:|--:|--:|--:|
| $a\ge b$ | $(A,C,S)$ | 6 | 69 | 68 | 0 |
|  | $(A,S,C)$ | 6 | 76 | 76 | 0 |
|  | $(V,E,J)$ | 8 | 89 | 88 | 0 |
|  | $(V,J,E)$ | 8 | 98 | 98 | 0 |
| $a\le b$ | $(A,C,S)$ | 4 | 49 | 48 | 0 |
|  | $(A,S,C)$ | 4 | 54 | 54 | 0 |
|  | $(V,E,J)$ | 2 | 29 | 26 | 0 |
|  | $(V,J,E)$ | 2 | 32 | 32 | 0 |

: Coefficient signs for expression (4) after the substitution, degree bound 10 in $x$. With the two motion polynomials of Lemma 8 (degree bound 4, five and three positive coefficients) there are 1066 coefficients in all, none negative. Output of `interpolate.py` and `expand.py`.

# 6. Verification

The archive contains five programs in `verify/`, for Python 3.9 or later, standard library only, exact integer and rational arithmetic. Each refuses to run under `python -O`. Run in `verify/`; total time under ten seconds on an Apple Silicon Mac (single thread; exact times are in `logs/`).

| Command | What it checks |
|:--------------------------|:--------------------------------------------------------|
| `python3 interpolate.py` | Section 5 by exact evaluation on an integer grid and Newton interpolation, using the degree bounds of Section 5 |
| `python3 expand.py` | Section 5 by direct symbolic expansion, with (1) rebuilt from the half-angle of $u-v$; signs by a rational enclosure of $\sqrt2$; also six auxiliary inequalities used in §3.5 (five in one variable, one between constants) and the Pythagorean identity for the parametrisation |
| `python3 constants.py` | 12 numerical checks in all about $W$ and $d$, those used in Sections 1–4 and the comparison $M_4>M_3$ from the values in Table 1, exactly in $\mathbb Q(\sqrt2)$ |
| `python3 motion.py` | Proposition 7 at 2002 exact angles, including $\pi/4$, where the largest smaller deficit equals $W$ |
| `python3 stress.py` | the stress tests described below |

: The programs. `qsqrt2.py` is a helper module for exact arithmetic in $\mathbb Q(\sqrt2)$.

The last lines of output are, in the same order:

- `INTERPOLATE OK: 1066 coefficients in Z[sqrt2], none negative, positive counts as in Table 3 for both cuts and both motion polynomials`
- `EXPAND OK: direct expansion, every coefficient positive or zero, counts as in Table 3 for both cuts, 6 auxiliary inequalities and 1 identity`
- `CONSTANTS OK: 12 exact facts about W = 4(sqrt2-1) and d = W-1`
- `MOTION OK: staircase fits the corridor of width 4(sqrt2-1) at 2002 exact angles including pi/4 (equality there, witness (0,1/2)); area 4/W^2 = (3+2sqrt2)/4`
- `STRESS OK: routes agree on 1066 coefficients, (1) at 2312 exact evaluations, 208 point constructions, 169 angle pairs, 12 mutations rejected, 6 -O refusals`

`interpolate.py` and `expand.py` are the two independent checks of Lemmas 4 and 8; they share no code. `stress.py` asserts, using the polynomials returned by `expand.py` itself and checking the array sizes, that the interpolated coefficient arrays equal exactly four times the directly expanded separation polynomials (16 polynomials, 1056 coefficients) and equal the expanded motion polynomials (2 polynomials, 10 coefficients), entry by entry. It also evaluates the left side of (1) straight from its trigonometric definition in 2312 exact evaluations on its main grid at points of $\mathbb Q(\sqrt2)$ (both cuts, all four normals, a grid of half-angle tangents in each tilt), checks equality at zero tilt, builds the points of §3.5 exactly in 208 cases on its main grid (both signs of tilt, bottom heights including both extremes, both cuts), and checks the angle facts of §3.4. It rejects 12 mutations: cut height zero in (4), for each of the two routes; outer squares not raised in the first motion polynomial; a corridor narrowed to $3(\sqrt2-1)$ in the motion polynomials; one grid value off by one; a degree bound lowered by one; the constant 4 in (1) raised to $4.01$; the point of §3.5 taken on the lower edge instead of the upper one; the staircase corridor narrowed by $10^{-6}$; one central square deleted from the staircase; a flat arrangement with all four squares on the floor; and $W$ lowered by $1/1000$ in the constant facts. `motion.py` and the point and inequality checks in `stress.py` sample finitely many angles; they test the statements, while the proofs of Lemma 4, Lemma 8 and Proposition 7 rest on the certificates and on Section 4. Logs of a run from a fresh copy of the archive are in `logs/`.

# 7. Scope and limits

- The proof is written on paper except for the polynomial certificates of Section 5, which are checked by two independent programs. It was checked by AI referees, not peer reviewed, and it is not formalised.
- The theorem concerns four squares only. We do not claim that the staircase is optimal for five or more squares, and we do not determine which four-square assemblies attain $M_4$.
- Jaccon's value of $M_2$ is quoted from the question [1], which also outlines its proof; we did not check either.
- He's paper [2] was read in full in version 1. Gerver [3] and Baek [4] are cited for context only; their content is not used.

# 8. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] M. Jaccon, *How much area can three squares squeeze around a corner?*, MathOverflow question 518136, posted 23 November 2026. <https://mathoverflow.net/questions/518136/how-much-area-can-three-squares-squeeze-around-a-corner>, read 27 December 2026.

[2] Z. He, *Maximum area of three rigid congruent squares in a right-angle corridor*, World Research State WRS-P001906, version 1, 3 December 2026. <https://worldresearchstate.com/research/papers/WRS-P001906/v/1/paper.pdf>

[3] J. L. Gerver, *On moving a sofa around a corner*, Geometriae Dedicata 42 (1992), 267–283. doi:10.1007/BF02414066

[4] J. Baek, *Optimality of Gerver's sofa*, arXiv:2411.19826v1, 2024.
