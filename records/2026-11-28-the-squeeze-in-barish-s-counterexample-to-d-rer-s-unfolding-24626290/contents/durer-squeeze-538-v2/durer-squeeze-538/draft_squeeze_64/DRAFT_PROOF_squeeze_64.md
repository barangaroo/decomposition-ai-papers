# DRAFT: no net for every squeeze `0 < s ≤ 2^-64`

**Status: draft, written 2026-11-28. Not reviewed by anyone, not formalised. Do not cite as a theorem.**
The kernel-checked result remains `s ≤ 2^-538` (the patch in `lean/`). This note replaces one
upstream lemma, `ana_cell_overlap_of_forest`, by a hand argument plus a computer certificate. Everything
else is used from Barish's Lean development as it stands.

## 0. Statement and what it rests on

**Draft theorem.** For every `0 < s ≤ 2^-64` the vertical squeeze by `s` of Barish's 276-vertex solid has
no net; the same holds for its 71-vertex cap.

It rests on four things.

1. Upstream, kernel-checked, valid for every `s > 0` (their hypotheses are only `0 < s`):
   `red_exists_connected_cell` (a connected development of the solid restricts to a connected
   development of one of the four cells), `red_facesConnected_of_isConnected` and
   `forest_rimForest_of_connected` (a connected development of a cell is hinged along every interior
   edge that is not a parent edge of some rim forest `par`), and the convexity lemmas.
2. Lemmas 1–4 below. **Hand proofs, unreviewed.**
3. The certificate `cert_beta_100.json`: every rim forest has an edge witness or a hub witness with
   allowance `β = 2^-100` (definition in §5). Found by `cegar_pen2.py`, re-derived clause by clause by
   the separately written `verify_pen2.py`, unsatisfiability confirmed by three SAT solvers.
4. The constants, checked in exact rational arithmetic by `check_constants.py`.

## 1. Setting

Template coordinates: vertex `z` has plane position `P_z` and height `t_z ∈ [0, 1]`; face `F` has
template gradient `g_F`; `κ_z > 0` is the area of the polygon of the gradients around `z`.
Cell `k` of the squeezed solid is, in template coordinates (upstream `cell_coords`, `HParams`), the
graph over the template triangle of

    h(P) = s·(l₀ + l·P) + σ₀·ε·t(P),     ε = s·2^-16,   σ₀ = ±1,   |l|² ≤ 2,

with `l = 0` for the cap (cell 0). On face `F` the gradient is `G_F = s·l + σ₀ε·g_F`. Put
`σ_F = |G_F|`, `σ = max_F σ_F`. Constants (C1): `|g_F|² ≤ 21`, so `σ² ≤ 21ε²` on the flat cell and
`σ² ≤ 2.001·s²` on a tilted cell.

A development places each face isometrically in the plane. By Lemma 0 we may assume all faces are
placed with the same orientation. Then on face `F` the development is
`φ_F(P) = R_F·M_F·P + τ_F`, where `M_F = (I + G_F G_Fᵀ)^{1/2}` and `R_F` is a rotation. Write `x^F = φ_F(P_x)`
for the copy of vertex `x` in face `F`.

Two elementary facts about `M_F` (eigenvalues `1` and `√(1+σ_F²)`):

- (M1) `|u| ≤ |M_F u| ≤ √(1+σ_F²)·|u|`.
- (M2) The angle between `M_F u` and `M_F u'` differs from the angle between `u` and `u'` by at most
  `√(1+σ_F²) − 1 ≤ σ_F²/2`.

Angle deficit. `ω_z = 2π − (sum of the face angles at z)`. The outward normals of the faces at `z` are
`(−G_F, 1)` up to scale; their gnomonic image is a translate of `ε·(gradient polygon)`, of area `ε²κ_z`,
and the spherical area element is the planar one divided by `(1+r²)^{3/2}` with `r ≤ σ`. Hence

- (M3) `ε²κ_z·(1+σ²)^{-3/2} ≤ ω_z ≤ ε²κ_z`.

For a rim forest `par` and an interior vertex `x` with parent `p`: `S_x` is the subtree of `x`,
`Ω_x = Σ_{u∈S_x} ω_u`, `d = P_p − P_x`, `len(x,u)` is the Euclidean length of the tree path from `x`
to `u`, `Λ_x = Σ_{u∈S_x, u≠x} κ_u·len(x,u)`, and `E(x) = Σ_{u∈S_x} κ_u·d·(P_x − P_u)` is the upstream
edge score. `f_L` is the face to the left of `x → p`, `f_R` the face to its right. Constants (C1):
`K_tot = Σκ ≤ 15.4`, every tree path inside a subtree has `ℓ¹` length at most `L* ≤ 0.91`.

## 2. Lemma 0 (orientation)

If two faces hinged along a common edge are placed with opposite orientations, they lie on the same
side of that edge and their interiors meet. So in a development without overlap that is connected
through hinges all faces have the same orientation. (This is upstream `Layout.orient_cases`.)

## 3. Lemma 1 (exact displacement of a cut vertex)

Let the development be hinged along every interior edge that is not a parent edge. For interior `x`
with parent `p` let `H_x` be the orientation-preserving isometry of the plane that carries the copy of
the edge `x p` in `f_L` to its copy in `f_R`.

**(a)** `H_x` is the rotation by `−Ω_x`.

**(b)** `δ_x := x^{f_R} − x^{f_L} = Σ_{w ∈ S_x, w ≠ x} (I − ρ(−Ω_w))·v_w`, where `ρ(θ)` is the rotation by
`θ` and `v_w = w^{f_L(w)} − par(w)^{f_L(w)}` is the developed edge vector from the parent of `w` to `w`
in the face left of `w → par(w)`.

*Proof.* Induction on the height of `x`. List the spokes at `x` counter-clockwise starting at `p`:
`p = s_0, s_1, …, s_{m−1}`, and let `F_i` be the face between `s_i` and `s_{i+1}`; then `f_L = F_0` and
`f_R = F_{m−1}`. Each `s_i` with `1 ≤ i ≤ m−1` is either a hinge or the cut edge to a child `c` of `x`;
in the second case `F_{i−1} = f_L(c)` and `F_i = f_R(c)`.
Inside `F_i` the developed direction turns by the true face angle `α_i` from `s_i` to `s_{i+1}`. Across
a hinge the two faces share the developed edge. Across the cut edge to a child `c`, by induction the
copy in `F_i` is the copy in `F_{i−1}` moved by `H_c`, a rotation by `−Ω_c`. Going once around `x`, the
direction of the spoke `p` turns by `Σα_i − Σ_c Ω_c = 2π − ω_x − Σ_c Ω_c`, which is (a).
For (b): the copy of `x` does not move across a hinge. Across the cut edge to `c`,
`x^{F_i} = H_c(x^{F_{i−1}}) = c^{f_R(c)} + ρ(−Ω_c)(x^{f_L(c)} − c^{f_L(c)})`, so
`x^{F_i} − x^{F_{i−1}} = δ_c + (I − ρ(−Ω_c))·v_c`. Sum over the children and unroll. ∎

## 4. Lemma 2 (first-order value with an explicit error)

Let `n` be the unit left normal of the developed edge `x → p` in `f_L` and `a = n·δ_x`. Then

    | a·|d| + ε²·E(x) |  ≤  ε²·|d|·Λ_x·B,        B = Ψ·(1 + σ²/2) + 2σ² + 0.51·Ω_x,

where `Ψ` bounds the direction offsets defined in the proof:
`Ψ ≤ ε²·A* + Ω_x` on the flat cell (`A* ≤ 1605`, C1) and `Ψ ≤ 411·σ²/2 + Ω_x` on a tilted cell.
Also `|δ_x| ≤ √(1+σ²)·ε²·Λ_x`.

*Proof.* For a face `F` and a spoke direction `e` at one of its vertices let the *offset* `η(F, e)` be
the angle of the developed direction `R_F M_F e` minus the angle of `e`. Let `η_0 = η(f_L, d)`.
Offsets change (i) inside a face from one spoke to the next by the corner defect, at most `σ_F²/2` in
absolute value by (M2); (ii) not at all across a hinge; (iii) by `−Ω_c` across the cut edge to a child
`c` (Lemma 1a); (iv) not at all when the same edge of the same face is read from its other end.
The edge vector `v_w` is reached from `(f_L, d)` by walking counter-clockwise around each vertex of
the tree path from `x` to `par(w)`, from its parent spoke to the spoke of the next path vertex. The
corner defects met at a vertex `z` total at most `Σ_{F∋z} σ_F²/2`; the path vertices are distinct, so
all corner defects total at most `ε²A*` (flat cell; `A* = Σ_z ½Σ_{F∋z}|g_F|²`) or `411·σ²/2` (tilted
cell; 411 corners at interior vertices). The children crossed belong to disjoint subtrees inside
`S_x`, so their `Ω` total at most `Ω_x`. Hence `|η_w − η_0| ≤ Ψ`.
Write `u_w = P_w − P_{par(w)}`. By (M1), `v_w = ρ(η_w)(1+λ_w)u_w` with `0 ≤ λ_w ≤ σ²/2`, so
`v_w = ρ(η_0)(u_w + q_w)` with `|q_w| ≤ |u_w|·(Ψ(1+σ²/2) + σ²/2)`.
Since `n = ρ(η_0)·J·d/|d|` (`J` the quarter turn) and `I − ρ(−Ω) = (1−cos Ω)I + sin Ω·J`,

    a = Σ_w [ sin Ω_w · (d/|d|)·(u_w + q_w) + (1 − cos Ω_w)·n·v_w ].

The main part is `Σ_w Ω_w (d/|d|)·u_w = Σ_{u∈S_x} ω_u (d/|d|)·(P_u − P_x)` (telescoping along tree
paths). The rest is at most `Σ_w Ω_w|u_w|·(Ψ(1+σ²/2) + σ²/2 + 0.51Ω_x)`, and
`Σ_w Ω_w|u_w| = Σ_u ω_u·len(x,u) ≤ ε²Λ_x` by (M3). Replacing `ω_u` by `ε²κ_u` in the main part costs at
most `(1 − (1+σ²)^{-3/2})·ε²Σκ_u|P_u − P_x| ≤ 1.5σ²·ε²Λ_x`. The bound on `|δ_x|` follows from
`|(I − ρ(−Ω))v| ≤ Ω|v|` and (M1). ∎

Numbers (C1): flat cell `B ≤ 1671·ε²`; tilted cell `B ≤ 416·s²`.

## 5. Lemma 3 (from the sign to an overlap)

Let `T` be a triangle with an edge `e` from `X` to `Y`, `T` on the left of `e`, and let `T'` be a
triangle with the edge `e' = H(e)`, `T'` on the right of `e'`, where `H` is a rotation by `−Ω`,
`0 < Ω < 1/100`. Put `δ = H(X) − X`, `a` = the component of `δ` along the left normal of `e`,
`D = |δ|`, `ℓ = |e|`. Let `μ` be the larger, over the two triangles, of the smaller sine of the two
angles adjacent to `e` (resp. `e'`). Suppose

    (h1) a ≥ 2·D·Ω,     (h2) D < ℓ/8,     (h3) D < ℓ·μ/8.

Then the interiors of `T` and `T'` meet.

*Proof.* Coordinates: `X = 0`, `Y = (ℓ, 0)`, `T` above. `e'` runs from `(b, a)` in direction
`(cos Ω, −sin Ω)`; it meets the horizontal axis at arclength `u* = a / sin Ω ≥ 2D` by (h1).
*Case 1, `u* ≤ ℓ − 2D`.* The meeting point has abscissa `b + u* cos Ω`, which lies in `(0, ℓ)` because
`|b| ≤ D`. So `e` and `e'` cross at a point interior to both, at a non-zero angle. Near such a point
each triangle fills a half-disc, and two half-discs with different boundary lines share an open wedge.
*Case 2, `u* > ℓ − 2D`.* The midpoint `m` of `e'` has abscissa in `(ℓ/4, 3ℓ/4)` by (h2) and height in
`(0, a] ⊂ (0, D]`. A triangle over the base `[0, ℓ]` whose base angles have sines at least `μ₁`
contains every point with abscissa in `(ℓ/4, 3ℓ/4)` and height in `(0, ℓμ₁/8)`. If `T` attains `μ`, `m` is
interior to `T` by (h3), and every neighbourhood of `m` meets the interior of `T'`. If `T'` attains
`μ`, apply the same argument to the midpoint of `e`, which lies at depth in `(0, D]` below `e'`. ∎

**Use.** Take `T = f_L`, `T' = f_R` developed, `H = H_x`, `Ω = Ω_x ≤ ε²K_tot`. Suppose the edge
condition of the certificate holds with allowance `β ≥ B + 2.01·ε²K_tot`:

    Σ_{u∈S_x, u≠x} κ_u·[ d·(P_x − P_u) + β·|d|₁·len¹(x,u) ] < 0 .

Since `|d|₁ ≥ |d|` and `len¹ ≥ len`, this gives `E(x) + β|d|Λ_x < 0`, and Lemma 2 gives
`a·|d| > ε²|d|Λ_x(β − B) ≥ 2.01·ε⁴K_tot|d|Λ_x`, hence `a ≥ 2DΩ_x`, which is (h1).
(h2) and (h3): `D ≤ 1.001·ε²·K_tot·L* ≤ 14.03·ε²`, the true edge is at least as long as `|d|`, and the
true base angles are at least half the plane ones because those exceed `σ²` (C2); with (C2) and (C4b),
`14.03·ε² < 2^-139 ≤ |d|·min(1/8, sin/8)` for every interior edge at `s ≤ 2^-64`.
So `f_L` and `f_R` overlap.

## 6. Lemma 4 (hub)

Let `r` be the hub (row 3), `f = (0, 4, 3)`, `f' = (3, 14, 15)`, `E₁ = P_r − P_14`, `E₂ = P_4 − P_r`, and
`hubD` the upstream vector. Walk around `r` from `f` to `f'` on the side that does not contain the
parent spoke of `r`; as in Lemma 1, `Δ := r^{f'} − r^{f} = ± Σ_{w∈A}(I − ρ(−Ω_w))v_w`, where `A` is the
union of the subtrees of the children of `r` on that side and the sign is `+` for the counter-clockwise
side. As in Lemma 2, in the frame where the edge `r → 4` of `f` points along `E₂`,

    | Δ − ε²·hubD | ≤ ε²·Λ_A·B,      Λ_A = Σ_{u∈A} κ_u·len(r,u),

and the edge `r → 14` of `f'` points along `−ρ(ζ)E₁` with `|ζ| ≤ Ψ`. The two edges cross at
`α'E₂ = Δ + γ'ρ(ζ)(P_14 − P_r)` with

    α' = det(ρ(ζ)E₁, Δ) / det(ρ(ζ)E₁, E₂),      γ' = det(Δ, E₂) / det(ρ(ζ)E₁, E₂).

If both hub conditions of the certificate hold with allowance `β ≥ B + 1.01Ψ`, that is
`Φ₀ = det(E₁, hubD) > β·L*·Σ_{u∈A}κ_u·|E₁|₁` and `Φ₁ = det(hubD, E₂) > β·L*·Σ_{u∈A}κ_u·|E₂|₁`, then both
numerators are positive, the denominator is at least `det(E₁,E₂) − Ψ|E₁||E₂| > 0` (C3), and
`α', γ' < 1` by (C3), (C4c). So the two edges cross at interior points at a non-zero angle, and `f`,
`f'` overlap as in Case 1 of Lemma 3.

Numbers: `B + 1.01Ψ ≤ 3308·ε²` (flat), `≤ 832·s²` (tilted).

## 7. Putting it together

At `s = 2^-64`: `ε² = 2^-160`; the allowance needed is at most `3308·ε² = 2^-148.3` on the flat cell and
`832·s² = 2^-118.3` on a tilted cell (C4a), both below `β = 2^-100`, and all bounds are monotone in `s`.
Given a connected development of the solid without overlap, (1) of §0 gives a cell and a rim forest
`par` with every non-parent interior edge hinged. The certificate gives an edge witness or the hub
witness for `par` at allowance `2^-100`. Lemma 3 or Lemma 4 gives two overlapping faces. Contradiction.

## 8. Numerical tests of the lemmas (evidence, not proof)

| Test | Result |
|---|---|
| Lemma 2, flat cell, `s = 2^-32` and `2^-64`, 870 cut edges (`remainder_test.py`) | error at most `1.08·σ₀²·ε²|d|Λ` with `σ₀² = 25ε²`, i.e. at most `27·ε²` against the proved `1671·ε²`; sign of `a` as predicted in 870 of 870 |
| Lemma 2, tilted cell (`l = (1,1)`), `s = 2^-32, 2^-64, 2^-96`, 283 cut edges each (`lemma_tests.py`) | error at most `2.98·s²·ε²|d|Λ` against the proved `416·s²`; same value at all three squeezes |
| Lemma 3, flat cell, `s = 2^-64`, 25 forests | 495 of 495 edge witnesses at allowance `2^-100` have `f_L`, `f_R` overlapping in the layout |
| Lemma 4, same forests | 9 of 9 hub witnesses have `f`, `f'` overlapping |

Direct search (the note in `paper/`) finds nets at `s ≥ 2^-20` and none from `2^-24`; the
certificate still exists at `β = 2^-80` and fails at `2^-70`.

## 9. Where an error is most likely

1. Lemma 1(a), the claim that the walk around `x` meets only hinges and child edges, and the
   direction bookkeeping across a child edge. It was tested only through Lemma 2's numerics.
2. The offset bound `Ψ` in Lemma 2: that corner defects are met at distinct vertices at most once
   each. A double count would at worst double `A*`, which the margin (a factor above `2^18` on the
   tilted cells and `2^48` on the flat cell) absorbs.
3. Lemma 3, Case 2, when the better face is `T'`: written by symmetry, not spelled out.
4. Lemma 4: the frame for `Δ` and the sign for the clockwise side were taken over from the upstream
   definition of `hubD`; only 9 numerical instances.
5. The identification of the four cells with graphs `s(l₀ + l·P) ± ε·t` is read from the upstream Lean
   definitions (`cellHP`, `HParams`), not re-derived from the coordinate table.
6. (M3) uses that the Gauss image at a vertex is the convex polygon of the face normals.

## 10. How to rerun

Run from this folder (`draft_squeeze_64/`).

```
python3 check_constants.py          # ALL CONSTANT CHECKS PASSED
python3 cegar_pen2.py 100           # UNSAT …, writes cert_beta_100.json   (needs python-sat, about 3 min)
python3 verify_pen2.py 100          # clauses valid; UNSAT under Glucose4 and Minisat22
python3 remainder_test.py 64 12     # Lemma 2, flat cell
python3 lemma_tests.py 64 25        # Lemma 2 on a tilted cell; Lemmas 3 and 4
```
