# Two-chain verifier for `(k, 2k)_2` RMFE non-existence

Second, clean-room verifier for the `(7,14)_2` impossibility (Method B of the paper).
It shares no code with the GPU program `rmfe_exact_gpu.cu` (Method A) and does not replay its triple
enumeration: it uses a different decomposition of the search space, a different
field polynomial (`0x4053` instead of `0x402b`), and runs on CPU.

## Setting

`F = F_{2^m}`, `m = 2k`. A `(k,m)_2`-RMFE is a pair of `F_2`-linear maps
`phi: F_2^k -> F`, `psi: F -> F_2^k` with `psi(phi(x) phi(y)) = x * y`.
Write `u_i = phi(e_i)` and `W = span{u_i u_j : i < j}`.

**Fact 0 (definition, restated).** `psi` exists iff the squares `u_1^2..u_k^2`
are linearly independent modulo `W`.
*Proof.* By bilinearity the condition is `psi(u_i u_j) = delta_ij e_i`. A linear
map with prescribed values on a spanning set exists iff every linear relation
among the `u_i u_j` maps to a relation among the values, i.e. iff every relation
has zero coefficient on every square. ∎

Consequences: the `u_i` are independent, `dim W <= m - k = k`, and
`span(u_1^2, .., u_k^2)` meets `W` trivially.

## Normalisation

Scaling all `u_i` by `c != 0` and applying Frobenius preserve Fact 0, as does
permuting the `u_i`. Let `D = k - 2`.

**Lemma 1.** In any solution there are `i != j` with `deg_{F_2}(u_j/u_i) > D`.
*Proof for `m = 14, k = 7`.* Degrees divide 14, so a degree `<= 5` means the ratio
lies in `F_4`. If all ratios `u_j/u_1` were in `F_4` the `u_j` would span at most
2 dimensions. ∎ (For the controls: `m = 10` is identical; for `m = 12` a ratio of
degree `<= 4` lies in `F_8` or `F_16`, two such ratios from different subfields
have a quotient in neither, so all `u_j/u_1` would lie in one subfield of
dimension `<= 4 < 6`.)

So we may assume `u_1 = 1`, `u_2 = a` with `deg a > D`, and `a` the minimal
element of its Frobenius orbit. Put `X = span(u_3..u_k)`, `dim X = D`.

## Necessary conditions on `(a, X)`

- **(N1)** `1, a, X` independent: `dim(<1,a> + X) = k`.
- **(N2)** `W' := <a> + X + aX` is inside `W` (products `1·a`, `1·u_i`, `a·u_i`), so `dim W' <= k`.
- **(N3)** `1` and `a^2` are independent modulo `W'`.
- **(N4)** `X` has a basis `x_1..x_D` such that `(1, a, x_1, .., x_D)` satisfies Fact 0.

## Lemma 2 (two chains)

Write `C_r = <1, a, .., a^r>`. If `deg a > D`, `dim X = D` and
`dim(X + aX) <= D + 2`, then `X = z C_s + y C_t` for some `z, y` and `s + t = D - 2`,
`s >= t >= 0`.

*Proof for `D = 5`.* `X` has no nonzero subspace `Y` with `aY = Y` (it would be an
`F_2(a)`-space, of dimension a multiple of `deg a > 5`), and `z C_r` has dimension
`r + 1` for `r < deg a`. Let `Y_1 = {y in X : ay in X}`; `dim Y_1 = dim(X ∩ aX) >= 3`
and `dim Y_1 != 5`. Let `Y_2 = {y in Y_1 : ay in Y_1}`; since `Y_1, aY_1` lie in `X`,
`dim Y_2 >= 2 dim Y_1 - 5`.
- `dim Y_1 = 4`: `dim Y_2 = 3` (4 would make `Y_1` invariant). `Y_2, aY_2` lie in
  `Y_1`, so `Y_3 = {y in Y_2 : ay in Y_2}` has `dim >= 2`, and `Y_3, aY_3` lie in `Y_2`,
  so some `z != 0` has `z, az in Y_3`, i.e. `z C_4` inside `X`: `X = z C_4 = z C_3 + <a^4 z>`.
- `dim Y_1 = 3`, `dim Y_2 = 2`: `Y_2, aY_2` lie in `Y_1`, so some `z` has `z, az in Y_2`,
  giving `z C_3` inside `X` and `X = z C_3 + <y>`.
- `dim Y_1 = 3`, `dim Y_2 = 1`: `Y_2 = <z>`, `z C_2` inside `X`, `az in Y_1`, so
  `Y_1 = <z, az, y>`. `Y_1 ∩ aY_1 = aY_2` has dimension 1, so
  `dim(Y_1 + aY_1) = 5` and `X = Y_1 + aY_1 = z C_2 + y C_1`. ∎

The cases `D = 3, 4` (controls) are the same argument, shorter. Self-test T2 also
checks the lemma exhaustively in `F_2^7` for `D = 3, 4, 5` (all subspaces, all `a`).

By (N2), `dim(X + aX) <= k = D + 2`, so Lemma 2 applies to every solution.

## Lemma 3 (finitely many second chains)

Fix `a, z, (s,t)` and `W_0 = <a> + z C_{s+1}` (inside `W'`). If
`k - dim W_0 < t + 2`, then some nonzero polynomial `f` of degree `<= t + 1` has
`f(a) y in W_0`.
*Proof.* `y, ay, .., a^{t+1} y` lie in `W'`, and `dim W'/W_0 <= k - dim W_0 < t + 2`,
so these `t + 2` vectors are dependent modulo `W_0`. ∎

`f(a) != 0` because `deg a > t + 1`. So `y` ranges over
`f(a)^{-1} W_0`, at most `(2^{t+2} - 1)(2^{dim W_0} - 1)` values. When
`k - dim W_0 >= t + 2` (only when `a in z C_{s+1}`), the program enumerates every `y`.

## Filter F1 (necessary, used only to skip the exact stage)

If `x` is a basis element in (N4), the other `k - 1` elements span a hyperplane
`V` of `U = <1,a> + X` with `xV` inside `W`, so `rank(xU mod W') <= k - dim W' + 1`.
As `x·1, x·a` are in `W'`, this is `rank(x·X mod W') <= k + 1 - dim W'`.
The elements of `X` passing this must span `X`.

## Algorithm

For every Frobenius representative `a` with `deg a > D`, every `(s,t)`, every
`z != 0` with `1, a, z C_s` independent, every `y` allowed by Lemma 3:
test (N1), (N2), (N3), F1, then enumerate every basis of `X` drawn from the
F1-good elements and apply Fact 0 exactly. Zero solutions over the whole
enumeration proves no `(k,2k)_2`-RMFE exists.

All arithmetic is exact (`F_2` linear algebra on bit vectors, log/antilog field
tables built from an irreducibility-checked polynomial).

## Self-tests (`chain_verify selftest`)

| Test | What it checks |
|---|---|
| T1 | Fact 0 test vs a from-the-definition `4^k`-pair check, on every tuple, for `(2,2) (2,3) (3,4) (3,5) (4,7) (4,8)`; existence matches the known table |
| T2 | Lemma 2 exhaustively in `F_2^7` |
| T3 | Lemma 3 candidate list equals brute force over all `y` (random and degenerate `(a,z)`, at `(7,14)`, `(6,12)`, `(5,10)`) |
| T4 | Whole pipeline equals plain brute force over all `(1,a,b,c)` at `(4,8)` (same set of solution subspaces) and `(4,7)` (none) |
| T5 | Positive control `(5,10)_2` finds witnesses that pass the definitional check; F1 on/off gives the same solution set; the solution set is closed under rescaling/relabelling/Frobenius; negative control `(6,12)_2` finds none |

| T6 | F1 applied to the known `(7,16)_2` witness in all 42 normalisations (bound adjusted to `dim W <= 9`) accepts every basis element |

T4/T5 caught one real bug during development (a non-linear reduction inside F1
that silently dropped solutions); it is fixed and the tests now pass.
