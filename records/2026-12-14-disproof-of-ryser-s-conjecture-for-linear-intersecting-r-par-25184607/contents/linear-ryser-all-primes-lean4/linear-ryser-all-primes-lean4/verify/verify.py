#!/usr/bin/env python3
"""Exact stdlib-only verifier for the generalized power-map / Frobenius
linear intersecting Ryser hypergraph construction and its dual P3-free
cluster-colored complete-graph equivalence.

Scope:
- Independently implements finite-field arithmetic GF(p^d) = F_p[x]/(f(x))
  in exact integer arithmetic (zero floats).
- Verifies exact curve-line intersection bounds |powerShape(e,d,z) ∩ l| <= e
  and non-linearity (powerShape != line) across characteristics p = 2, 3, 5, 7
  (including Frobenius e = p and quintic e = 5 on p = 7 ≡ 1 mod 3).
- Constructs exact placedPowerConfiguration hypergraphs across p = 5 (e = 3),
  p = 2 (e = 2 Frobenius and e = 3 cubic), p = 3 (e = 3 Frobenius), and
  p = 7 ≡ 1 (mod 3) (e = 5 quintic and e = 7 Frobenius), and exhaustively
  verifies r-partiteness, r-uniformity, and strict linearity |e ∩ f| = 1 on
  every distinct pair of edges.
- Builds the canonical dual edge-coloring on K_{|E|}, verifies P3-freeness
  across ALL three orientations (both by connected-component clique checks
  and by exhaustive triple checks), and verifies the exact two-way duality
  round-trip H -> c_H -> H'.
- Verifies exact equality tau(H) = cc(K_H, c_H) via independent brute-force
  solvers on concrete small linear intersecting r-partite hypergraphs.
- Does NOT prove the asymptotic probabilistic existence of good gadgets or
  ambient pools for large fields; those theorems are formally proved in the
  Lean 4 kernel under `lean/LinearRyser/`.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import random
import time
from collections import Counter
from itertools import combinations


# ---------------------------------------------------------------------------
# Exact Finite Field GF(p^d) arithmetic via irreducible polynomials over F_p
# ---------------------------------------------------------------------------

class GF:
    """Finite field F_p[x]/(mod_poly) represented as d-tuples of ints in [0, p)."""

    def __init__(self, p: int, mod_poly: list[int]):
        assert p >= 2
        self.p = p
        self.d = len(mod_poly) - 1
        assert self.d >= 1
        assert mod_poly[-1] % p == 1
        self.mod = [c % p for c in mod_poly]
        self.q = p ** self.d
        self.zero = (0,) * self.d
        self.one = (1,) + (0,) * (self.d - 1)
        self.elems: list[tuple[int, ...]] = []
        for idx in range(self.q):
            t = []
            v = idx
            for _ in range(self.d):
                t.append(v % p)
                v //= p
            self.elems.append(tuple(t))
        self.elem_to_idx = {e: i for i, e in enumerate(self.elems)}
        self._inv_cache: dict[tuple[int, ...], tuple[int, ...]] = {}

    def add(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((x + y) % p for x, y in zip(a, b))

    def sub(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((x - y) % p for x, y in zip(a, b))

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p, d, mod = self.p, self.d, self.mod
        res = [0] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        res[i + j] = (res[i + j] + ai * bj) % p
        for k in range(2 * d - 2, d - 1, -1):
            c = res[k]
            if c:
                for j in range(d):
                    res[k - d + j] = (res[k - d + j] - c * mod[j]) % p
        return tuple(res[:d])

    def pow(self, a: tuple[int, ...], e: int) -> tuple[int, ...]:
        res = self.one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a: tuple[int, ...]) -> tuple[int, ...]:
        assert a != self.zero, "Division by zero"
        if a not in self._inv_cache:
            val = self.pow(a, self.q - 2)
            assert self.mul(a, val) == self.one, f"Not a field: {a} has no inverse"
            self._inv_cache[a] = val
        return self._inv_cache[a]

    def div(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return self.mul(a, self.inv(b))

    def check_field(self) -> None:
        """Exhaustively verify every nonzero element has a multiplicative inverse."""
        for x in self.elems:
            if x != self.zero:
                assert self.mul(x, self.inv(x)) == self.one


def find_subfield_embedding(k: GF, F: GF) -> dict[tuple[int, ...], tuple[int, ...]]:
    """Find an explicit injective ring homomorphism sigma: k -> F."""
    assert k.p == F.p
    assert F.d % k.d == 0
    root = None
    for cand in F.elems:
        acc = F.zero
        pw = F.one
        for c in k.mod:
            if c:
                cF = (c % F.p,) + (0,) * (F.d - 1)
                acc = F.add(acc, F.mul(cF, pw))
            pw = F.mul(pw, cand)
        if acc == F.zero:
            root = cand
            break
    assert root is not None, f"No root of {k.mod} in GF({F.p}^{F.d})"
    powers = [F.one]
    for _ in range(k.d - 1):
        powers.append(F.mul(powers[-1], root))
    sigma: dict[tuple[int, ...], tuple[int, ...]] = {}
    for x in k.elems:
        acc = F.zero
        for c, pw in zip(x, powers):
            if c:
                cF = (c % F.p,) + (0,) * (F.d - 1)
                acc = F.add(acc, F.mul(cF, pw))
        sigma[x] = acc
    assert len(set(sigma.values())) == k.q
    assert sigma[k.zero] == F.zero and sigma[k.one] == F.one
    for a in k.elems:
        for b in k.elems:
            assert sigma[k.add(a, b)] == F.add(sigma[a], sigma[b])
            assert sigma[k.mul(a, b)] == F.mul(sigma[a], sigma[b])
    return sigma


# ---------------------------------------------------------------------------
# Exact mirror of LinearRyser.PowerConfiguration definitions
# ---------------------------------------------------------------------------

def projection(F: GF, d, pt):
    if d is None:
        return pt[0]
    return F.sub(pt[1], F.mul(d, pt[0]))


def line_through(F: GF, d, pt):
    return (d, projection(F, d, pt))


def power_map(k: GF, exp: int, pt):
    return (k.pow(pt[0], exp), pt[1])


class PlaneLinearMap:
    def __init__(self, F: GF, xx, xy, yx, yy):
        self.F = F
        self.xx, self.xy, self.yx, self.yy = xx, xy, yx, yy
        det = F.sub(F.mul(xx, yy), F.mul(xy, yx))
        assert det != F.zero, "Singular linear map"

    def apply(self, pt):
        F = self.F
        return (
            F.add(F.mul(self.xx, pt[0]), F.mul(self.xy, pt[1])),
            F.add(F.mul(self.yx, pt[0]), F.mul(self.yy, pt[1])),
        )

    def direction_map(self, d):
        F = self.F
        if d is None:
            if self.xy == F.zero:
                return None
            return F.div(self.yy, self.xy)
        denom = F.add(self.xx, F.mul(self.xy, d))
        if denom == F.zero:
            return None
        num = F.add(self.yx, F.mul(self.yy, d))
        return F.div(num, denom)


def vertex_part(v):
    """Return the part index d in P^1(F) of a vertex v."""
    tag, payload = v
    if tag == "inl":
        return payload[0]
    if tag == "inr":
        return payload[1]
    raise ValueError(f"Unknown vertex tag: {tag}")


def build_placed_power_hypergraph(
    k: GF,
    F: GF,
    sigma: dict,
    exp: int,
    groups: list,
    M_map: dict,
    b_map: dict,
    Y: list,
    X: list,
    drop_group_tag: bool = False,
):
    """Build exact `hypergraph (placedPowerConfiguration exp sigma M b Y X)`."""
    directions_F = [None] + list(F.elems)
    nonzero_k = [t for t in k.elems if t != k.zero]

    altered = {}
    inv_slope = {}
    base = {}

    for i in groups:
        M = M_map[i]
        b = b_map[i]
        alt_i = set()
        inv_i = {}
        for t in nonzero_k:
            dF = M.direction_map(sigma[t])
            alt_i.add(dF)
            inv_i[dF] = t
        assert len(alt_i) == k.q - 1
        altered[i] = alt_i
        inv_slope[i] = inv_i
        base[i] = {
            w: (
                F.add(b[0], M.apply((sigma[w[0]], sigma[w[1]]))[0]),
                F.add(b[1], M.apply((sigma[w[0]], sigma[w[1]]))[1]),
            )
            for w in Y
        }

    edges: list[frozenset] = []
    edge_labels = []

    for x in X:
        e = frozenset(("inl", line_through(F, d, x)) for d in directions_F)
        assert len(e) == F.q + 1
        edges.append(e)
        edge_labels.append(("ord", x))

    for i in groups:
        alt_i = altered[i]
        inv_i = inv_slope[i]
        for w in Y:
            pw = power_map(k, exp, w)
            bw = base[i][w]
            verts = []
            for d in directions_F:
                if d in alt_i:
                    c = projection(k, inv_i[d], pw)
                    if drop_group_tag:
                        verts.append(("inr", ("dropped", d, c)))
                    else:
                        verts.append(("inr", (i, d, c)))
                else:
                    verts.append(("inl", line_through(F, d, bw)))
            e = frozenset(verts)
            assert len(e) == F.q + 1
            edges.append(e)
            edge_labels.append(("exc", i, w))

    return edges, edge_labels, altered, base


# ---------------------------------------------------------------------------
# Strict assertions: r-partite linear intersecting & complete 3-orient P3-free
# ---------------------------------------------------------------------------

def assert_r_partite_linear_intersecting(edges: list[frozenset], parts: set, part_fn=vertex_part):
    """Assert r-uniformity, r-partiteness, distinct edges, and |e ∩ f| = 1 for all e != f.
    Returns the canonical dual edge-coloring matrix color_mat[(a, b)] = part."""
    r = len(parts)
    assert r >= 1
    assert len(edges) >= 1
    assert len(set(edges)) == len(edges), "Duplicate edge detected"
    for e in edges:
        assert len(e) == r, f"Edge size {len(e)} != r={r}"
        seen_parts = [part_fn(v) for v in e]
        assert len(set(seen_parts)) == r and set(seen_parts) == parts, "Not r-partite uniform"
    nE = len(edges)
    color_mat: dict[tuple[int, int], object] = {}
    for a in range(nE):
        ea = edges[a]
        for b in range(a + 1, nE):
            inter = ea & edges[b]
            assert len(inter) == 1, f"Linearity failed on pair ({a}, {b}): |e ∩ f| = {len(inter)}"
            (v_shared,) = inter
            p = part_fn(v_shared)
            color_mat[(a, b)] = p
            color_mat[(b, a)] = p
    return color_mat


def assert_cluster_coloring(n: int, color_mat: dict[tuple[int, int], object], check_all_triples: bool = True):
    """Assert symmetry and COMPLETE P3-freeness across ALL 3 orientations.
    1. Verifies symmetry c(a, b) = c(b, a) on every unordered pair.
    2. Verifies every connected component of every color class is a complete clique
       (O(n^2), exact and equivalent to P3-freeness in all 3 orientations).
    3. When check_all_triples is True, also exhaustively verifies on every triple
       a < b < c that len({c(a,b), c(b,c), c(a,c)}) != 2 (explicitly checking all
       3 orientations of induced P3).
    Returns (num_colors_used, total_nontrivial_clique_components, triples_checked).
    """
    adj_by_color: dict[object, dict[int, set[int]]] = {}
    for a in range(n):
        for b in range(a + 1, n):
            assert (a, b) in color_mat and (b, a) in color_mat, f"Missing edge ({a}, {b})"
            cab = color_mat[(a, b)]
            cba = color_mat[(b, a)]
            assert cab == cba, f"Asymmetric coloring on ({a}, {b}): {cab} != {cba}"
            adj_by_color.setdefault(cab, {}).setdefault(a, set()).add(b)
            adj_by_color[cab].setdefault(b, set()).add(a)

    total_comps = 0
    for col, adj in adj_by_color.items():
        visited: set[int] = set()
        for start in adj:
            if start in visited:
                continue
            comp = []
            stack = [start]
            visited.add(start)
            while stack:
                u = stack.pop()
                comp.append(u)
                for nxt in adj[u]:
                    if nxt not in visited:
                        visited.add(nxt)
                        stack.append(nxt)
            total_comps += 1
            for u in comp:
                assert len(adj[u]) == len(comp) - 1, (
                    f"Non-clique monochromatic component in color {col}: "
                    f"deg({u})={len(adj[u])} != |comp|-1={len(comp)-1}"
                )

    triples_checked = 0
    if check_all_triples:
        for a in range(n):
            for b in range(a + 1, n):
                cab = color_mat[(a, b)]
                for c in range(b + 1, n):
                    cbc = color_mat[(b, c)]
                    cac = color_mat[(a, c)]
                    # All 3 orientations: (a-b-c), (b-a-c), (a-c-b)
                    assert len({cab, cbc, cac}) != 2, (
                        f"Induced P3 on triple ({a}, {b}, {c}): "
                        f"c(a,b)={cab}, c(b,c)={cbc}, c(a,c)={cac}"
                    )
                    triples_checked += 1

    return len(adj_by_color), total_comps, triples_checked


def dual_cluster_to_hypergraph(n: int, colors: list, color_mat: dict[tuple[int, int], object]):
    """Exact reverse duality map: from a P3-free cluster coloring on K_n with palette `colors`,
    build the canonical linear intersecting r-partite hypergraph whose vertices in part i are
    the maximal color-i cliques."""
    edges = []
    for w in range(n):
        e = []
        for col in colors:
            comp = frozenset(u for u in range(n) if u == w or color_mat[(w, u)] == col)
            e.append((col, comp))
        edges.append(frozenset(e))
    return edges


# ---------------------------------------------------------------------------
# Verification routines
# ---------------------------------------------------------------------------

def verify_power_shapes_exhaustive(name: str, k: GF, exp: int) -> None:
    """Exhaustively verify bijectivity of x -> x^exp and |powerShape(exp, d, z) ∩ l| <= exp
    for EVERY nonzero slope d, EVERY intercept z, and EVERY affine line l in k^2."""
    assert exp >= 2
    assert k.q > exp
    images = {k.pow(x, exp) for x in k.elems}
    assert len(images) == k.q, f"x -> x^{exp} is not bijective over GF({k.q})"
    dirs = [None] + list(k.elems)
    nonzero = [d for d in k.elems if d != k.zero]
    max_inter = 0
    for d in nonzero:
        for z in k.elems:
            shape = {(k.pow(x, exp), k.add(k.mul(d, x), z)) for x in k.elems}
            assert len(shape) == k.q
            for m in dirs:
                counts = Counter(projection(k, m, pt) for pt in shape)
                mx = max(counts.values())
                if mx > max_inter:
                    max_inter = mx
                assert mx <= exp, f"powerShape met line in {mx} > {exp} points!"
                assert mx < k.q, "powerShape coincided with an affine line!"
    print(
        f"[VERIFIED] Shape check {name} (GF({k.q}), e={exp}): "
        f"bijective, {(k.q - 1) * k.q} shapes x {(k.q + 1) * k.q} lines, "
        f"max |shape ∩ line| = {max_inter} <= {exp}"
    )


def build_separated_instance(
    k: GF, F: GF, sigma: dict, exp: int, num_cosets: int, Y: list, n_X: int, seed: int
):
    """Construct a separated multi-group placement (always including overlapping
    `extra` and `coset 0`) and surviving ordinary points X."""
    rng = random.Random(seed)
    nonzero_k = [t for t in k.elems if t != k.zero]
    u, v = nonzero_k[0], nonzero_k[1]
    assert u != v
    k_star_img = {sigma[t] for t in nonzero_k}
    coset_reps = [F.one]
    used_cosets = set(k_star_img)
    for elem in F.elems:
        if elem == F.zero or elem in used_cosets:
            continue
        coset_reps.append(elem)
        for s in k_star_img:
            used_cosets.add(F.mul(elem, s))
        if len(coset_reps) >= num_cosets:
            break

    groups = [("extra",)] + [("coset", idx) for idx in range(len(coset_reps))]
    M_map = {("extra",): PlaneLinearMap(F, F.one, F.one, sigma[u], sigma[v])}
    for idx, rep in enumerate(coset_reps):
        M_map[("coset", idx)] = PlaneLinearMap(F, F.one, F.zero, F.zero, rep)

    alt_extra = {M_map[("extra",)].direction_map(sigma[t]) for t in nonzero_k}
    alt_c0 = {M_map[("coset", 0)].direction_map(sigma[t]) for t in nonzero_k}
    overlap = alt_extra & alt_c0
    assert len(overlap) > 0, "Expected nonempty overlap between extra and coset 0"

    b_map = {}
    deleted: dict[object, dict[object, set]] = {}
    for i in groups:
        M = M_map[i]
        alt_i = {M.direction_map(sigma[t]) for t in nonzero_k}
        found = False
        for _ in range(10000):
            cand_b = (rng.choice(F.elems), rng.choice(F.elems))
            pts_i = [
                (
                    F.add(cand_b[0], M.apply((sigma[w[0]], sigma[w[1]]))[0]),
                    F.add(cand_b[1], M.apply((sigma[w[0]], sigma[w[1]]))[1]),
                )
                for w in Y
            ]
            ok = True
            for j in b_map:
                del_j = deleted[j]
                if any(projection(F, dj, pt) in del_j[dj] for pt in pts_i for dj in del_j):
                    ok = False
                    break
                del_i_tmp = {d: {projection(F, d, pt) for pt in pts_i} for d in alt_i}
                pts_j = [
                    (
                        F.add(b_map[j][0], M_map[j].apply((sigma[w[0]], sigma[w[1]]))[0]),
                        F.add(b_map[j][1], M_map[j].apply((sigma[w[0]], sigma[w[1]]))[1]),
                    )
                    for w in Y
                ]
                if any(
                    projection(F, di, ptj) in offs
                    for ptj in pts_j
                    for di, offs in del_i_tmp.items()
                ):
                    ok = False
                    break
            if ok:
                b_map[i] = cand_b
                deleted[i] = {d: {projection(F, d, pt) for pt in pts_i} for d in alt_i}
                found = True
                break
        assert found, f"Could not find separated shift for group {i}"

    all_del: dict[object, set] = {}
    for ddict in deleted.values():
        for d, offs in ddict.items():
            all_del.setdefault(d, set()).update(offs)

    X_set = set()
    for _ in range(100000):
        if len(X_set) >= n_X:
            break
        x = (rng.choice(F.elems), rng.choice(F.elems))
        if all(projection(F, d, x) not in offs for d, offs in all_del.items()):
            X_set.add(x)
    X = list(X_set)
    assert len(X) == n_X, f"Only found {len(X)}/{n_X} survivors"
    return groups, M_map, b_map, X, len(overlap)


def verify_placed_instance(
    name: str,
    k: GF,
    F: GF,
    sigma: dict,
    exp: int,
    num_cosets: int,
    Y: list,
    n_X: int,
    seed: int,
    check_all_triples: bool = True,
):
    """Build a placedPowerConfiguration instance and assert:
    - exact r-partiteness, r-uniformity, strict linearity |e ∩ f| = 1 on all pairs;
    - exact P3-freeness (all 3 orientations) and clique-component property on dual K_{|E|};
    - exact two-way duality round-trip H -> c_H -> H'."""
    t0 = time.time()
    groups, M_map, b_map, X, overlap_sz = build_separated_instance(
        k, F, sigma, exp, num_cosets, Y, n_X, seed
    )
    edges, _, _, _ = build_placed_power_hypergraph(
        k, F, sigma, exp, groups, M_map, b_map, Y, X
    )
    dirs_F = [None] + list(F.elems)
    parts_F = set(dirs_F)
    color_mat = assert_r_partite_linear_intersecting(edges, parts_F)
    n_cols, n_comps, n_triples = assert_cluster_coloring(
        len(edges), color_mat, check_all_triples=check_all_triples
    )
    # Reverse duality round-trip: reconstruct hypergraph H' from cluster coloring c_H
    edges_rt = dual_cluster_to_hypergraph(len(edges), dirs_F, color_mat)
    color_mat_rt = assert_r_partite_linear_intersecting(
        edges_rt, parts_F, part_fn=lambda v: v[0]
    )
    assert color_mat_rt == color_mat, "Two-way duality round-trip changed canonical coloring!"
    assert len(color_mat) == len(edges) * (len(edges) - 1)
    n_pairs = len(color_mat) // 2
    dt = time.time() - t0
    print(
        f"[VERIFIED] {name}: |k|={k.q}, |F|={F.q}, r={F.q + 1}, e={exp}, "
        f"|groups|={len(groups)} (overlap={overlap_sz}), |Y|={len(Y)}, |X|={len(X)}, "
        f"|E|={len(edges)}, pairs={n_pairs}, "
        f"colors={n_cols}, clique_comps={n_comps}, triples={n_triples}, roundtrip=OK ({dt:.2f}s)"
    )
    return n_pairs, n_triples


def exact_tau_hypergraph(edges: list[frozenset]) -> int:
    """Exact minimum vertex cover size tau(H) by exhaustive subset search (small H)."""
    verts = list(set().union(*edges))
    for k in range(1, len(verts) + 1):
        for cand in combinations(verts, k):
            cset = set(cand)
            if all(e & cset for e in edges):
                return k
    raise AssertionError("No cover found")


def exact_clique_cover_number(n: int, colors: list, color_mat: dict[tuple[int, int], object]) -> int:
    """Exact minimum monochromatic clique-cover number of (K_n, color_mat) by exhaustive
    search over maximal monochromatic cliques."""
    max_cliques = set()
    for w in range(n):
        for col in colors:
            comp = frozenset(u for u in range(n) if u == w or color_mat[(w, u)] == col)
            max_cliques.add((col, comp))
    clq_list = list(max_cliques)
    all_v = frozenset(range(n))
    for k in range(1, len(clq_list) + 1):
        for subset in combinations(clq_list, k):
            cov = frozenset().union(*(c for _, c in subset))
            if cov == all_v:
                return k
    raise AssertionError("No clique cover found")


def verify_small_exact_duality_tau() -> None:
    """Independently verify tau(H) = cc(K_H, c_H) = q = r - 1 on truncated projective planes
    PG(2, q) minus a point for q = 2 (r = 3, 4 edges) and q = 3 (r = 4, 9 edges)."""
    for q in (2, 3):
        F = GF(q, [0, 1])
        dirs = [None] + list(F.elems)
        edges = [
            frozenset(("inl", line_through(F, d, (x, y))) for d in dirs)
            for x in F.elems
            for y in F.elems
        ]
        color_mat = assert_r_partite_linear_intersecting(edges, set(dirs))
        assert_cluster_coloring(len(edges), color_mat, check_all_triples=True)
        tau = exact_tau_hypergraph(edges)
        cc = exact_clique_cover_number(len(edges), dirs, color_mat)
        assert tau == q and cc == q, f"Expected tau=cc={q}, got tau={tau}, cc={cc}"
        print(
            f"[VERIFIED] Exact small duality PG(2,{q})\\{{pt}}: "
            f"r={q + 1}, |E|={len(edges)}, tau(H)={tau} == cc(K_H, c_H)={cc}"
        )


def make_gf729() -> GF:
    """Construct GF(3^6) = F_3[x]/(x^6 + x + 2) or deterministic irreducible degree-6 poly."""
    # Check x^6 + x + 2? Verify deterministically:
    # Known primitive deg-6 over F_3: x^6 + 2x^5 + 2 = [2, 0, 0, 0, 0, 2, 1] or search deterministically.
    for c1 in (1, 2):
        for c0 in (1, 2):
            for c2 in (0, 1, 2):
                cand = GF(3, [c0, c1, c2, 0, 0, 0, 1])
                x = (0, 1, 0, 0, 0, 0)
                if cand.pow(x, 729) == x and cand.pow(x, 9) != x and cand.pow(x, 27) != x:
                    try:
                        cand.check_field()
                        return cand
                    except AssertionError:
                        pass
    raise AssertionError("Failed to construct GF(3^6)")


def make_gf49() -> GF:
    """GF(7^2) = F_7[x]/(x^2 + 1) since -1 = 6 is a non-square mod 7."""
    F = GF(7, [1, 0, 1])
    F.check_field()
    return F


def make_gf2401() -> GF:
    """GF(7^4) = F_7[x]/(x^4 + 3): 3 is a primitive root mod 7, so x^4 + 3 = x^4 - 4?
    Verify deterministically for irreducible x^4 + c1*x + c0."""
    for c0 in range(1, 7):
        for c1 in range(0, 7):
            cand = GF(7, [c0, c1, 0, 0, 1])
            x = (0, 1, 0, 0)
            if cand.pow(x, 2401) == x and cand.pow(x, 49) != x:
                # Verify all nonzero elements invertible? Check order of poly via gcd/power:
                # Since 2401 = 7^4, irreducible iff x^(7^4)=x and x^(7^2)!=x!
                # Confirm on a non-square sample and full check_field:
                try:
                    cand.check_field()
                    return cand
                except AssertionError:
                    pass
    raise AssertionError("Failed to construct GF(7^4)")


def main() -> None:
    t_start = time.time()

    # 1. Exhaustive curve-line degree & non-linearity checks across all 4 regimes
    k5 = GF(5, [0, 1])
    k5.check_field()
    verify_power_shapes_exhaustive("Char-5 cubic", k5, exp=3)

    k8 = GF(2, [1, 1, 0, 1])  # x^3 + x + 1
    k8.check_field()
    verify_power_shapes_exhaustive("Char-2 Frobenius", k8, exp=2)
    verify_power_shapes_exhaustive("Char-2 cubic", k8, exp=3)

    k27 = GF(3, [1, 2, 0, 1])  # x^3 + 2x + 1
    k27.check_field()
    verify_power_shapes_exhaustive("Char-3 Frobenius", k27, exp=3)

    k7 = GF(7, [0, 1])
    k7.check_field()
    verify_power_shapes_exhaustive("Char-7 (p≡1 mod 3) quintic", k7, exp=5)

    # 2. Placed hypergraph + complete 3-orientation P3-free cluster + round-trip checks
    total_pairs = 0
    total_triples = 0

    # (a) Char 5 (p ≡ 2 mod 3), e = 3, FULL Y = F_5^2 (all 25 points!)
    F125 = GF(5, [1, 1, 0, 1])  # x^3 + x + 1
    F125.check_field()
    sig5 = find_subfield_embedding(k5, F125)
    all_Y5 = [(x, y) for x in k5.elems for y in k5.elems]
    np_, nt_ = verify_placed_instance(
        "Char-5 FULL Y=F_5^2 (GF(5)->GF(125), e=3)",
        k5, F125, sig5, exp=3, num_cosets=2, Y=all_Y5, n_X=30, seed=16201,
    )
    total_pairs += np_
    total_triples += nt_

    # (b) Char 2, e = 2 (Frobenius) AND e = 3 (cubic): GF(8) -> GF(512)
    F512 = GF(2, [1, 0, 0, 0, 1, 0, 0, 0, 0, 1])  # x^9 + x^4 + 1
    F512.check_field()
    sig2 = find_subfield_embedding(k8, F512)
    Y8 = [
        (k8.zero, k8.zero), (k8.zero, k8.one), (k8.one, k8.zero), (k8.one, k8.one),
        (k8.elems[2], k8.elems[3]), (k8.elems[4], k8.elems[5]),
        (k8.elems[6], k8.elems[7]), (k8.elems[3], k8.elems[6]),
    ]
    np_, nt_ = verify_placed_instance(
        "Char-2 Frobenius (GF(8)->GF(512), e=2)",
        k8, F512, sig2, exp=2, num_cosets=3, Y=Y8, n_X=40, seed=16202,
    )
    total_pairs += np_
    total_triples += nt_
    np_, nt_ = verify_placed_instance(
        "Char-2 cubic (GF(8)->GF(512), e=3)",
        k8, F512, sig2, exp=3, num_cosets=3, Y=Y8, n_X=40, seed=16203,
    )
    total_pairs += np_
    total_triples += nt_

    # (c) Char 3 (Frobenius e = 3): GF(27) -> GF(729)
    F729 = make_gf729()
    sig3 = find_subfield_embedding(k27, F729)
    Y27 = [
        (k27.zero, k27.zero), (k27.zero, k27.one), (k27.one, k27.zero),
        (k27.one, k27.one), (k27.elems[2], k27.elems[5]), (k27.elems[5], k27.elems[2]),
    ]
    np_, nt_ = verify_placed_instance(
        "Char-3 Frobenius (GF(27)->GF(729), e=3)",
        k27, F729, sig3, exp=3, num_cosets=3, Y=Y27, n_X=40, seed=16204,
    )
    total_pairs += np_
    total_triples += nt_

    # (d) Char 7 (p ≡ 1 mod 3!): quintic e = 5 on GF(7) -> GF(343) (both odd degrees!)
    F343 = GF(7, [2, 0, 0, 1])  # x^3 + 2 irreducible over F_7
    F343.check_field()
    sig7_5 = find_subfield_embedding(k7, F343)
    Y7 = [
        (k7.zero, k7.zero), (k7.zero, k7.one), (k7.one, k7.zero), (k7.one, k7.one),
        ((2,), (3,)), ((4,), (5,)), ((6,), (1,)), ((3,), (6,)),
    ]
    np_, nt_ = verify_placed_instance(
        "Char-7 (p≡1 mod 3) quintic (GF(7)->GF(343), e=5)",
        k7, F343, sig7_5, exp=5, num_cosets=3, Y=Y7, n_X=40, seed=16205,
    )
    total_pairs += np_
    total_triples += nt_

    # (e) Char 7 (p ≡ 1 mod 3!): FROBENIUS e = 7 on GF(49) -> GF(2401)!
    k49 = make_gf49()
    F2401 = make_gf2401()
    sig7_frob = find_subfield_embedding(k49, F2401)
    Y49 = [
        (k49.zero, k49.zero), (k49.zero, k49.one), (k49.one, k49.zero),
        (k49.one, k49.one), (k49.elems[8], k49.elems[15]),
    ]
    np_, nt_ = verify_placed_instance(
        "Char-7 (p≡1 mod 3) Frobenius (GF(49)->GF(2401), e=7)",
        k49, F2401, sig7_frob, exp=7, num_cosets=2, Y=Y49, n_X=20, seed=16206,
    )
    total_pairs += np_
    total_triples += nt_
    print(
        f"[VERIFIED] Cumulative across 6 placed instances: "
        f"total_pairs={total_pairs}, total_triples={total_triples}"
    )

    # 3. Exact small-rank tau(H) == cc(K_H, c_H) verification
    verify_small_exact_duality_tau()

    dt = time.time() - t_start
    print(f"ALL EXACT FINITE-FIELD, LINEARITY, CLUSTER-COLORING, AND DUALITY CHECKS OK ({dt:.2f}s)")


if __name__ == "__main__":
    main()
