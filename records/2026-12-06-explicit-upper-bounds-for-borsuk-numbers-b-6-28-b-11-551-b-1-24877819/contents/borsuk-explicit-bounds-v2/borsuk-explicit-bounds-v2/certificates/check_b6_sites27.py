"""Replay the 27-site Borsuk certificate. Uses only integral arithmetic."""
import json
from itertools import product
from pathlib import Path

from replay_b6_sites29 import cone_rays, dot, primitive


def split_cone(cone, cut):
    """Cut a pointed cone; its two outputs cover it including their boundary."""
    normals, rays = cone
    bit = 1 << len(normals)
    groups = [[], []]
    on_plane = []
    for ray, active in rays:
        value = dot(ray, cut)
        if value == 0:
            on_plane.append((ray, active | bit))
        else:
            groups[value < 0].append((ray, active, value))
    assert all(groups)
    for (p, p_mask, pos), (q, q_mask, neg) in product(*groups):
        shared = p_mask & q_mask
        # The minimal face containing p and q consists of the points
        # satisfying all their common tight inequalities with equality.
        # It is a two-face iff p,q are its only extreme rays.
        if any(active & shared == shared and r != p and r != q for r, active in rays):
            continue
        new = primitive([pos*b-neg*a for a, b in zip(p, q)])
        on_plane.append((new, shared | bit))
    return [(normals+[tuple(sign*x for x in cut)],
             on_plane+[(r, mask) for r, mask, _ in group])
            for sign, group in zip((1,-1), groups)]


def integer_vector(value):
    return isinstance(value, list) and len(value) == 5 and all(type(x) is int for x in value)


def verify_tree(tree, left, right, num, den):
    if tree is None or integer_vector(tree):
        first = [r for r, _ in left[1]]
        second = [r for r, _ in right[1]]
        if tree is not None:
            axis = tree
            assert any(axis)
            scale = (den-num)*dot(axis, axis)
            # den*||axis||^2 (I + mu*(2*axis*axis^T/||axis||^2-I)) x.
            first = [tuple(scale*a+2*num*dot(x, axis)*u for a, u in zip(x, axis))
                     for x in first]
        assert all(dot(x, y) >= 0 for x, y in product(first, second))
        return 1, len(first)*len(second)
    assert isinstance(tree, list) and len(tree) == 4
    side, cut, pos, neg = tree
    assert type(side) is int and side in (0, 1) and integer_vector(cut) and any(cut)
    parts = split_cone((left, right)[side], cut)
    totals = []
    for subtree, part in zip((pos, neg), parts):
        a, b = (left, part) if side else (part, right)
        totals.append(verify_tree(subtree, a, b, num, den))
    return tuple(map(sum, zip(*totals)))


def check():
    data = json.loads(Path(__file__).with_name('b6-sites27.json').read_text())
    sites, trees = data['sites'], data['trees']
    assert len(sites) == len(trees) == 27 and all(integer_vector(v) for v in sites)
    assert len(set(map(tuple, sites))) == 27
    num, den = data['mu']
    assert type(num) is int and type(den) is int and 0 < num < den
    margin = 12*den**2-5*(den+7*num)**2
    assert (num, den) == (1569, 20000) and margin == 268555 > 0
    leaves = pairs = incidence = 0
    for i, tree in enumerate(trees):
        site = sites[i]
        others = sites[:i]+sites[i+1:]
        normals = [tuple(a-b for a, b in zip(site, other)) for other in others]
        rays = cone_rays(site, others)
        assert len(rays) >= 5
        incidence += len(rays)
        cone = (normals, [(r, sum(1 << j for j, n in enumerate(normals) if not dot(r, n)))
                          for r in rays])
        l, p = verify_tree(tree, cone, cone, num, den)
        leaves += l
        pairs += p
    assert (incidence, leaves, pairs) == (1350, 1268, 1224234)
    print(f"{len(sites)} sites, {incidence} original ray incidences, {leaves} cone pairs, "
          f"{pairs} integer ray-pair tests, strict threshold margin {margin}; b(6) <= 28.")


if __name__ == '__main__':
    check()
