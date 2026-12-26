#!/usr/bin/env python3
"""Case list for "e edges on m points and n blocks, girth >= 8", given Bounds(m,n). See README.md, Lemmas A-D.
Usage: cases.py m n e"""
import functools, itertools, sys
from collections import Counter
from bounds import Bounds
from encode_block import layout


def seqs(k, e, lo, hi):
    if k == 0:
        if e == 0: yield ()
        return
    for d in range(min(hi, e - lo * (k - 1)), lo - 1, -1):
        if d * k < e: break
        for r in seqs(k - 1, e - d, lo, d): yield (d,) + r


def budget(m, D, root, types, dmax=None):
    """Lemma E: sum over points of 4*(d-3)(d-4)/2 + sum over blocks of size != 2 of the deficit <= budget. None if not available."""
    e = sum(D)
    np = D.count(2)
    if min(D) < 2 or (np and root != 2 and dmax is None): return None
    rhs = sum(m - 2 * s + s * s - (s * (s - 3) if s > 3 else 0) for s in D if s != 2)
    if np:
        W = sum(len(t) + 1 for t in types) if root == 2 else 2 * dmax      # bound on the degree sum of a pair
        rhs += np * (3 * W - 2)
    return rhs - 2 * (7 * e - 12 * m)


def d_min_coll(d, D, s):
    """least number of points collinear with a point of degree d on a block of size s: its other d-1 blocks are the smallest ones"""
    rest = sorted(D); rest.remove(s)
    return s - 1 + sum(t - 1 for t in rest[:d - 1])


def phi(d): return (d - 3) * (d - 4) // 2


def phi_rest(total, r, lo):
    """min of sum phi over r integers >= lo with the given sum; None if impossible (phi is convex: balanced is optimal)"""
    if r == 0: return 0 if total == 0 else None
    if total < r * lo: return None
    q, t = divmod(total, r)
    return (r - t) * phi(q) + t * phi(q + 1)


class Cell:
    def __init__(self, m, n, e):
        self.extra = (m, n) != (23, 32)      # Lemma G for three points, and Lemma M; added after (23,32) had been run
        self.m, self.n, self.e = m, n, e
        B = self.B = Bounds(m, n)
        self.rowmin = max(e - B.u(m - 1, n), 0)
        self.colmin = max(e - B.u(m, n - 1), 0)

    def low(self, D):
        """Lemma B: a point on a block of size s has degree >= e + 1 - s - ex(m-1,n-1). low[0] = bound for every point"""
        return {0: self.rowmin} | {s: max(self.rowmin, self.e + 1 - s - self.B.u(self.m - 1, self.n - 1)) for s in set(D) if s > 0}

    def block_seqs(self):
        """Lemma A: the j smallest blocks have at least e - ex(m,n-j) ones"""
        for D in seqs(self.n, self.e, self.colmin, self.m):
            t = 0
            for j in range(1, self.n):
                t += D[-j]
                if t < self.e - self.B.u(self.m, self.n - j): break
            else: yield D

    def subsets_ok(self, types, root):
        """Lemma G for X = any set of root points: their blocks are the root and the listed ones"""
        a = [(len(t), sum(t)) for t in types]
        for w in range(1, root + 1):
            for sub in set(itertools.combinations(a, w)):
                if root + sum(s for _, s in sub) < self.need(w, 1 + sum(y for y, _ in sub)): return False
        return True

    def types(self, D, root):
        """Lemma C: sorted tuples of k=root point types (sizes of the other blocks, non-increasing), types non-increasing"""
        m, n, e = self.m, self.n, self.e
        low = self.low(D); av = Counter(D); av[root] -= 1
        S = sorted((s for s in av if av[s] > 0 and s > 0), reverse=True)
        need = e - self.B.u(m - root, n - 1)       # total degree of the root points
        pts = []

        def rec(i, t, N):
            if i == len(S):
                d = len(t) + 1
                if d >= max([low[root]] + [low[s] for s in t]) and sum(t) + root >= e - self.B.u(m - 1, n - d): pts.append(t)
                return
            for c in range(av[S[i]] + 1):
                if N + c * (S[i] - 1) > m - root: break
                rec(i + 1, t + (S[i],) * c, N + c * (S[i] - 1))
        rec(0, (), 0)
        pts.sort(reverse=True); w = [sum(s - 1 for s in t) for t in pts]

        def comb(i, left, acc, N, use):
            if left == 0:
                if sum(len(t) + 1 for t in acc) >= need and (not self.extra or self.subsets_ok(acc, root)): yield tuple(acc)
                return
            for j in range(i, len(pts)):
                if N + w[j] > m - root: continue
                u = use + Counter(pts[j])
                if any(u[s] > av[s] for s in u): continue
                yield from comb(j, left - 1, acc + [pts[j]], N + w[j], u)
        yield from comb(0, root, [], 0, Counter())

    def need(self, x, y):
        """at least this many ones meet any x points and y blocks (Lemma G)"""
        if x > self.m or y > self.n: return 10 ** 9
        if x == 0 and y == 0: return 0
        if x == self.m or y == self.n: return self.e
        return self.e - self.B.u(self.m - x, self.n - y)

    @functools.lru_cache(None)
    def basic_cuts(self, D):
        """Lemma G for two collinear points: list of (i, j, c) with c in {0,1}: if no block of size > 3 meets p or q, and (c = 1) p lies on
        a block of size 2, then d(p) <= i and d(q) <= j is impossible. Only maximal (i,j) are returned."""
        lo = max(self.low(D)[0], 1); out = []
        for c in (0, 1):
            if c and 2 not in D: continue
            bad = lambda i, j: 3 * (i + j - 1) - c < self.need(2, i + j - 1)
            good = [(i, j) for i in range(lo, 9) for j in range(lo, 9)
                    if all(bad(u, v) for u in range(lo, i + 1) for v in range(lo, j + 1))]
            out += [(i, j, c) for i, j in good if (i + 1, j) not in good and (i, j + 1) not in good]
        if self.extra:
            out.append((self.dmax(D),))      # (d,): maximum degree
            for c in (0, 1):                 # (i,c): a point of degree <= i (c = 1: on a pair) is on a block of size > 3
                i = lo
                if (c and 2 not in D) or 3 * i - c >= self.need(1, i): continue
                while 3 * (i + 1) - c < self.need(1, i + 1): i += 1
                out.append((i, c))
        return out

    def pair_cuts(self, D):
        """all cuts given to encode_block.build"""
        out = list(self.basic_cuts(D)); lo = max(self.low(D)[0], 1)
        if self.reach(D) is not None and max(D) > 3:     # (d,w,0,zm,0): Lemma R for tree blocks of size 3, and the cap for Z points
            zm = self.zmax(D); out += [(d, self.room(D, d, 3), 0, zm, 0) for d in range(lo, self.dmax(D) + 1)]
        if self.extra:                       # (i,j,l,c): p ~ q ~ r, d(p)<=i, d(q)<=j, d(r)<=l; y = d(p)+d(q)+d(r)-2 blocks
            for c in (0, 1):
                if c and 2 not in D: continue
                Y = 3 * lo - 2
                if 3 * Y - c >= self.need(3, Y): continue
                while 3 * (Y + 1) - c < self.need(3, Y + 1): Y += 1
                two = [o[:2] for o in out if len(o) == 3 and o[2] <= c]
                hit = lambda a, b: any(a <= u and b <= v for u, v in two)
                out += [(i, j, Y + 2 - i - j, c) for i in range(lo, Y) for j in range(lo, Y) if lo <= Y + 2 - i - j <= i
                        and not hit(i, j) and not hit(j, i) and not hit(j, Y + 2 - i - j) and not hit(Y + 2 - i - j, j)]
        return out

    def cubes(self, D, root, types, prefix, length):
        """Lemma F: all extensions of prefix to the given length (exact degrees of the level-2 points, in row order) that respect
        S1-S3 and Lemma E."""
        m = self.m; low = self.low(D); lo = low[0]
        groups, _, z = layout(m, D, root, types)
        dm = self.dmax(D) if self.extra else self.n
        sb = [0] + list(itertools.accumulate(sorted(D)))
        bud = budget(m, D, root, types, dm if self.extra else None); k = root
        dk = [len(t) + 1 for t in types]; coll0 = [sum(s - 1 for s in t) + root - 1 for t in types]
        blocks = [(i, b) for i, g in enumerate(groups) for b in g if b]
        first = {}                              # row -> row whose degree is an upper bound
        for i, g in enumerate(groups):
            for b in g:
                for u, v in zip(b, b[1:]): first[v] = u
            for b, c in zip(g, g[1:]):
                if b and len(b) == len(c): first[c[0]] = b[0]
            if i and types[i] == types[i - 1] and types[i] and g[0]: first[g[0][0]] = groups[i - 1][0][0]
        fl = self.free_low(D, root, types)
        mn = {r: max(1, lo if len(b) > 3 - 1 else fl, low[len(b) + 1]) for _, b in blocks for r in b}
        big = max(D) - 1; base = 0
        if bud is not None and root != 2: base = m - 2 * root + root * root - sum(coll0)
        if base < 0: return

        rows = [(r, i, bi) for bi, (i, b) in enumerate(blocks) for r in b]       # level-2 point, its q_i, its block
        excess = sum(t - 3 for t in D if t > 3)
        fixed = [sum(t) + (root if i == 0 else 0) for i, t in enumerate(types)]

        free_excess = sum(t - 3 for t in layout(m, D, root, types)[1] if t > 3)
        qsub = {i: sorted({(1 + len(s), sum(coll0[h] + dk[h] - root for h in s), sum(dk[h] - 1 for h in s))
                           for w in range(k) for s in itertools.combinations([h for h in range(k) if h != i], w)}) for i in range(k)}
        Wr = sum(dk); use_reach = self.reach(D) is not None and root > 3; zm = self.zmax(D) if self.extra and root > 3 else dm

        def ball(pre):
            """Lemma G for X = q_i, any other root points, and the j level-2 points of q_i of smallest degree; Lemma N at q_i;
            root choice: a block of size root has degree sum <= that of the root"""
            if pre and pre[-1] > dm: return False
            for i in range(k):
                known = sorted(pre[r - k] for r, i2, _ in rows if i2 == i and r - k < len(pre))
                if not known: continue
                y, o = dk[i], coll0[i] + dk[i]
                for j, d in enumerate(known, 1):
                    y += d - 1; o += 3 * (d - 1)
                    for x, oo, yy in qsub[i]:
                        if o + free_excess + oo < self.need(j + x, y + yy): return False
                total = sum(1 for _, i2, _ in rows if i2 == i)
                rest = (total - len(known)) * (lo - 1) + sum(dk[h] - 1 for h in range(k) if h != i)
                if dk[i] + sum(d - 1 for d in known) + rest > self.n: return False
            if use_reach:
                for i, b in blocks:              # Lemma R at the level-2 points; unknown siblings count with their minimum
                    if b[0] - k >= len(pre): break
                    v = [pre[r - k] if r - k < len(pre) else mn[r] for r in b]; tot = sum(v) - len(v) + dk[i] - 1
                    for r, w in zip(b, v):
                        if r - k < len(pre) and tot - (w - 1) > self.room(D, w, len(b) + 1): return False
            for i, b in blocks:
                if len(b) + 1 == root and b[-1] - k < len(pre) and dk[i] + sum(pre[r - k] for r in b) > Wr: return False
            return True

        def local(pre):
            """Lemma G: X = some q's and level-2 points of one q_i; all their blocks are deleted as well"""
            last = len(pre) - 1
            if last >= len(rows): return True
            r, i, bi = rows[last]                # sets containing the newest point only
            cand = [u for u in range(last) if rows[u][1] == i]
            others = [h for h in range(k) if h != i]
            for w in range(0, 4):
                for sub in itertools.combinations(cand, w):
                    X = sub + (last,)
                    for with_i in (0, 1):
                        base_n = sum(pre[u] - 1 for u in X); used = {rows[u][2] for u in X}
                        # blocks of X outside the tree have size <= 3, up to the total excess
                        ones0 = 3 * base_n + (free_excess if self.extra else excess)
                        if with_i: n0 = dk[i]; o0 = coll0[i] + dk[i]           # all blocks of q_i, root included
                        else: n0 = len(used); o0 = sum(len(blocks[t][1]) + 1 for t in used)
                        if ones0 + o0 < self.need(w + 1 + with_i, base_n + n0): return False
                        if with_i:
                            for h in others[:1] if root == 2 else ():
                                if ones0 + o0 + coll0[h] + dk[h] - root < self.need(w + 3, base_n + n0 + dk[h] - 1): return False
            return True

        def fine(pre):
            if pre and not local(pre): return False
            if self.extra and not ball(pre[:z - k]): return False
            rest = self.e - sum(dk) - sum(pre)
            f = phi_rest(rest, m - k - len(pre), lo)
            if self.extra and f is not None:         # points still to come: level-2 points have degree >= mn, Z points >= fl
                if rest < sum(mn[r] for r in range(k + len(pre), z)) + fl * (m - max(z, k + len(pre))): return False
            if f is None: return False
            if self.extra:
                left = m - k - len(pre)
                nz = m - max(z, k + len(pre))
                if rest > (left - nz) * dm + nz * zm: return False
                if len(pre) > z - k and max(pre[z - k:]) > zm: return False
                # Lemma M with the known points only (any x points and the y smallest blocks)
                a = 0
                for x, v in enumerate(sorted(dk + list(pre)), 1):
                    a += v
                    if x < m and any(a + sb[y] < self.need(x, y) for y in range(0, 12)): return False
            tot = 4 * (f + sum(map(phi, dk)) + sum(map(phi, pre))) + base
            for i, b in blocks:
                s = len(b) + 1
                if b[-1] - k < len(pre):
                    # coll(p) <= 2 d_p + sum of (size-3) over blocks through p of size > 3
                    extra = 0 if big <= 2 else (len(b) * sum(t - 3 for t in D if t > 3))
                    lim = m - 2 * s + s * s - coll0[i]
                    least = sum(d_min_coll(pre[r - k], D, s) for r in b)
                    if least > lim: return False
                    if s != 2: tot += max(0, lim - sum(2 * pre[r - k] for r in b) - extra)
            return bud is None or tot <= bud

        def rec(pre):
            if len(pre) == length:
                yield tuple(pre); return
            r = k + len(pre); hi = pre[first[r] - k] if r in first else self.n
            for v in range(mn[r], hi + 1):
                q = pre + [v]
                if fine(q): yield from rec(q)
        if all(fine(list(prefix[:l])) for l in range(len(prefix) + 1)): yield from rec(list(prefix))

    @functools.lru_cache(None)
    def dmax(self, D):
        """Lemma N: largest possible degree of a point. d(p) + sum over q ~ p of (d(q)-1) <= n."""
        low = self.low(D); bigs = [s for s in D if s > 3]; best = 0
        lo3 = low.get(3, low[0]) - 1
        # least contribution of a triple on p: both points of minimum degree unless the pair cut (lo,lo,0) forbids it
        lo33 = 2 * (lo3 + 1) - 1             # blocks on two collinear points of degree lo3+1
        t3 = 2 * lo3 + (1 if lo3 >= 0 and 3 * lo33 < self.need(2, lo33) else 0)
        for d in range(1, self.n + 1):
            least = None
            for r in range(len(bigs) + 1):
                for on in itertools.combinations(bigs, r):
                    for pr in range(min(D.count(2), d - r) + 1 if r <= d else 0):
                        t = d - r - pr
                        # a triple whose points avoid the big blocks contributes >= t3; each big block not on p meets at most one point q ~ p;
                        # a big block on p meets no further block of p
                        v = d + sum((s - 1) * (low[s] - 1) for s in on) + pr * (low.get(2, 1) - 1) + max(t * 2 * lo3, t * t3 - (len(bigs) - r) * (t3 - 2 * lo3) if r == 0 else 0)
                        least = v if least is None else min(least, v)
            if least is not None and least <= self.n: best = d
        return best

    @functools.lru_cache(None)
    def reach(self, D):
        """Lemma R: (t3, red). A triple on p whose two other points avoid all big blocks has sum of (d(q)-1) >= t3. Each big block other than the
        root lowers the total over the blocks of p by at most red. None if a block of size 2 exists or the mode is off."""
        if not self.extra or min(D) < 3: return None
        lo = self.low(D)[0]; two = [t for t in self.basic_cuts(D) if len(t) == 3 and t[2] == 0]
        t3 = min(u + v - 2 for u in range(lo, 12) for v in range(lo, 12) if not any(u <= i and v <= j for i, j, _ in two))
        big = min([(s - 1) * (lo - 1) for s in D if s > 3], default=t3)
        return t3, max(0, t3 - 2 * (lo - 1), t3 - big)

    def room(self, D, d, tree):
        """Lemma R for a non-root point p of degree d; tree = None (Z point) or the size of its tree block. Largest value allowed for the sum of
        (d(q)-1) over the other points q of the tree block (>= 0 iff possible, for a Z point)."""
        t3, red = self.reach(D)
        nb = sum(s > 3 for s in D) - 1 - (1 if tree is not None and tree > 3 else 0)       # big blocks other than the root and the tree block
        r = d - (tree is not None)
        return self.n - d - r * t3 + min(r, max(nb, 0)) * red

    def zmax(self, D):
        """largest degree of a Z point"""
        if self.reach(D) is None or max(D) == 3: return self.dmax(D)
        return max([d for d in range(1, self.dmax(D) + 1) if self.room(D, d, None) >= 0], default=0)

    def free_low(self, D, root, types):
        """least degree of a point that is neither a root point nor on a free big block: by the one-point cut of Lemma G it exceeds i.
        Used only if no free big block exists; level-2 points on a tree block of size > 3 are exempt."""
        lo = self.low(D)[0]
        if self.extra and not any(s > 3 for s in layout(self.m, D, root, types)[1]):
            for t in self.basic_cuts(D):
                if len(t) == 2 and t[1] == 0: lo = max(lo, t[0] + 1)
        return lo

    def multi(self, D, degs):
        """Lemma M: the x points and y blocks of smallest degree carry together at least need(x,y) ones"""
        if max(degs) > self.dmax(D): return False
        a = [0] + list(itertools.accumulate(sorted(degs))); b = [0] + list(itertools.accumulate(sorted(D)))
        return all(a[x] + b[y] >= self.need(x, y) for x in range(self.m) for y in range(self.n) if x + y)

    def zcubes(self, D, root, types, prefix):
        """Lemma F for a prefix that fixes all level-2 degrees: append every non-increasing vector of Z degrees within the budget"""
        _, _, z = layout(self.m, D, root, types); lo = self.free_low(D, root, types)
        rest = self.e - sum(len(t) + 1 for t in types) - sum(prefix)
        if z == self.m: return
        dm = self.zmax(D) if root > 3 else self.dmax(D)
        for s in seqs(self.m - z, rest, lo, self.n):
            if self.extra and s[0] > dm: continue
            q = tuple(prefix) + s
            if self.extra and not self.multi(D, [len(t) + 1 for t in types] + list(q)): continue
            if any(True for _ in self.cubes(D, root, types, q, len(q))): yield q

    def pcubes(self, D, root, types, cube):
        """Lemma P: positions (rows u < v) of the unique free block of size 2, for a symmetric full cube"""
        m, k = self.m, root; low = self.low(D)
        groups, free, z = layout(m, D, root, types); own = {r: i for i, g in enumerate(groups) for b in g for r in b}
        W = sum(len(t) + 1 for t in types)
        for u in range(k, m):
            for v in range(u + 1, m):
                if u in own and own[u] == own.get(v): continue
                a, b = cube[u - k], cube[v - k]
                if min(a, b) >= low[2] and (root != 2 or a + b <= W): yield tuple(cube) + (u, v)

    def root(self, D):
        if self.extra and max(D) > 3: return max(D)
        return min(D) if min(D) == 2 else max(D)

    def all(self):
        for D in self.block_seqs():
            r = self.root(D)
            for t in self.types(D, r): yield D, r, t


if __name__ == "__main__":
    c = Cell(*map(int, sys.argv[1:4])); print("rowmin", c.rowmin, "colmin", c.colmin)
    for D in c.block_seqs():
        r = c.root(D); L = list(c.types(D, r)); print(dict(Counter(D)), "low", c.low(D), "root", r, "types", len(L), flush=True)
        ta = tf = 0
        for t in L:
            g, _, z = layout(c.m, D, r, t); na = sum(map(len, g[0]))
            a = sum(1 for _ in c.cubes(D, r, t, (), na)); ta += a
            if len(sys.argv) > 4: f = sum(1 for _ in c.cubes(D, r, t, (), z - r)); tf += f; print("  ", t, a, f, flush=True)
        print("   first-point cubes", ta, "full cubes", tf, flush=True)
