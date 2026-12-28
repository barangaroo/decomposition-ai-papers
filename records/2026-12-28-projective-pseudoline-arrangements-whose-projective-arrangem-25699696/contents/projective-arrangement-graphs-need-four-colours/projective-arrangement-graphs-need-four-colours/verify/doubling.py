"""Blanc's doubling realised on wiring diagrams, starting from the 26-line witness.

The witness's 25 affine lines (chart Z=1) give a wiring diagram on m=25 wires; Z=0 is the line at infinity.
Doubling at a wire l whose projective line carries no edge outside a 3-cycle: replace l by a bundle of m wires;
when l crossed a wire a, a now crosses the whole bundle; before l's first crossing and after each of its m-1
crossings the bundle performs one round of odd-even transposition (m rounds, which reverse the bundle).
The result (2m-1 wires, n' = 2n-2 pseudolines) is checked to be a simple arrangement with (n'(n'-1)-5)/3
pairwise edge-disjoint 3-cycles and a 5-cycle as remaining edges.  Three doublings give n = 50, 98, 194.
With --write the words are written to words/; otherwise they must equal the shipped words/word_n*.json."""
import sys, os, json, itertools
from fractions import Fraction as F
from common import is_reduced_w0, proj_seqs, graph, triangle_partition, is_single_5_cycle
from witness26 import NORMALS

def word_from_normals(Nm):
    aff = [i for i in range(len(Nm)) if Nm[i][1] != 0]
    s = {i: F(-Nm[i][0], Nm[i][1]) for i in aff}; d = {i: F(-Nm[i][2], Nm[i][1]) for i in aff}
    wires = sorted(aff, key=lambda i: -s[i])            # bottom-to-top at x = -infinity
    label = {w: k for k, w in enumerate(wires)}          # wire label = left-end track
    cr = sorted(((d[j]-d[i]) / (s[i]-s[j]), i, j) for i, j in itertools.combinations(aff, 2))
    word = []; pos = list(wires); k = 0
    while k < len(cr):
        batch = [c for c in cr[k:] if c[0] == cr[k][0]]; k += len(batch)
        while batch:
            for c in batch:
                a, b = pos.index(c[1]), pos.index(c[2])
                if abs(a - b) == 1:
                    pos[a], pos[b] = pos[b], pos[a]; word.append(max(a, b)); batch.remove(c); break
            else: raise AssertionError("crossings at equal x on non-adjacent tracks")
    return len(aff), word

def double(m, word, l, parity):
    pos = list(range(m)); new = []; k = 0
    def rnd():
        nonlocal k
        bt = pos.index(l)
        for b in range((k + parity) % 2, m - 1, 2): new.append(bt + b + 1)
        k += 1
    rnd()
    for r in word:
        a, b = pos[r - 1], pos[r]
        if l not in (a, b):
            bt = pos.index(l); t = r - 1
            new.append((t if t < bt else t + m - 1) + 1)
        else:
            bt = pos.index(l)
            new.extend((bt + m - q) for q in range(m)) if a == l else new.extend((bt + q) for q in range(m))
            pos[r - 1], pos[r] = b, a; rnd(); continue
        pos[r - 1], pos[r] = b, a
    assert k == m
    return 2 * m - 1, new

def certify(m, word):
    n = m + 1; N, E = graph(proj_seqs(m, word)); tris, rest = triangle_partition(N, E)
    ok = len(tris) == (n*(n-1) - 5) // 3 and is_single_5_cycle(rest)
    return ok, len(tris), rest, N

if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    m, word = word_from_normals(NORMALS)
    ok, t, rest, N = certify(m, word); assert ok and t == 215
    out = {26: (m, word)}
    for _ in range(3):
        n = m + 1
        on_rest = set()
        V = {k: p for k, p in enumerate(itertools.combinations(range(n), 2))}
        for u, w in rest: on_rest |= set(V[u]) & set(V[w])
        for l in range(m):
            if l in on_rest: continue
            M, nw = double(m, word, l, 0)
            assert is_reduced_w0(M, nw)
            ok, t, rest2, N = certify(M, nw)
            if ok: break
        else: raise AssertionError("no doubling reached the bound")
        m, word, rest = M, nw, rest2; out[m + 1] = (m, word)
    summary = []
    for n, (mm, w) in sorted(out.items()):
        path = os.path.join(here, "words", "word_n%d.json" % n)
        if "--write" in sys.argv:
            json.dump({"m": mm, "word": w}, open(path, "w"))
        else:
            D = json.load(open(path)); assert D["m"] == mm and D["word"] == w, "shipped word differs: n=%d" % n
        summary.append("%d (%d 3-cycles)" % (n, (n*(n-1) - 5) // 3))
    print("DOUBLING OK: rebuilt n = " + ", ".join(summary) + "; each word is a simple arrangement with a 5-cycle as the "
          "remaining edges" + ("; words written" if "--write" in sys.argv else "; identical to the shipped words/"))
