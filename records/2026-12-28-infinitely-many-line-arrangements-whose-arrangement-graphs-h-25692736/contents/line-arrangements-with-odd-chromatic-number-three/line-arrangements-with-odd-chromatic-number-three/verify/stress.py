"""Attempts to break the result (standard library only).
1. Second route for Theorem 1: from the wiring word alone (no Lemma 4, no labels in the test), check the
   criterion 'at every degree-4 crossing, exactly one of its two wires shows equal colours on both sides,
   at every degree-2 crossing the two neighbours differ, and the colouring is proper', which is equivalent to
   being an odd 3-colouring, for t = 1..10.
2. Mutations that must be rejected: each of the six cases of the colour rule shifted by 1 or 2; one vertex
   recoloured (sample); the two crossings of one 2x2 block exchanged in Lemma 4; a letter of the word dropped,
   duplicated or moved; and, through check.run_checks itself: a fourth colour on some T(k), merged bands,
   exchanged band names, corrupted entries of the typed Table 3 and of the table printed in the paper.
3. Proposition 3 against brute force: on 4-regular circulant graphs, every odd 3-colouring found has all
   colour classes of even size, and colourings exist for several graphs (the test is not vacuous).
4. Every program refuses python -O.
"""
import subprocess, sys, random, itertools
from common import (doubled_word, crossings, graph, label, lemma1_graph, lemma1_sequences, colour,
                    is_odd_colouring)
random.seed(20261228)

# 1. criterion from the word
def criterion_ok(n, w, col_of):
    cr, along = crossings(n, w)
    pos_on = {}
    for wire, L in along.items():
        for i, c in enumerate(L): pos_on.setdefault(c, []).append((wire, i))
    for c, lst in pos_on.items():
        eq = []; nbcols = []
        for wire, i in lst:
            L = along[wire]; side = [L[j] for j in (i - 1, i + 1) if 0 <= j < len(L)]
            for u in side: assert col_of[u] != col_of[c], "not proper"
            nbcols += [col_of[u] for u in side]
            if len(side) == 2: eq.append(col_of[side[0]] == col_of[side[1]])
        deg = len(nbcols)
        if deg == 4 and eq.count(True) != 1: return False
        if deg == 2 and nbcols[0] == nbcols[1]: return False
    return True

for t in range(1, 11):
    m = 6 * t + 3; n, w, wire = doubled_word(m); cr, _ = crossings(n, w)
    col_of = [colour(m, label(m, wire, p)) for (p, r) in cr]
    assert set(col_of) == {0, 1, 2}, ("palette", t)
    assert criterion_ok(n, w, col_of), t
route2 = 10

# 2. mutations
def rule_mut(case, shift):
    def f(m, v):
        q = (m - 1) // 2; c = colour(m, v)
        if v[0] == 'T': cs = 0
        else:
            _, k, d, a, b = v
            cs = 1 if a != b else (2 if a == 0 and d < q else 3 if a == 0 else 4 if d == 1 else 5)
        return (c + shift) % 3 if cs == case else c
    return f

killed = 0
for case in range(6):
    for shift in (1, 2):
        f = rule_mut(case, shift)
        bad = False
        for t in (1, 2, 3):
            m = 6 * t + 3; A = lemma1_graph(m)
            if not is_odd_colouring(A, {v: f(m, v) for v in A}): bad = True; break
        assert bad, ("mutated rule accepted", case, shift)
        killed += 1
m = 21; A = lemma1_graph(m); base = {v: colour(m, v) for v in A}
for v in random.sample(sorted(A, key=str), 60):
    for s in (1, 2):
        c2 = dict(base); c2[v] = (c2[v] + s) % 3
        assert not is_odd_colouring(A, c2), ("recoloured vertex accepted", v)
        killed += 1
# exchange the two crossings of one block on one line: changes the graph, rule must fail or graph must differ
for (k, s) in [(0, 0), (4, 1), (7, 0)]:
    seqs = lemma1_sequences(m); seq = list(seqs[(k, s)]); i = 2 * 3
    seq[i], seq[i + 1] = seq[i + 1], seq[i]; seqs[(k, s)] = seq
    adj = {}
    for sq in seqs.values():
        for u, v in zip(sq, sq[1:]): adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    assert adj != A and not is_odd_colouring(adj, base), "block exchange not detected"
    killed += 1
# corrupted inputs fed to the checks of check.py itself (run_checks), each of which must fail
import check as _check

def _rejected(**kw):
    try:
        _check.run_checks(T=10, words=False, **kw)
    except AssertionError:
        return True
    return False

def _four(m, v):
    return 3 if v[0] == 'T' and v[1] % 3 == 1 else colour(m, v)
def _four_late(m, v):
    return 3 if m >= 33 and v[0] == 'T' and v[1] == 1 else colour(m, v)
def _swapped_late(d, q):
    x = _check.band(d, q)
    return {'2': 'q-1', 'q-1': '2'}.get(x, x) if q >= 10 else x
def _merged(d, q):
    x = _check.band(d, q)
    return 'mid' if x in ('2', 'q-1') else x
def _swapped(d, q):
    x = _check.band(d, q)
    return {'2': 'q-1', 'q-1': '2'}.get(x, x)
assert not _rejected(), "the true inputs must pass run_checks"
assert _rejected(colour_fn=_four), "a fourth colour must be rejected"
assert _rejected(band_fn=_merged), "merged bands must be rejected"
assert _rejected(band_fn=_swapped), "exchanged band names must be rejected"
assert _rejected(colour_fn=_four_late), "a fourth colour from t = 5 on must be rejected"
assert _rejected(band_fn=_swapped_late), "band names exchanged only for q >= 10 must be rejected"
killed += 5
T3 = _check.TABLE3
for v in list(T3)[:4]:
    cv, nb = T3[v]
    u0 = next(iter(nb)); bad = dict(T3); nb2 = dict(nb); nb2[u0] = (nb2[u0] + 1) % 3; bad[v] = (cv, nb2)
    assert _rejected(table=bad), ("typed Table 3 corruption accepted", v)
    killed += 1
import glob as _glob
_paper = open(_glob.glob("../paper/*.md")[0], encoding="utf-8").read()
_row = next(l for l in _paper.split("\n") if l.startswith("| X(0,2,1,0) |"))
def _field(row, k, f):
    """Change cell k of a printed row by f, keeping the canonical single-space layout."""
    cells = [x.strip(" ") for x in row[1:-1].split("|")]
    cells[k] = f(cells[k])
    return "| " + " | ".join(cells) + " |"
_corrupt = [
    _field(_row, 3, lambda x: x.replace("X(0,3,1,1):1", "X(0,3,1,1):10")),   # neighbour colour out of range
    _field(_row, 4, lambda x: x.replace("1:3", "1:2")),                      # count digit
    _field(_row, 2, lambda x: "1"),                                          # vertex colour
    _field(_row, 1, lambda x: "q\u22121"),                                  # band name
    _field(_row, 3, lambda x: x.replace("X(1,1,0,0):1", "X(1,1,0,0):2")),   # neighbour colour
]
for bad in _corrupt:
    assert bad != _row, "corruption did not change the row"
    text = _paper.replace(_row, bad)
    try:
        pr = _check.paper_table3(text)
    except AssertionError:
        killed += 1; continue
    assert _rejected(printed=pr), ("printed Table 3 corruption accepted", bad)
    killed += 1
_lines = _paper.split("\n")
_sep = _lines[_lines.index("| vertex | band | colour | neighbours (colour) | counts |") + 1]
assert _paper.count(_sep) == 1, "Table 3 separator must occur once"
def _sep_ws(ch):
    """Insert ch right after the second run of hyphens in the separator."""
    f = _sep.split("|"); f[2] = f[2] + ch
    return "|".join(f)
_hdr = "| vertex | band | colour | neighbours (colour) | counts |"
_h = _lines.index(_hdr)
_cap = next(k for k in range(_h, len(_lines)) if _lines[k].startswith("Table: "))
assert _lines[_h - 1] == "" and _lines[_cap - 1] == "" and _lines[_cap] == _check.CAPTION and _lines[_cap + 1] == ""
def _at(k, new):
    """The paper with line k replaced by new (mutation by position)."""
    L = list(_lines); L[k] = new
    return "\n".join(L)
assert _sep == _check.SEPARATOR and len(_check.paper_table3(_paper)) == 21
for bad_text, why in [
    (_paper.replace(_row, _row + "\n" + _row.rsplit("|", 2)[0] + "|"), "duplicate row with the counts cell missing"),
    (_paper.replace(_row, "| " + _row), "extra leading pipe"),
    (_paper.replace(_row + "\n", ""), "row removed"),
    (_paper.replace(_sep, _sep + "---"), "extra separator field"),
    (_paper.replace(_sep, _sep + ":"), "broken separator"),
    (_paper.replace(_sep, _sep_ws("\u00a0")), "no-break space in the separator"),
    (_paper.replace(_sep, _sep_ws(" ")), "space padding in the separator"),
    (_at(_h - 1, "\u00a0"), "no-break space on the empty line before the table"),
    (_at(_cap - 1, "\u00a0"), "no-break space on the empty line before the caption"),
    (_at(_cap, "Table:  " + _lines[_cap][7:]), "padded caption"),
    (_at(_cap, "Table: "), "empty caption"),
    (_at(_cap + 1, "\u00a0"), "no-break space on the empty line after the caption"),
    (_at(_cap, _lines[_cap] + " "), "trailing space after the caption"),
    (_at(_cap, "Table: <!-- caption -->"), "caption hidden in a comment"),
    (_at(_cap, "Table: \u200b"), "zero-width caption"),
    (_paper.replace(_row, _row.replace(" | 2 | ", " |  2 | ", 1)), "extra space in a cell"),
    (_paper.replace(_row, _row.replace(" | 2 | ", " |\u00a02 | ", 1)), "no-break space in a cell"),
]:
    if bad_text == _paper:
        raise RuntimeError("mutation did not change the paper: " + why)
    try:
        _check.paper_table3(bad_text)
        raise RuntimeError("accepted: " + why)
    except AssertionError:
        killed += 1
assert _rejected(table={}), "empty typed table must be rejected"
killed += 1
try:
    _check.paper_table3(_paper.replace(_row, _row + "\n" + _row.replace("| 0 | X(", "| 2 | X(", 1)))
    raise RuntimeError("duplicate printed row accepted")
except AssertionError:
    killed += 1
n, w, wire = doubled_word(15)
for mut in ("drop", "dup", "move"):
    w2 = list(w); i = random.randrange(len(w2))
    if mut == "drop": del w2[i]
    elif mut == "dup": w2.insert(i, w2[i])
    else:
        x = w2.pop(i); w2.insert((i + 37) % len(w2), x)
    try:
        cr, adj = graph(n, w2); labs = [label(15, wire, p) for (p, r) in cr]
        E2 = {frozenset((labs[a], labs[b])) for a in adj for b in adj[a]}
        A15 = lemma1_graph(15); Ea = {frozenset((u, v)) for u in A15 for v in A15[u]}
        assert E2 != Ea, "corrupted word gives the same graph"
    except AssertionError as e:
        assert "same graph" not in str(e), e
    killed += 1

# 3. Proposition 3 by brute force on circulants
def circulant(N, S):
    adj = {i: set() for i in range(N)}
    for i in range(N):
        for s in S: adj[i].add((i + s) % N); adj[(i + s) % N].add(i)
    return adj

def odd3_all(adj, limit=200):
    vs = list(adj); out = []; col = {}
    def bt(i):
        if len(out) >= limit: return
        if i == len(vs):
            if is_odd_colouring(adj, col): out.append(dict(col))
            return
        v = vs[i]
        for c in range(3):
            if all(col.get(u) != c for u in adj[v]):
                col[v] = c; bt(i + 1); del col[v]
    bt(0); return out

found = 0; seen = set()
for N in range(6, 19):
    for S in ((1, 2), (1, 3), (1, 4), (2, 3)):
        adj = circulant(N, S)
        if any(len(adj[v]) != 4 for v in adj): continue
        key = frozenset(frozenset((u, v)) for u in adj for v in adj[u])
        if key in seen: continue
        seen.add(key)
        for col in odd3_all(adj):
            sizes = [list(col.values()).count(c) for c in range(3)]
            assert all(s % 2 == 0 for s in sizes), ("odd class size", N, S, sizes)
            found += 1
assert found > 0

# 4. -O refusal of every program
progs = ["common.py", "check.py", "geometry.py", "small.py", "stress.py"]
for p in progs:
    r = subprocess.run([sys.executable, "-O", p], capture_output=True, text=True)
    assert r.returncode != 0 and "Verification requires assertions" in (r.stdout + r.stderr), p
print(f"STRESS OK: criterion route agrees for t = 1..{route2}; {killed} mutations rejected; "
      f"Proposition 3 holds for all {found} odd 3-colourings found on {len(seen)} distinct labelled 4-regular circulant graphs; "
      f"{len(progs)} -O refusals")
