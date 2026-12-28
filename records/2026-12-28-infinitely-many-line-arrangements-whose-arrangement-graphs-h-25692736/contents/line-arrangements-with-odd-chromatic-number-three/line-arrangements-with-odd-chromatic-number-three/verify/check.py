"""Theorem 1, finite part. For t = 1..T (default 30, at least 2):
  (a) the wiring word of the doubled regular (6t+3)-gon is a simple arrangement and its graph equals the
      graph read off Lemma 4 (all t up to T_WORD = min(T, 12));
  (b) the colouring of Theorem 1 uses exactly the colours 0, 1, 2 and is an odd colouring of the Lemma 4
      graph (all t up to T), and T(0), X(0,q,0,0), X(0,q,1,0) form a triangle (lower bound 3);
  (c) the class -> (own colour, sorted neighbour colours) map, with classes (k mod 3, a, b, band of d) and
      ('T', k mod 3), is well defined, has exactly 63 classes covering the five bands, and is the same for
      t = 2..T; every class is proper and odd; for t = 1 there are 51 classes (no middle band) and each
      agrees with the same map;
  (d) Table 3 of the paper, typed in below, equals the computed rows for q = 7 (t = 2): vertex colour,
      neighbour labels and their colours; and the table printed in ../paper/*.md (every column: vertex,
      band, colour, neighbours with colours, counts) equals the same computed rows.
run_checks() takes the colour rule, the band function and the tables as arguments, so that stress.py can
feed it corrupted versions and confirm that each is rejected.
Standard library only."""
import sys
from common import doubled_word, graph, label, lemma1_graph, colour, band, is_odd_colouring


# Table 3 of the paper (q = 7, bundle index 0; index -1 stands for m - 1)
TABLE3 = {
    ('T', 0): (2, {('X', 0, 7, 0, 0): 1, ('X', 0, 7, 1, 0): 0}),
    ('X', 0, 1, 0, 0): (2, {('X', 0, 1, 0, 1): 0, ('X', 0, 1, 1, 0): 0, ('X', 0, 2, 0, 1): 0, ('X', -1, 2, 1, 0): 1}),
    ('X', 0, 1, 0, 1): (0, {('X', 0, 1, 0, 0): 2, ('X', 0, 1, 1, 1): 2, ('X', -1, 1, 1, 0): 1, ('X', -1, 2, 1, 1): 2}),
    ('X', 0, 1, 1, 0): (0, {('X', 0, 1, 0, 0): 2, ('X', 0, 1, 1, 1): 2, ('X', 0, 2, 1, 1): 1, ('X', 1, 1, 0, 1): 2}),
    ('X', 0, 1, 1, 1): (2, {('X', 0, 1, 0, 1): 0, ('X', 0, 1, 1, 0): 0, ('X', 1, 1, 1, 1): 1, ('X', -1, 1, 1, 1): 0}),
    ('X', 0, 2, 0, 0): (2, {('X', 0, 2, 0, 1): 0, ('X', 0, 2, 1, 0): 0, ('X', 0, 3, 0, 1): 0, ('X', -1, 3, 1, 0): 1}),
    ('X', 0, 2, 0, 1): (0, {('X', 0, 1, 0, 0): 2, ('X', 0, 2, 0, 0): 2, ('X', 0, 2, 1, 1): 1, ('X', -1, 3, 1, 1): 2}),
    ('X', 0, 2, 1, 0): (0, {('X', 0, 2, 0, 0): 2, ('X', 0, 2, 1, 1): 1, ('X', 0, 3, 1, 1): 1, ('X', 1, 1, 0, 0): 1}),
    ('X', 0, 2, 1, 1): (1, {('X', 0, 1, 1, 0): 0, ('X', 0, 2, 0, 1): 0, ('X', 0, 2, 1, 0): 0, ('X', 1, 1, 0, 1): 2}),
    ('X', 0, 3, 0, 0): (2, {('X', 0, 3, 0, 1): 0, ('X', 0, 3, 1, 0): 0, ('X', 0, 4, 0, 1): 0, ('X', -1, 4, 1, 0): 1}),
    ('X', 0, 3, 0, 1): (0, {('X', 0, 2, 0, 0): 2, ('X', 0, 3, 0, 0): 2, ('X', 0, 3, 1, 1): 1, ('X', -1, 4, 1, 1): 2}),
    ('X', 0, 3, 1, 0): (0, {('X', 0, 3, 0, 0): 2, ('X', 0, 3, 1, 1): 1, ('X', 0, 4, 1, 1): 1, ('X', 1, 2, 0, 0): 1}),
    ('X', 0, 3, 1, 1): (1, {('X', 0, 2, 1, 0): 0, ('X', 0, 3, 0, 1): 0, ('X', 0, 3, 1, 0): 0, ('X', 1, 2, 0, 1): 2}),
    ('X', 0, 6, 0, 0): (2, {('X', 0, 6, 0, 1): 0, ('X', 0, 6, 1, 0): 0, ('X', 0, 7, 0, 1): 0, ('X', -1, 7, 1, 0): 1}),
    ('X', 0, 6, 0, 1): (0, {('X', 0, 5, 0, 0): 2, ('X', 0, 6, 0, 0): 2, ('X', 0, 6, 1, 1): 1, ('X', -1, 7, 1, 1): 2}),
    ('X', 0, 6, 1, 0): (0, {('X', 0, 6, 0, 0): 2, ('X', 0, 6, 1, 1): 1, ('X', 0, 7, 1, 1): 1, ('X', 1, 5, 0, 0): 1}),
    ('X', 0, 6, 1, 1): (1, {('X', 0, 5, 1, 0): 0, ('X', 0, 6, 0, 1): 0, ('X', 0, 6, 1, 0): 0, ('X', 1, 5, 0, 1): 2}),
    ('X', 0, 7, 0, 0): (1, {('T', 0): 2, ('X', 0, 7, 0, 1): 0, ('X', 0, 7, 1, 0): 0}),
    ('X', 0, 7, 0, 1): (0, {('X', 0, 6, 0, 0): 2, ('X', 0, 7, 0, 0): 1, ('X', 0, 7, 1, 1): 1}),
    ('X', 0, 7, 1, 0): (0, {('T', 0): 2, ('X', 0, 7, 0, 0): 1, ('X', 0, 7, 1, 1): 1, ('X', 1, 6, 0, 0): 1}),
    ('X', 0, 7, 1, 1): (1, {('X', 0, 6, 1, 0): 0, ('X', 0, 7, 0, 1): 0, ('X', 0, 7, 1, 0): 0, ('X', 1, 6, 0, 1): 2}),
}
assert len(TABLE3) == 21
TABLE_KEYS = frozenset(TABLE3)


import glob, os, re


CAPTION = "Table: The 21 classes at bundle index $0$ for $q=7$, with the colour of each vertex, its neighbours and their colours (Lemma 5), and the number of neighbours of each colour. Index $-1$ stands for $m-1$."
SEPARATOR = "|:------------|:-----|:------|:--------------------------------------------------|:----------|"


def paper_table3(text=None):
    """Parse Table 3 from the paper's Markdown source in the archive (or from the given text)."""
    if text is None:
        files = glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper", "*.md"))
        assert len(files) == 1, "paper source not found"
        text = open(files[0], encoding="utf-8").read()
    lines = text.split("\n")
    header = "| vertex | band | colour | neighbours (colour) | counts |"
    assert lines.count(header) == 1, "Table 3 header not found exactly once"
    i = lines.index(header) + 1
    sep = lines[i]
    assert sep.startswith("|") and sep.endswith("|") and sep.count("|") == 6, "Table 3 separator row"
    assert all(re.fullmatch(r":?-+:?", f.strip(" \t")) for f in sep[1:-1].split("|")), "Table 3 separator fields"
    rows = {}
    order = []
    i += 1
    while i < len(lines) and lines[i].strip():
        line = lines[i]
        assert line.startswith("| ") and line.endswith(" |") and line.count("|") == 6, ("malformed row", line[:40])
        cells = [c.strip(" \t") for c in line[1:-1].split("|")]
        assert len(cells) == 5 and all(cells), ("row width or empty cell", line[:40])
        assert cells[0] not in rows, ("duplicate printed row", cells[0])
        assert cells[2] in ("0", "1", "2"), ("printed colour", cells[0], cells[2])
        rows[cells[0]] = (cells[1], int(cells[2]), cells[3], cells[4])
        order.append(cells)
        i += 1
    # The whole block must appear verbatim in canonical form: a blank line, the header, the fixed separator,
    # each row with single spaces around its cells, a blank line, then the caption. Any other whitespace
    # (a no-break space, padding, a stray character on the blank lines) is rejected.
    canon = "\n".join([header, SEPARATOR] + ["| " + " | ".join(r) + " |" for r in order])
    assert ("\n\n" + canon + "\n\nTable: ") in text, "Table 3 block is not in canonical form"
    h = lines.index(header)
    assert h > 0 and lines[h - 1] == "", "Table 3 must follow an empty line"
    assert i + 1 < len(lines) and lines[i] == "", "Table 3 must be followed by an empty line"
    assert lines[i + 1] == CAPTION, "Table 3 caption differs from the fixed caption"
    assert i + 2 < len(lines) and lines[i + 2] == "", "Table 3 caption must be followed by an empty line"
    expected = {name(v) for v in TABLE_KEYS}
    assert set(rows) == expected, ("printed Table 3 rows differ from the 21 expected vertices", set(rows) ^ expected)
    return rows


def name(v):
    if v[0] == 'T':
        return "T(%d)" % v[1]
    k = v[1] if v[1] <= 1 else v[1] - 15
    return "X(%s,%d,%d,%d)" % (("\u2212%d" % -k) if k < 0 else str(k), v[2], v[3], v[4])


def classmap(m, colour_fn, band_fn):
    q = (m - 1) // 2; adj = lemma1_graph(m); M = {}
    for v, nb in adj.items():
        cls = ('T', v[1] % 3) if v[0] == 'T' else (v[1] % 3, v[3], v[4], band_fn(v[2], q))
        key = (colour_fn(m, v), tuple(sorted(colour_fn(m, u) for u in nb)))
        assert M.setdefault(cls, key) == key, ("class not well defined", m, cls)
    return M


def band_reference(d, q):
    """The five bands, written out separately from common.band."""
    if d == 1:
        return '1'
    if d == q:
        return 'q'
    if d == 2:
        return '2'
    if d == q - 1:
        return 'q-1'
    assert 3 <= d <= q - 2
    return 'mid'


def run_checks(T=30, colour_fn=colour, band_fn=band, table=TABLE3, printed=None, words=True):
    assert T >= 2, "need T >= 2 (all five bands occur from t = 2 on)"
    for t in range(1, T + 1):
        q = 3 * t + 1
        for d in range(1, q + 1):
            assert band_fn(d, q) == band_reference(d, q), ("band function", d, q)
    T_WORD = min(T, 12)
    if words:
        for t in range(1, T_WORD + 1):
            m = 6 * t + 3; n, w, wire = doubled_word(m)
            cr, adj = graph(n, w)
            labs = [label(m, wire, p) for (p, r) in cr]
            assert len(set(labs)) == len(labs) == n * (n - 1) // 2
            Ew = {frozenset((labs[a], labs[b])) for a in adj for b in adj[a]}
            A = lemma1_graph(m)
            Ea = {frozenset((u, v)) for u in A for v in A[u]}
            assert Ew == Ea, ("word graph differs from Lemma 4 graph", t)
    nv = 0
    for t in range(1, T + 1):
        m = 6 * t + 3; q = (m - 1) // 2; A = lemma1_graph(m)
        assert len(A) == (2 * m) * (2 * m - 1) // 2
        col = {v: colour_fn(m, v) for v in A}
        assert set(col.values()) == {0, 1, 2}, ("palette", t)
        assert is_odd_colouring(A, col), ("colouring fails", t)
        a, b, c = ('T', 0), ('X', 0, q, 0, 0), ('X', 0, q, 1, 0)
        assert b in A[a] and c in A[a] and c in A[b], ("triangle missing", t)
        nv = max(nv, len(A))
    ref = classmap(15, colour_fn, band_fn)
    assert len(ref) == 63, ("class count", len(ref))
    assert sorted({c[3] for c in ref if c[0] != 'T'}) == ['1', '2', 'mid', 'q', 'q-1']
    for t in range(2, T + 1):
        assert classmap(6 * t + 3, colour_fn, band_fn) == ref, ("class map changes", t)
    for cls, (c, nb) in ref.items():
        assert c in (0, 1, 2) and c not in nb, ("class not proper", cls)
        assert any(nb.count(x) % 2 for x in set(nb)), ("class not odd", cls)
    m4 = classmap(9, colour_fn, band_fn)
    assert len(m4) == 51 and 'mid' not in {c[3] for c in m4 if c[0] != 'T'}
    for cls, key in m4.items():
        assert ref[cls] == key, ("t = 1 differs on a band", cls)
    zero = [key for cls, key in m4.items() if cls == ('T', 0) or cls[0] == 0]
    assert len(zero) == 17 and len(set(zero)) == 7, ("t = 1 residue-0 profiles", len(zero), len(set(zero)))
    assert set(table) == TABLE_KEYS, "typed Table 3 must list exactly the 21 vertices"
    A15 = lemma1_graph(15)
    def shown(v):
        return v if v[0] == 'T' or v[1] != 14 else (v[0], -1) + v[2:]
    for v, (cv, nb) in table.items():
        assert colour_fn(15, v) == cv, ("Table 3 colour", v)
        got = {shown(u): colour_fn(15, u) for u in A15[v]}
        assert got == nb, ("Table 3 row differs", v, got)
    printed = paper_table3() if printed is None else printed
    assert set(printed) == {name(v) for v in TABLE_KEYS}, "printed table keys"
    assert all(isinstance(r, tuple) and len(r) == 4 for r in printed.values()), "printed table fields"
    bandname = {'1': '1', '2': '2', 'mid': 'mid', 'q-1': 'q\u22121', 'q': 'q'}
    for v in table:
        nb = sorted(A15[v], key=lambda u: name(u))
        cs = [colour_fn(15, u) for u in A15[v]]
        cnt = ", ".join("%d:%d" % (x, cs.count(x)) for x in sorted(set(cs)))
        bnd = '\u2013' if v[0] == 'T' else bandname[band_fn(v[2], 7)]
        row = printed.get(name(v))
        assert row is not None, ("printed row missing", name(v))
        assert row[0] == bnd and row[1] == colour_fn(15, v), ("printed band/colour", name(v), row[:2])
        expected = ", ".join("%s:%d" % (name(u), colour_fn(15, u)) for u in sorted(A15[v], key=str))
        assert row[2] == expected, ("printed neighbours", name(v), row[2], expected)
        assert row[3] == cnt, ("printed counts", name(v), row[3], cnt)
    return T, T_WORD, nv, len(ref)


if __name__ == "__main__":
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    T, T_WORD, nv, ncls = run_checks(T)
    print(f"CHECK OK: word graph = Lemma 4 graph for t = 1..{T_WORD}; odd 3-colouring for t = 1..{T} "
          f"(up to {nv} vertices); {ncls} classes, the same map for t = 2..{T} and on the bands of t = 1; "
          f"Table 3 (typed and printed) matches all 21 rows")
