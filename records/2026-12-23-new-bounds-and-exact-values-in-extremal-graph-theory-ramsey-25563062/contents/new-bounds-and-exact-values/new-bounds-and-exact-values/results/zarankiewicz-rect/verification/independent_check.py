#!/usr/bin/env python3
"""Independent referee check of exact_table.csv (z(m,n;2,2)).

Written from scratch: own graph6 / sparse6 decoders, own checks.
Usage:
  python3 -I -B independent_check.py TABLE_CSV B4_DIR [EXTREMAL_HTML [TARBALL ...]]
B4_DIR holds the extracted Afzaly-McKay b4_*.s6 files.
EXTREMAL_HTML (optional) is a saved copy of the extremal.html page, used to
cross-check the published ng counts against the number of graphs per file.
"""
import csv, math, os, re, sys, html as htmlmod
from itertools import combinations

# ---------------- encoding helpers ----------------
def _read_n(data, pos):
    """graph6/sparse6 N(n) field. Returns (n, new_pos)."""
    b = data[pos] - 63
    if b < 63:
        return b, pos + 1
    if data[pos + 1] - 63 < 63:
        v = 0
        for c in data[pos + 1:pos + 4]:
            v = (v << 6) | (c - 63)
        return v, pos + 4
    v = 0
    for c in data[pos + 2:pos + 8]:
        v = (v << 6) | (c - 63)
    return v, pos + 8

def _bits(data):
    for c in data:
        x = c - 63
        if not 0 <= x < 64:
            raise ValueError("byte out of range: %r" % c)
        for s in range(5, -1, -1):
            yield (x >> s) & 1

def decode_graph6(line):
    data = line.strip().encode()
    if data.startswith(b">>graph6<<"):
        data = data[10:]
    n, pos = _read_n(data, 0)
    body = data[pos:]
    need = n * (n - 1) // 2
    if len(body) != (need + 5) // 6:
        raise ValueError("graph6 length mismatch: n=%d body=%d need=%d" % (n, len(body), (need + 5) // 6))
    bits = list(_bits(body))
    if any(bits[need:]):
        raise ValueError("nonzero graph6 padding")
    edges = []
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges

def decode_sparse6(line):
    data = line.strip().encode()
    if data.startswith(b">>sparse6<<"):
        data = data[11:]
    if data[:1] != b":":
        raise ValueError("not sparse6 (incremental ';' not supported)")
    n, pos = _read_n(data, 1)
    k = 0
    while (1 << k) < n:
        k += 1
    bits = list(_bits(data[pos:]))
    edges = []
    v = 0
    i = 0
    while i + 1 + k <= len(bits):
        b = bits[i]
        x = 0
        for t in range(k):
            x = (x << 1) | bits[i + 1 + t]
        i += 1 + k
        if b:
            v += 1
        if v >= n:
            break
        if x > v:
            v = x
        elif x < n:
            edges.append((x, v))
    return n, edges

# ---------------- graph helpers ----------------
def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        if a == b:
            raise ValueError("loop at %d" % a)
        if b in adj[a]:
            raise ValueError("multi-edge %d-%d" % (a, b))
        adj[a].add(b); adj[b].add(a)
    return adj

def has_c4(adj):
    n = len(adj)
    for u, w in combinations(range(n), 2):
        if len(adj[u] & adj[w]) >= 2:
            return True
    return False

def bipartition_components(adj):
    """List of (sizeA, sizeB) per connected component, or None if not bipartite."""
    n = len(adj)
    col = [-1] * n
    comps = []
    for s in range(n):
        if col[s] != -1:
            continue
        col[s] = 0
        cnt = [1, 0]
        stack = [s]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if col[w] == -1:
                    col[w] = 1 - col[u]; cnt[col[w]] += 1; stack.append(w)
                elif col[w] == col[u]:
                    return None
        comps.append(tuple(cnt))
    return comps

def side_sizes(comps):
    """All achievable sizes of 'side A' over all independent flips of components."""
    reach = {0}
    for a, b in comps:
        reach = {r + a for r in reach} | {r + b for r in reach}
    return reach

def reiman_bound(m, n):
    # z(m,n;2,2) <= floor((n + sqrt(n^2 + 4 n m (m-1)))/2)  (Reiman 1958); applies with roles either way
    def f(a, b):
        return (b + math.isqrt(b * b + 4 * b * a * (a - 1)) + 1) // 2 + 1  # generous integer upper envelope
    def exact(a, b):
        # largest integer e with e <= (b + sqrt(b^2+4ab(a-1)))/2  <=> (2e-b)^2 <= b^2+4ab(a-1) or 2e<=b
        e = f(a, b)
        while not (2 * e - b <= 0 or (2 * e - b) ** 2 <= b * b + 4 * b * a * (a - 1)):
            e -= 1
        return e
    return min(exact(m, n), exact(n, m))

# ---------------- main ----------------
def main():
    table_csv, b4dir = sys.argv[1], sys.argv[2]
    page = sys.argv[3] if len(sys.argv) > 3 else None
    tarballs = sys.argv[4:]
    base = os.path.dirname(os.path.abspath(table_csv))
    out = []
    P = out.append
    nfail = 0
    def fail(msg):
        nonlocal nfail
        nfail += 1
        P("FAIL " + msg)

    # ---- tarball identity (fresh download vs. local copy) ----
    if tarballs:
        import hashlib
        digests = []
        for tb in tarballs:
            h = hashlib.sha256(open(tb, "rb").read()).hexdigest()
            digests.append(h)
            P("sha256 %s  %s (%d bytes)" % (h, tb, os.path.getsize(tb)))
        if len(set(digests)) != 1:
            fail("tarballs differ")
        else:
            P("tarballs identical: yes")

    # ---- load b4 data ----
    files = {}
    for fn in os.listdir(b4dir):
        m = re.fullmatch(r"b4_n(\d+)e(\d+)(\.(some|maybe))?\.s6", fn)
        if not m:
            continue
        N, E, mark = int(m.group(1)), int(m.group(2)), m.group(4) or ""
        files[N] = (fn, E, mark)
    P("b4 files found: %d (N=%d..%d)" % (len(files), min(files), max(files)))
    b4 = {}
    for N in sorted(files):
        fn, E, mark = files[N]
        gs = []
        with open(os.path.join(b4dir, fn)) as fh:
            for ln in fh:
                if not ln.strip():
                    continue
                n, edges = decode_sparse6(ln)
                adj = adjacency(n, edges)
                if n != N:
                    fail("%s: graph has %d vertices" % (fn, n))
                if len(edges) != E:
                    fail("%s: graph has %d edges, expected %d" % (fn, len(edges), E))
                comps = bipartition_components(adj)
                if comps is None:
                    fail("%s: listed graph not bipartite" % fn); continue
                if has_c4(adj):
                    fail("%s: listed graph contains C4" % fn)
                gs.append((comps, side_sizes(comps)))
        b4[N] = (fn, E, mark, gs)
    P("all listed b4 graphs decoded: correct order, edge count = E(N), bipartite, C4-free (unless FAIL above)")

    # ---- cross-check against page ----
    if page:
        txt = open(page, encoding="latin1").read()
        s = htmlmod.unescape(re.sub(r"<[^>]+>", " ", txt))
        s = re.sub(r"\s+", " ", s)
        i = s.find("H ={ C odd , C 4 }")
        j = s.find("H ={ C odd , C 4 , C 6 }")
        sec = s[i:j]
        sec = sec[sec.find("nv ne ng") + 8:]
        toks = sec.split()
        rows = [toks[t:t + 3] for t in range(0, len(toks) - len(toks) % 3, 3)]
        pg = {}
        for nv, ne, ng in rows:
            pg[int(nv)] = (ne, ng)
        bad = 0
        for N, (fn, E, mark, gs) in b4.items():
            ne, ng = pg.get(N, (None, None))
            want_mark = "some" if (ng or "").startswith("\u2265") and not ne.startswith("\u2265") else ("maybe" if (ne or "").startswith("\u2265") else "")
            if ne != str(E) or ng.lstrip("\u2265") != str(len(gs)) or want_mark != mark:
                bad += 1
                fail("page vs file N=%d: page ne=%s ng=%s file E=%d count=%d mark=%r" % (N, ne, ng, E, len(gs), mark))
        P("page table (H={Codd,C4}) vs files: %d orders compared, %d mismatches" % (len(b4), bad))

    # ---- rows ----
    rows = list(csv.DictReader(open(table_csv)))
    P("table rows: %d" % len(rows))
    npass = 0
    ncase = {"a": 0, "b": 0}
    newcells = []
    for r in rows:
        m, n, ex = int(r["m"]), int(r["n"]), int(r["ex"])
        tag = "z(%d,%d)=%d" % (m, n, ex)
        errs = []
        # certificate
        try:
            with open(os.path.join(base, r["cert"])) as fh:
                lines = [l for l in fh if l.strip()]
            if len(lines) != 1:
                errs.append("cert has %d graphs" % len(lines))
            nv, edges = decode_graph6(lines[0])
            adj = adjacency(nv, edges)
            if nv != m + n:
                errs.append("cert has %d vertices, want %d" % (nv, m + n))
            if len(edges) != ex:
                errs.append("cert has %d ones, want %d" % (len(edges), ex))
            cross = all((a < m) != (b < m) for a, b in edges)
            if not cross:
                errs.append("cert has edge not between rows and columns")
            rowsets = [frozenset(c for c in adj[i] if c >= m) for i in range(m)]
            for i, j in combinations(range(m), 2):
                if len(rowsets[i] & rowsets[j]) >= 2:
                    errs.append("rows %d,%d share columns %s" % (i, j, sorted(rowsets[i] & rowsets[j])[:2]))
                    break
            # independent re-check through the column view too
            colsets = [frozenset(adj[c]) for c in range(m, m + n)]
            for i, j in combinations(range(n), 2):
                if len(colsets[i] & colsets[j]) >= 2:
                    errs.append("cols share two rows"); break
        except Exception as e:  # noqa
            errs.append("cert decode error: %s" % e)
        # upper bound
        N = m + n
        if N not in b4:
            errs.append("no b4 file for N=%d" % N)
            case = "?"
        else:
            fn, E, mark, gs = b4[N]
            hit = sum(1 for comps, ss in gs if m in ss)
            if hit:
                case = "a"
                if ex != E:
                    errs.append("listed (m,n) graph exists with E=%d but ex=%d" % (E, ex))
            else:
                case = "b"
                if mark:
                    errs.append("case (b) but file %s is marked %r" % (fn, mark))
                if ex != E - 1:
                    errs.append("case (b) needs ex=E-1=%d, got %d" % (E - 1, ex))
            claimed_new = r["new"].strip() == "yes"
            if claimed_new != (case == "b"):
                errs.append("new=%r but computed case %s" % (r["new"], case))
            m_upper = re.search(r"N=(\d+)", r["upper_bound_from"])
            if m_upper and int(m_upper.group(1)) != N:
                errs.append("upper_bound_from cites N=%s" % m_upper.group(1))
            m_e = re.search(r"E(?:\(N\))?=(\d+)", r["upper_bound_from"])
            if m_e and int(m_e.group(1)) != E:
                errs.append("upper_bound_from cites E=%s, file E=%d" % (m_e.group(1), E))
        rb = reiman_bound(m, n)
        if ex > rb:
            errs.append("exceeds Reiman bound %d" % rb)
        detail = ""
        if N in b4:
            fn, E, mark, gs = b4[N]
            allsides = sorted({min(a, N - a) for c, ss in gs for a in ss})
            detail = "N=%d file=%s E=%d mark=%s graphs=%d with-(m,n)-side=%d case=%s Reiman<=%d smaller-sides-realised=%s" % (
                N, fn, E, mark or "none", len(gs), sum(1 for c, ss in gs if m in ss), case, rb,
                ",".join(map(str, allsides)))
        if errs:
            for e in errs:
                fail("%s: %s" % (tag, e))
        else:
            npass += 1
            ncase[case] += 1
            P("PASS %s  %s" % (tag, detail))
        if r["new"].strip() == "yes":
            newcells.append((m, n, ex))
    P("")
    P("rows passed: %d / %d   (case a: %d, case b: %d)" % (npass, len(rows), ncase["a"], ncase["b"]))
    P("new-marked cells: %d  %s" % (len(newcells), " ".join("(%d,%d)=%d" % t for t in newcells)))
    P("total FAIL lines: %d" % nfail)
    print("\n".join(out))
    return 1 if nfail else 0

if __name__ == "__main__":
    sys.exit(main())
