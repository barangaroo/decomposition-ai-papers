#!/usr/bin/env python3
"""Independent verification of exact_table.csv (ex(m,n;{C4,C6,C8})).

Written from scratch; uses no repository or scratchpad checker code.

Usage:
  python3 -I -B independent_check.py TABLE_CSV PAGE_HTML TARBALL [OTHER_TARBALL]

TABLE_CSV      exact_table.csv (cert paths are resolved relative to its directory)
PAGE_HTML      freshly downloaded https://users.cecs.anu.edu.au/~bdm/data/extremal.html
TARBALL        freshly downloaded .../extremal/b468_all.tar.gz
OTHER_TARBALL  optional earlier copy to compare byte-for-byte

Read-only: the tarball is read in memory; nothing is written to disk.
"""
import csv
import hashlib
import html
import os
import re
import sys
import tarfile
from collections import deque


# ---------------------------------------------------------------- decoders
def _read_n(data, pos):
    """Decode the N(n) size field used by graph6/sparse6."""
    c = data[pos] - 63
    if c < 63:
        return c, pos + 1
    if data[pos + 1] - 63 < 63:  # 18-bit form: 126 then 3 bytes
        n = 0
        for i in range(1, 4):
            n = (n << 6) | (data[pos + i] - 63)
        return n, pos + 4
    n = 0  # 36-bit form: 126 126 then 6 bytes
    for i in range(2, 8):
        n = (n << 6) | (data[pos + i] - 63)
    return n, pos + 8


def _bits(data, pos):
    for ch in data[pos:]:
        v = ch - 63
        if not 0 <= v < 64:
            raise ValueError("bad character %r" % chr(ch))
        for s in range(5, -1, -1):
            yield (v >> s) & 1


def decode_graph6(line):
    data = line.strip().encode()
    if data.startswith(b">>graph6<<"):
        data = data[10:]
    n, pos = _read_n(data, 0)
    need = n * (n - 1) // 2
    if len(data) - pos != (need + 5) // 6:
        raise ValueError("graph6 length mismatch")
    edges = []
    it = _bits(data, pos)
    for j in range(1, n):
        for i in range(j):
            if next(it):
                edges.append((i, j))
    for b in it:  # padding must be zero
        if b:
            raise ValueError("nonzero graph6 padding")
    return n, edges


def decode_sparse6(line):
    data = line.strip().encode()
    if data.startswith(b">>sparse6<<"):
        data = data[11:]
    if data[:1] != b":":
        raise ValueError("not sparse6")
    n, pos = _read_n(data, 1)
    k = 0
    while (1 << k) < n:  # number of bits needed to write n-1
        k += 1
    bits = list(_bits(data, pos))
    edges = []
    v = 0
    p = 0
    while p + 1 + k <= len(bits):
        b = bits[p]
        x = 0
        for t in range(k):
            x = (x << 1) | bits[p + 1 + t]
        p += 1 + k
        if b:
            v += 1
        if v >= n:
            break
        if x > v:
            v = x
        else:
            edges.append((x, v))
    return n, edges


# ---------------------------------------------------------------- graph tools
def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    seen = set()
    for a, b in edges:
        if a == b:
            raise ValueError("loop")
        if not (0 <= a < n and 0 <= b < n):
            raise ValueError("vertex out of range")
        key = (min(a, b), max(a, b))
        if key in seen:
            raise ValueError("multi-edge")
        seen.add(key)
        adj[a].append(b)
        adj[b].append(a)
    return adj


def has_short_cycle(adj, maxlen=9):
    """True iff the graph has a cycle of length <= maxlen (BFS from every vertex).

    From root s, a non-tree edge (u,w) closes a closed walk of length
    d(u)+d(w)+1 containing a cycle no longer than that; the minimum over all
    roots equals the girth. Only depths <= maxlen//2 matter.
    """
    n = len(adj)
    lim = maxlen // 2
    for s in range(n):
        dist = {s: 0}
        par = {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if du > lim:
                break
            for w in adj[u]:
                if w == par[u]:
                    continue
                if w in dist:
                    if du + dist[w] + 1 <= maxlen:
                        return True
                else:
                    dist[w] = du + 1
                    par[w] = u
                    q.append(w)
    return False


def two_colour_components(adj):
    """Return list of (size_colour0, size_colour1) per component, or None if not bipartite."""
    n = len(adj)
    col = [-1] * n
    comps = []
    for s in range(n):
        if col[s] != -1:
            continue
        col[s] = 0
        cnt = [1, 0]
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if col[w] == -1:
                    col[w] = 1 - col[u]
                    cnt[col[w]] += 1
                    q.append(w)
                elif col[w] == col[u]:
                    return None
        comps.append(tuple(cnt))
    return comps


def side_sizes(comps, n):
    """All unordered side-size pairs (m,n-m), m<=n-m, over every flip of every component."""
    reach = {0}
    for a, b in comps:
        reach = {r + a for r in reach} | {r + b for r in reach}
    return {(min(r, n - r), max(r, n - r)) for r in reach}


def side_sizes_bruteforce(comps, n):
    k = len(comps)
    out = set()
    for mask in range(1 << k):
        r = sum(comps[i][(mask >> i) & 1] for i in range(k))
        out.add((min(r, n - r), max(r, n - r)))
    return out


# ---------------------------------------------------------------- page parsing
def parse_b468_page(path):
    raw = open(path, encoding="latin-1").read()
    start = raw.find("<!-- B468 -->")
    if start < 0:
        raise SystemExit("B468 section not found in page")
    end = raw.find("<!--", start + 5)
    sec = raw[start:end if end > 0 else len(raw)]
    heading = re.sub(r"<[^>]+>", "", sec.split("</h2>")[0])
    desc = re.search(r"<p>(.*?)<a", sec, re.S).group(1).strip()
    entries = {}
    for tbl in re.findall(r"<table>(.*?)</table>", sec, re.S):
        cells = re.findall(r"<td>(.*?)</td>", tbl, re.S)
        if len(cells) != 3 or "<i>" in cells[0]:
            continue
        nv = int(html.unescape(cells[0]).strip())
        ne_txt = html.unescape(cells[1]).strip()
        m = re.search(r'href="([^"]+)">(.*?)</a>', cells[2])
        href = m.group(1)
        ng_txt = html.unescape(m.group(2)).strip()
        entries[nv] = dict(
            ne=int(ne_txt.lstrip("≥")),
            ne_ge=ne_txt.startswith("≥"),
            ng=int(ng_txt.lstrip("≥")),
            ng_ge=ng_txt.startswith("≥"),
            file=os.path.basename(href),
        )
    return html.unescape(heading).strip(), re.sub(r"\s+", " ", desc), entries


def page_legend(path):
    raw = open(path, encoding="latin-1").read()
    a = raw.find("The meanings of the table entries")
    b = raw.find("would like to know of any exceptions")
    txt = re.sub(r"<[^>]+>", "", raw[a:b + 40])
    return re.sub(r"\s+", " ", html.unescape(txt)).strip()


# ---------------------------------------------------------------- main
def main():
    table_csv, page_html, tarball = sys.argv[1:4]
    other = sys.argv[4] if len(sys.argv) > 4 else None
    base = os.path.dirname(os.path.abspath(table_csv))
    out = []
    P = out.append
    fails = []

    # --- tarball comparison
    blob = open(tarball, "rb").read()
    P("== Task 2: tarball")
    P("fresh  %s sha256=%s bytes=%d" % (tarball, hashlib.sha256(blob).hexdigest(), len(blob)))
    if other:
        ob = open(other, "rb").read()
        P("other  %s sha256=%s bytes=%d" % (other, hashlib.sha256(ob).hexdigest(), len(ob)))
        same = ob == blob
        P("byte-identical: %s" % same)
        if not same:
            fails.append("tarball differs from earlier copy")

    # --- page
    heading, desc, page = parse_b468_page(page_html)
    P("")
    P("== Page (B468 section)")
    P("heading: %s" % heading)
    P("description: %s" % desc)
    P("legend: %s" % page_legend(page_html))
    P("page lists N = %d..%d" % (min(page), max(page)))

    # --- load listed graphs
    import io
    tf = tarfile.open(fileobj=io.BytesIO(blob), mode="r:gz")
    members = {os.path.basename(m.name): m for m in tf.getmembers() if m.isfile()}
    for nv, e in sorted(page.items()):
        if e["file"] not in members:
            fails.append("page file %s missing from tarball" % e["file"])
    if set(members) != {e["file"] for e in page.values()}:
        fails.append("tarball file set != page file set")

    rows = list(csv.DictReader(open(table_csv)))
    used_N = sorted({int(r["m"]) + int(r["n"]) for r in rows})
    listed = {}  # N -> dict(E, complete, sides=set, count)
    P("")
    P("== Task 3: listed graphs for each N used (sparse6 decoded from scratch)")
    P("N  E(N) ne_exact marker   ng_page ng_file  all_ok  achievable (m,n) with m>=3")
    for N in used_N:
        e = page[N]
        fn = e["file"]
        marker = "maybe" if ".maybe." in fn else ("some" if ".some." in fn else "none")
        mfn = re.match(r"b468_n(\d+)e(\d+)(\.some|\.maybe)?\.s6$", fn)
        if int(mfn.group(1)) != N or int(mfn.group(2)) != e["ne"]:
            fails.append("N=%d filename %s disagrees with page" % (N, fn))
        # marker must agree with the >= signs, as the legend says
        exp_marker = "maybe" if e["ne_ge"] else ("some" if e["ng_ge"] else "none")
        if marker != exp_marker:
            fails.append("N=%d marker %s vs page signs %s" % (N, marker, exp_marker))
        lines = [l for l in tf.extractfile(members[fn]).read().decode().splitlines() if l.strip()]
        sides = set()
        ok = True
        for ln in lines:
            n, edges = decode_sparse6(ln)
            adj = adjacency(n, edges)
            comps = two_colour_components(adj)
            if n != N or len(edges) != e["ne"] or comps is None or has_short_cycle(adj):
                ok = False
                continue
            s = side_sizes(comps, n)
            if len(comps) <= 16 and s != side_sizes_bruteforce(comps, n):
                fails.append("N=%d DP/bruteforce bipartition mismatch" % N)
            sides |= s
        if not ok:
            fails.append("N=%d some listed graph fails n/edges/bipartite/girth" % N)
        if len(lines) != e["ng"]:
            fails.append("N=%d file has %d graphs, page says %s%d" % (N, len(lines), "≥" if e["ng_ge"] else "", e["ng"]))
        listed[N] = dict(E=e["ne"], E_exact=not e["ne_ge"], complete=(marker == "none"),
                         marker=marker, sides=sides)
        shown = sorted(p for p in sides if p[0] >= 3)
        P("%-2d %-4d %-8s %-8s %-7d %-7d  %-6s  %s" % (N, e["ne"], not e["ne_ge"], marker, e["ng"],
                                                     len(lines), ok, " ".join("(%d,%d)" % p for p in shown)))

    # --- rows
    P("")
    P("== Tasks 1 & 3: per-row checks")
    P("m  n  ex  | cert: N edges between girth | E(N) case  | verdict")
    npass = 0
    seen_pairs = set()
    case_count = {"a": 0, "b": 0}
    for r in rows:
        m, n, ex = int(r["m"]), int(r["n"]), int(r["ex"])
        N = m + n
        probs = []
        if not (3 <= m <= n and 17 <= N <= 62):
            probs.append("out of range")
        if (m, n) in seen_pairs:
            probs.append("duplicate row")
        seen_pairs.add((m, n))
        # lower bound: certificate
        cpath = os.path.join(base, r["cert"])
        cline = open(cpath).read().split("\n")[0]
        cn, cedges = decode_graph6(cline)
        cadj = adjacency(cn, cedges)
        between = all((a < m) != (b < m) for a, b in cedges)
        girth_ok = not has_short_cycle(cadj)
        if cn != N:
            probs.append("cert has %d vertices" % cn)
        if len(cedges) != ex:
            probs.append("cert has %d edges" % len(cedges))
        if not between:
            probs.append("cert edge inside a side")
        if not girth_ok:
            probs.append("cert has cycle of length <= 9")
        # upper bound
        L = listed[N]
        if not L["E_exact"]:
            probs.append("E(N) not exact on page")
        if (m, n) in L["sides"]:
            case = "a"
            if ex != L["E"]:
                probs.append("case (a) but ex != E(N)")
        else:
            case = "b"
            if not L["complete"]:
                probs.append("case (b) needs complete list but file is '%s'" % L["marker"])
            if ex != L["E"] - 1:
                probs.append("case (b) but ex != E(N)-1")
        claimed = "a" if "listed graph" in r["upper_bound_from"] else (
            "b" if "complete list" in r["upper_bound_from"] else "?")
        if claimed != case:
            probs.append("CSV claims case %s, found %s" % (claimed, case))
        case_count[case] += 1
        verdict = "PASS" if not probs else "FAIL: " + "; ".join(probs)
        if not probs:
            npass += 1
        else:
            fails.append("row (%d,%d): %s" % (m, n, "; ".join(probs)))
        P("%-2d %-2d %-3d | %-2d %-3d %-5s %-5s | %-3d (%s)%s | %s" % (
            m, n, ex, cn, len(cedges), between, girth_ok, L["E"], case,
            "" if L["complete"] else "[" + L["marker"] + "]", verdict))

    # --- coverage of the stated range
    allpairs = {(a, N - a) for N in range(17, 63) for a in range(3, N // 2 + 1)}
    missing = sorted(allpairs - seen_pairs)
    P("")
    P("== Summary")
    P("rows: %d   PASS: %d   FAIL: %d   case(a): %d   case(b): %d" % (
        len(rows), npass, len(rows) - npass, case_count["a"], case_count["b"]))
    P("pairs with 3<=m<=n, 17<=m+n<=62: %d; in table: %d; missing: %d" % (
        len(allpairs), len(seen_pairs & allpairs), len(missing)))
    P("missing pairs: " + " ".join("(%d,%d)" % p for p in missing))
    P("global problems: %d" % len(fails))
    for f in fails:
        P("  - " + f)
    print("\n".join(out))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
