#!/usr/bin/env python3
"""Independent verification of exact_table.csv (ex(m,n;{C4,C6}), bipartite girth >= 8).

Written from scratch; uses no code from the repo or earlier checkers.

Usage:
  python3 -I -B independent_check.py TABLE_CSV TAR_GZ EXTREMAL_HTML [SECOND_TAR_GZ]

TABLE_CSV      .../bipartite-girth8-rect/exact_table.csv (cert paths are relative to its directory)
TAR_GZ         b46_all.tar.gz downloaded from https://users.cecs.anu.edu.au/~bdm/data/extremal/
EXTREMAL_HTML  https://users.cecs.anu.edu.au/~bdm/data/extremal.html (saved copy)
SECOND_TAR_GZ  optional second copy of the archive to compare byte-for-byte

The archive is read in memory (tarfile), never extracted. Output goes to stdout.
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


def _bits_from_chars(s):
    out = []
    for ch in s:
        v = ord(ch) - 63
        if not 0 <= v < 64:
            raise ValueError("bad char %r" % ch)
        for k in range(5, -1, -1):
            out.append((v >> k) & 1)
    return out


def _read_n(s):
    """Return (n, rest) for the graph6/sparse6 size prefix."""
    if ord(s[0]) - 63 < 63:
        return ord(s[0]) - 63, s[1:]
    if ord(s[1]) - 63 < 63:
        b = _bits_from_chars(s[1:4])
        return int("".join(map(str, b)), 2), s[4:]
    b = _bits_from_chars(s[2:8])
    return int("".join(map(str, b)), 2), s[8:]


def decode_graph6(line):
    line = line.strip()
    if line.startswith(">>graph6<<"):
        line = line[10:]
    n, rest = _read_n(line)
    bits = _bits_from_chars(rest)
    need = n * (n - 1) // 2
    if len(bits) < need or len(bits) - need >= 6:
        raise ValueError("graph6 length mismatch")
    if any(bits[need:]):
        raise ValueError("graph6 nonzero padding")
    edges = []
    p = 0
    for j in range(1, n):          # column-major upper triangle: (0,1),(0,2),(1,2),(0,3),...
        for i in range(j):
            if bits[p]:
                edges.append((i, j))
            p += 1
    return n, edges


def decode_sparse6(line):
    line = line.strip()
    if line.startswith(">>sparse6<<"):
        line = line[11:]
    if not line.startswith(":"):
        raise ValueError("not sparse6 (incremental ';' not supported)")
    n, rest = _read_n(line[1:])
    bits = _bits_from_chars(rest)
    k = max(1, (n - 1).bit_length()) if n > 1 else 0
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
    adj = [set() for _ in range(n)]
    for a, b in edges:
        if a == b:
            raise ValueError("loop")
        if b in adj[a]:
            raise ValueError("multi-edge")
        adj[a].add(b)
        adj[b].add(a)
    return adj


def girth(adj):
    """Exact girth by BFS from every vertex; None if acyclic."""
    best = None
    n = len(adj)
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if best is not None and 2 * dist[u] + 1 >= best:
                break
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif w != par[u]:
                    c = dist[u] + dist[w] + 1
                    if best is None or c < best:
                        best = c
    return best


def components_2col(adj):
    """Return list of (size_colour0, size_colour1) per component; None if not bipartite."""
    n = len(adj)
    col = [-1] * n
    comps = []
    for s in range(n):
        if col[s] >= 0:
            continue
        col[s] = 0
        cnt = [1, 0]
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if col[w] < 0:
                    col[w] = 1 - col[u]
                    cnt[col[w]] += 1
                    q.append(w)
                elif col[w] == col[u]:
                    return None
        comps.append(tuple(cnt))
    return comps


def achievable_side_sizes(comps):
    """All sizes of one side over every bipartition (every component flip combination)."""
    sizes = {0}
    for a, b in comps:
        sizes = {s + a for s in sizes} | {s + b for s in sizes}
    return sizes


# ---------------------------------------------------------------- page parsing


def parse_b46_page(text):
    start = text.index("<!-- B46 -->")
    end = text.index("<!--", start + 5)
    sec = text[start:end]
    para = re.search(r"<p>(.*?)</p>", sec, re.S).group(1)
    desc = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", para)).strip()
    entries = {}
    for tb in re.findall(r"<table>(.*?)</table>", sec, re.S):
        cells = re.findall(r"<td>(.*?)</td>", tb, re.S)
        if len(cells) < 2 or "<i>" in cells[0]:
            continue
        nv = int(cells[0])
        ne_raw = html.unescape(cells[1]).strip()
        link = ng_raw = None
        if len(cells) >= 3:
            m = re.search(r'href="([^"]+)">(.*?)</a>', cells[2])
            link = m.group(1)
            ng_raw = html.unescape(m.group(2)).strip()
        entries[nv] = dict(ne_exact=not ne_raw.startswith("\u2265"),
                           ne=int(ne_raw.lstrip("\u2265")),
                           ng_exact=ng_raw is not None and not ng_raw.startswith("\u2265"),
                           ng=int(ng_raw.lstrip("\u2265")) if ng_raw else None,
                           link=link)
    plain = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", "", text)))
    a = plain.index("If neither")
    b = plain.index("any exceptions.", a) + len("any exceptions.")
    legend = plain[a:b]
    return desc, entries, legend


# ---------------------------------------------------------------- main


def main():
    table_csv, tar_path, html_path = sys.argv[1:4]
    second = sys.argv[4] if len(sys.argv) > 4 else None
    base = os.path.dirname(os.path.abspath(table_csv))
    fails = []
    out = print

    def check(cond, msg):
        if not cond:
            fails.append(msg)
            out("  FAIL: " + msg)
        return cond

    # --- archive identity
    h1 = hashlib.sha256(open(tar_path, "rb").read()).hexdigest()
    out("archive %s sha256 %s" % (tar_path, h1))
    if second:
        h2 = hashlib.sha256(open(second, "rb").read()).hexdigest()
        out("second copy %s sha256 %s -> %s" % (second, h2, "IDENTICAL" if h1 == h2 else "DIFFERENT"))
        check(h1 == h2, "archive copies differ")

    # --- page
    text = open(html_path, encoding="utf-8", errors="replace").read()
    desc, page, legend = parse_b46_page(text)
    out("\nPage b46 section description: " + desc)
    out("Page legend (verbatim, tags stripped):\n  " + legend)

    # --- archive contents
    files = {}
    with tarfile.open(tar_path, "r:gz") as tf:
        for mem in tf.getmembers():
            if not mem.isfile():
                continue
            name = os.path.basename(mem.name)
            mm = re.fullmatch(r"b46_n(\d+)e(\d+)(\.(some|maybe))?\.s6", name)
            if not mm:
                out("  (ignoring archive member %s)" % mem.name)
                continue
            N, E, mark = int(mm.group(1)), int(mm.group(2)), mm.group(4) or ""
            data = tf.extractfile(mem).read().decode("ascii")
            files[N] = dict(name=name, E=E, mark=mark, lines=[l for l in data.split("\n") if l.strip()])

    out("\nPer-order b46 data (archive file vs page vs decoded graphs):")
    info = {}
    for N in sorted(files):
        f = files[N]
        sides = []
        ok = True
        for idx, line in enumerate(f["lines"]):
            n, edges = decode_sparse6(line)
            adj = adjacency(n, edges)
            ok &= check(n == N, "N=%d graph %d has %d vertices" % (N, idx, n))
            ok &= check(len(edges) == f["E"], "N=%d graph %d has %d edges, file says %d" % (N, idx, len(edges), f["E"]))
            comps = components_2col(adj)
            ok &= check(comps is not None, "N=%d graph %d not bipartite" % (N, idx))
            g = girth(adj)
            ok &= check(g is None or g >= 8, "N=%d graph %d girth %s" % (N, idx, g))
            S = achievable_side_sizes(comps)
            sides.append((len(comps), S))
        pe = page.get(N)
        check(pe is not None, "N=%d not on page" % N)
        if pe:
            check(pe["link"].endswith(f["name"]), "N=%d page link %s vs file %s" % (N, pe["link"], f["name"]))
            check(pe["ne"] == f["E"], "N=%d page ne %d vs file %d" % (N, pe["ne"], f["E"]))
            # marking consistency with the legend
            exp_mark = "" if (pe["ne_exact"] and pe["ng_exact"]) else ("some" if pe["ne_exact"] else "maybe")
            check(exp_mark == f["mark"], "N=%d page marking %r vs file %r" % (N, exp_mark, f["mark"]))
            check(pe["ng"] == len(f["lines"]), "N=%d page ng %s vs %d graphs" % (N, pe["ng"], len(f["lines"])))
        allm = sorted(set().union(*[S for _, S in sides]))
        ncomp = sorted(set(c for c, _ in sides))
        out("  N=%2d E=%3d mark=%-5s graphs=%4d page(ne%s%d, ng%s%s) components/graph=%s  min-side sizes achievable=%s"
            % (N, f["E"], f["mark"] or "-", len(f["lines"]),
               "=" if pe and pe["ne_exact"] else ">=", pe["ne"] if pe else -1,
               "=" if pe and pe["ng_exact"] else ">=", pe["ng"] if pe else "?",
               ncomp, sorted(x for x in allm if 2 * x <= N)))
        info[N] = dict(E=f["E"], mark=f["mark"], sides=sides)

    # --- table rows
    rows = list(csv.DictReader(open(table_csv)))
    out("\nTable rows: %d" % len(rows))
    seen = set()
    npass = nfail = 0
    case_counts = {"a": 0, "b": 0}
    for r in rows:
        m, n, ex = int(r["m"]), int(r["n"]), int(r["ex"])
        N = m + n
        nf0 = len(fails)
        tag = "(%d,%d)" % (m, n)
        check((m, n) not in seen, tag + " duplicate row")
        seen.add((m, n))
        check(3 <= m <= n and N <= 62, tag + " outside stated domain")
        # lower bound: certificate
        cpath = os.path.join(base, r["cert"])
        lines = [l for l in open(cpath).read().split("\n") if l.strip()]
        check(len(lines) == 1, tag + " cert has %d lines" % len(lines))
        cn, cedges = decode_graph6(lines[0])
        cadj = adjacency(cn, cedges)
        check(cn == N, tag + " cert has %d vertices" % cn)
        check(len(cedges) == ex, tag + " cert has %d edges, claims %d" % (len(cedges), ex))
        check(all((a < m) != (b < m) for a, b in cedges), tag + " cert has an edge inside a side")
        cg = girth(cadj)
        check(cg is None or cg >= 8, tag + " cert girth %s" % cg)
        # upper bound
        fi = info.get(N)
        if not check(fi is not None, tag + " no b46 file for N=%d" % N):
            nfail += 1
            continue
        E, mark = fi["E"], fi["mark"]
        check(mark != "maybe", tag + " N=%d file is 'maybe' (E(N) not proven)" % N)
        hit = [i for i, (_, S) in enumerate(fi["sides"]) if m in S]
        ub_text = r["upper_bound_from"]
        if hit:
            case_counts["a"] += 1
            check(ex == E, tag + " a listed graph has sides (m,n) so ex should be E(N)=%d, table says %d" % (E, ex))
            check(ub_text.startswith("total-order max %d " % E), tag + " table upper-bound text disagrees: " + ub_text)
            check(r["new"] == "read off list", tag + " 'new' column %r for a read-off row" % r["new"])
            how = "case (a): %d/%d listed graphs admit sides (%d,%d), e.g. #%d" % (len(hit), len(fi["sides"]), m, n, hit[0])
        else:
            case_counts["b"] += 1
            check(mark == "", tag + " no listed graph has sides (m,n) but list for N=%d is marked %r (incomplete) -> upper bound E-1 NOT justified" % (N, mark))
            check(ex == E - 1, tag + " case (b) should give ex=E(N)-1=%d, table says %d" % (E - 1, ex))
            check(ub_text.startswith("complete list for N=%d (max %d) has no graph with sides (%d,%d)" % (N, E, m, n)),
                  tag + " table upper-bound text disagrees: " + ub_text)
            check(r["new"] == "yes", tag + " 'new' column %r for a case (b) row" % r["new"])
            how = "case (b): complete list (%d graphs), none admits a side of size %d -> ex<=%d, cert attains %d" % (len(fi["sides"]), m, E - 1, len(cedges))
        ok = len(fails) == nf0
        npass += ok
        nfail += (not ok)
        out("  %-8s N=%2d ex=%3d E(N)=%3d mark=%-5s girth(cert)=%s  %s  -> %s" % (tag, N, ex, E, mark or "-", cg, how, "PASS" if ok else "FAIL"))

    out("\nCase counts by my own classification: (a) read-off %d, (b) complete-list-minus-one %d" % (case_counts["a"], case_counts["b"]))

    # --- coverage: which (m,n) in 3<=m<=n, 17<=N<=62 are absent, and why
    out("\nCoverage of 3<=m<=n, m+n<=62:")
    Ns = sorted(set(int(r["m"]) + int(r["n"]) for r in rows))
    out("  orders present in table: %d..%d" % (Ns[0], Ns[-1]))
    missing = []
    for N in range(6, 63):
        for m in range(3, N // 2 + 1):
            if (m, N - m) not in seen:
                fi = info.get(N)
                why = "no file"
                if fi:
                    hit = any(m in S for _, S in fi["sides"])
                    why = "listed graph has these sides (would be case a)" if hit else (
                        "complete list, no graph with these sides (would be case b, needs cert with E-1)" if fi["mark"] == "" else
                        "list marked %s and no listed graph has these sides (not decidable this way)" % fi["mark"])
                missing.append((N, m, N - m, why))
    by_why = {}
    for N, m, n, why in missing:
        by_why.setdefault(why if N >= 17 else "N<17 (outside table range): " + why, []).append("(%d,%d)" % (m, n))
    for why, lst in by_why.items():
        out("  absent, %s: %d pairs: %s" % (why, len(lst), " ".join(lst)))

    # --- consistency with published general bounds and simple monotonicity
    out("\nConsistency with Neuwirth (2001, arXiv math/0102210) Thm 1: for C4,C6-free bipartite with parts v,w,"
        "\n  (i) e^3-(v+w)e^2+2vwe-v^2w^2 <= 0;  (ii) if v >= floor(w^2/4) then e <= v+floor(w^2/4).")
    tab = {(int(r["m"]), int(r["n"])): int(r["ex"]) for r in rows}
    tight = []
    for (m, n), e in sorted(tab.items()):
        P = e ** 3 - (m + n) * e ** 2 + 2 * m * n * e - m * m * n * n
        check(P <= 0, "(%d,%d) ex=%d violates Neuwirth (i): P=%d" % (m, n, e, P))
        P1 = (e + 1) ** 3 - (m + n) * (e + 1) ** 2 + 2 * m * n * (e + 1) - m * m * n * n
        if P1 <= 0:
            tight.append("(%d,%d)" % (m, n))
        for v, w in ((m, n), (n, m)):
            if v >= (w * w) // 4:
                check(e <= v + (w * w) // 4, "(%d,%d) ex=%d violates Neuwirth (ii)" % (m, n, e))
    out("  all %d rows satisfy (i) and (ii) where applicable; rows where Neuwirth (i) alone would also allow ex+1: %d" % (len(tab), len(tight)))
    out("\nMonotonicity sanity (ex(m,n) < ex(m,n+1) <= ex(m,n)+m, and same in m) among rows present:")
    nmono = 0
    for (m, n), e in tab.items():
        for (a, b) in ((m, n + 1), (m + 1, n)):
            key = (min(a, b), max(a, b))
            if key in tab:
                nmono += 1
                grow = m if (a, b) == (m, n + 1) else n
                check(e < tab[key] <= e + grow, "monotonicity (%d,%d)=%d vs %s=%d" % (m, n, e, key, tab[key]))
    out("  %d adjacent pairs checked" % nmono)

    out("\nSUMMARY: rows %d, PASS %d, FAIL %d, total failed checks %d" % (len(rows), npass, nfail, len(fails)))
    for f in fails:
        out("  " + f)
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
