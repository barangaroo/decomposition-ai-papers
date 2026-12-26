"""Bounds that a proof may cite: rows verified by cake_lpr, or ONE elementary step from one.

Verified rows are read from the round-1/2 ledgers of bipartite-girth10-rect, from this thread's
certified.csv and bounds.csv, and from external.csv (rows of other threads whose CNF sha256 was
regenerated here).  Nothing is ever read from exact_table.csv."""
import csv
import os

HERE = os.path.dirname(os.path.abspath(__file__))
R10 = os.path.join(HERE, "..", "..", "results", "bipartite-girth10-rect")
OLD = [("certified_upper.csv", os.path.join(R10, "certified_upper.csv")),
       ("aux_certified.csv", os.path.join(R10, "certify", "aux_certified.csv"))]
NEW = [(f, os.path.join(HERE, f)) for f in ("certified.csv", "bounds.csv", "external.csv")]


def verified(exclude=()):
    d = {}
    for name, p in OLD + NEW:
        if not os.path.exists(p):
            continue
        with open(p) as f:
            for r in csv.DictReader(f):
                if (r.get("cake_lpr_verdict") or r.get("verdict")).strip() != "s VERIFIED UNSAT":
                    continue
                k = (int(r["m"]), int(r["n"]))
                k = (min(k), max(k))
                u = int(r["ub"] if r.get("ub") else r["ex"])
                if k not in exclude and (k not in d or u < d[k][0]):
                    d[k] = (u, name)
    return d


class Ledger:
    def __init__(self, exclude=(), below=None):
        """below=N keeps only cells with m+n < N (used to forbid circular citations)."""
        self.v = {k: u for k, u in verified(exclude).items() if below is None or sum(k) < below}
        self.why = {}

    def U(self, a, b):
        a, b = min(a, b), max(a, b)
        if a <= 0:
            c = [(0, "empty side")]
        elif a == 1:
            c = [(b, "trivial: one row")]
        elif a == 2:
            c = [(b + 1, "trivial: two rows share at most one column")]
        else:
            c = [(a * b, "trivial: complete bipartite")]
            if (a, b) in self.v:
                u, f = self.v[a, b]
                c.append((u, "verified:%s" % f))
            for s, nb in ((b, (a, b - 1)), (a, (a - 1, b))):  # delete a minimum-degree vertex
                nb = (min(nb), max(nb))
                if nb in self.v:
                    u, f = self.v[nb]
                    e = u
                    while (e + 1) - (e + 1) // s <= u:
                        e += 1
                    c.append((e, "mindeg-deletion:ex(%d;%d)<=%d:%s" % (nb + (u, f))))
            for nb in ((a, b + 1), (a + 1, b)):  # add an isolated vertex
                nb = (min(nb), max(nb))
                if nb in self.v:
                    u, f = self.v[nb]
                    c.append((u, "monotone:ex(%d;%d)<=%d:%s" % (nb + (u, f))))
        best = min(c, key=lambda t: t[0])
        self.why[a, b] = best
        return best[0]
