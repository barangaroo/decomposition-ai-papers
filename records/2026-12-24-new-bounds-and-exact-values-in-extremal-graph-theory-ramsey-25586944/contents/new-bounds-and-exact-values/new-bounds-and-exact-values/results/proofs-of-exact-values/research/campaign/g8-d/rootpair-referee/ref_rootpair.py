#!/usr/bin/env python3
"""Referee test of g10-c's rootpair.py.   ref_rootpair.py CAMPAIGN SEED COUNT [MUTANT]      CAMPAIGN: folder that holds g8-m26-29 and g8-m26-29-lp
Real girth-8 graphs with least degree 3, sampled and labelled by the code of the earlier referee of g8-m26-29 (referee/graphs.py: own root choice, own search for the largest labelling), not by g10-c's validate.py.
  1. the graph's case is in case_list for its own degree pair;                       2. the CNF accepts the labelled graph, all entries fixed;
  3. control: a row sequence with the same sum but a smaller tail is refused (a row of the largest degree down by one, a row of the least degree up by one, where the number of rows of the largest degree is thereby exceeded; if the root rows alone exceed it, the case must be missing from the list instead);
  4. control: a column sequence with the same sum but other sizes has no such case.
CASE LIST (for m <= 24): equal to the referee enumeration's conditions filtered with my own reading of the two restrictions.
  5. split on the leaves of the first child column (version 47efe8c): children() equals my own enumeration from the statement; the graph's own counts are among them; the CNF of the graph's node accepts it, another child refuses it;
  6. coverage: with all children verified a case is covered, with any one of them missing (or of a deeper level) it is not.
MUTANT 1-9 breaks rootpair.py in one place; the test must then report failures."""
import collections, os, random, sys, tempfile
camp, seed, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); mut = int(sys.argv[4]) if len(sys.argv) > 4 else 0
A, B = camp + "/g8-m26-29", camp + "/g8-m26-29-lp"; sys.argv = ["graphs.py", str(seed), str(count), "0", A]; sys.path[:0] = [B, A + "/referee"]
import graphs as G, encode_root as er, shapes as sh
from pysat.solvers import Solver
src = open(B + "/rootpair.py").read()
MUT = {1: ("sum(r >= t for r in R) - sum(len(u) + 1 >= t for u in s))", "sum(r >= t for r in R) - sum(len(u) + 1 >= t for u in s) - 1)"),        # one row too few
       2: ("sum(len(u) + 1 >= t for u in s)) if", "sum(len(u) >= t for u in s)) if"),                                                              # root row degree without the root (too weak)
       3: ("for a in range(len(s), m)]", "for a in range(m)]"),                                                                                     # root rows counted twice
       4: ("sum(len(t) + 1 >= d for t in s)", "sum(len(t) + 2 >= d for t in s)"),                                                                   # loses cases
       5: ("Counter([len(s)] + [k for t in s for k in t] + list(q)) == C", "Counter([k for t in s for k in t] + list(q)) == C - Counter([max(C)])"), # wrong column restriction
       6: ("for t in range(4, top + 1):", "for t in range(5, top + 1):"),
       7: ("if 2 <= sum(t) <= max(R) - 1]", "if 3 <= sum(t) <= max(R) - 1]"),                                                                         # sub-cases lost: leaf rows of degree 3
       8: ("p <= j < p + t[i]", "j < t[i]"),                                                                                                          # ones of a later leaf row put on used columns
       9: ("        if z is None: return None\n", "        if z is None: continue\n")}                                                                           # a tail condition missing (too weak)
if mut: a, b = MUT[mut]; assert src.count(a) == 1, (mut, src.count(a)); src = src.replace(a, b)
RP = type(sys)("rootpair_t"); RP.__file__ = B + "/rootpair.py"; exec(compile(src, "rootpair_t", "exec"), RP.__dict__)
rng = random.Random(seed); st = collections.Counter(); bad = collections.Counter(); n_ = 0
def cnf_ok(m, n, e, R, c, lits, split=()):
    f = tempfile.mktemp(".cnf"); RP.write(m, n, e, R, c, f, split)
    cl = [list(map(int, l.split()[:-1])) for l in open(f) if l[0] != "p"]; os.remove(f)
    with Solver("cadical153", bootstrap_with=cl) as s: return s.solve(assumptions=lits)
def own_children(R, s, q, split):
    """counts of the next leaf row of the first child column: per class of equal free columns at most what earlier leaf rows left; degree 3..max R, one of it on the child column"""
    if len(split) == s[0][0] - 1: return None
    sizes = sorted(set(q), reverse=True); room = [q.count(k) - sum(t[i] for t in split) for i, k in enumerate(sizes)]; out = [()]
    for r in room: out = [o + (z,) for o in out for z in range(r + 1)]
    return {o for o in out if 3 <= sum(o) + 1 <= max(R)}
def cover_test(R, c):
    """sets of verified nodes made up here; leaves() must accept exactly the complete ones"""
    nm = RP.name(c); ch = RP.children(R, c, ())
    if not ch or len(ch) < 2: return None
    node = lambda t: nm + (RP.sname(t),); full = {node(t) for t in ch}; v = rng.choice(ch); deep = RP.children(R, c, v); ok = RP.leaves(R, c, full) is not None and RP.leaves(R, c, {node(())}) is not None and RP.leaves(R, c, set()) is None and RP.leaves(R, c, full - {node(v)}) is None
    if deep:
        two = (full - {node(v)}) | {node(t) for t in deep}; ok &= RP.leaves(R, c, two) is not None and RP.leaves(R, c, two - {node(rng.choice(deep))}) is None
    elif deep == []: st["no child left: counted as open"] += 1
    return ok
while n_ < count:
    rows, n = G.sample(rng, rng.random() < .3); m = len(rows)
    if min(m, n) < 13 or m > 26: continue
    cols = [{a for a in range(m) if j in rows[a]} for j in range(n)]; R = sorted(map(len, rows)); C = sorted(map(len, cols))
    if R[0] < 3 or C[0] < 3: continue
    assert G.girth8([set(r) for r in rows], [set(c) for c in cols]); e = sum(R); n_ += 1; st["min(m,n)>=20"] += min(m, n) >= 20; st["R not flat"] += R[-1] - R[0] >= 2; st["C not flat"] += C[-1] - C[0] >= 2
    s, q, ro, co, _ = G.canon(rows, n, rng); lits = [(i * n + j + 1) * (1 if co[j] in rows[ro[i]] else -1) for i in range(m) for j in range(n)]
    if m <= 24:
        full = sh.cases(m, n, e); L = RP.case_list(m, n, e, R, C); mine = []
        for a, b in full:
            size = sorted([len(a), *b, *[k for t in a for k in t]]); deg = sorted((len(t) + 1 for t in a), reverse=True); top = sorted(R, reverse=True)
            if size == C and all(x <= y for x, y in zip(deg, top)): mine.append((a, b))                                   # tails: the i-th largest root row degree is at most the i-th largest of R
        st["lists compared"] += 1; st["cases restricted"] += len(L); st["cases full"] += len(full); bad["list differs"] += set(L) != set(mine); bad["own case missing"] += (s, q) not in L
        D = C[:]; D[0] += 1; D[-1] -= 1; D.sort()
        if D != C and D[0] >= 3: st["column controls"] += 1; bad["column control has the case"] += (s, q) in RP.case_list(m, n, e, R, D)
    bad["CNF refuses the graph"] += not cnf_ok(m, n, e, R, (s, q), lits)
    T = R[:]; T[-1] -= 1; T[0] += 1; T.sort(); d = R[-1]
    if d > 4 and sum(x >= d for x in T) < sum(x >= d for x in R):
        if sum(len(u) + 1 >= d for u in s) > sum(x >= d for x in T):          # the root rows alone are too many: the case list has to exclude this, the CNF counts the other rows only
            st["row controls on root rows"] += 1; bad["row control on root rows has the case"] += (s, q) in RP.case_list(m, n, e, T, C)
        else: st["row controls"] += 1; bad["row control accepted"] += cnf_ok(m, n, e, T, (s, q), lits)
    if R[-1] >= 4 and sum(x >= 4 for x in R) > sum(len(t) + 1 >= 4 for t in s) + 1: T = R[:]; i = T.index(next(x for x in T if x >= 4)); T[i] = 3; st["row controls at 4"] += 1; bad["row control at 4 accepted"] += cnf_ok(m, n, e, T, (s, q), lits)
    free = [co.index(x) for x in co[1 + sum(map(len, s)):]]; sz = [len(cols[co[j]]) for j in free]; split = ()
    while (mine := own_children(R, s, q, split)) is not None:
        th = RP.children(R, (s, q), split); st["split levels"] += 1; assert all(z[:-1] == split for z in th); th = [z[-1] for z in th]; bad["children differ"] += set(th) != mine or len(th) != len(set(th)); a = ro[len(s) + len(split)]
        t = tuple(sum(co[j] in rows[a] for j, k in zip(free, sz) if k == K) for K in sorted(set(sz), reverse=True)); other = [z for z in th if z != t]
        if other: st["wrong child controls"] += 1; bad["wrong child accepts the graph"] += cnf_ok(m, n, e, R, (s, q), lits, split + (rng.choice(other),))
        if t not in th: bad["own child missing"] += 1; break
        split += (t,); bad["CNF of own child refuses the graph"] += not cnf_ok(m, n, e, R, (s, q), lits, split)
    z = cover_test(R, (s, q))
    if z is not None: st["coverage tests"] += 1; bad["coverage wrong"] += not z
print("seed", seed, "mutant", mut, "graphs", n_, dict(st)); print("FAILURES", {k: v for k, v in bad.items() if v}, flush=True)
