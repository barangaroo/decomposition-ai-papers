#!/usr/bin/env python3
"""Check cond/m_n.json with g10-theory's referee_check.py (current head) and rerun every stored refutation.
check_cond.py THEORYDIR OUTDIR m n    (THEORYDIR/enc compiled; OUTDIR = scratch)
referee_check wants one file per assumed cell.  OUTDIR gets STUBS {ex, complete, assumed: true} for every table cell with
smaller m+n that is not in the old ledgers, except the dropped ones.  So a pass means: IF the assumed values hold, THEN ex(m,n) <= ex."""
import json, os, sys
D, O, m, n = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
os.makedirs(O, exist_ok=True); os.environ.setdefault("REFWORK", O + "/work"); sys.path.insert(0, D)
import local, referee_check as R  # noqa: E402
DROP = {(25, 27), (26, 26), (26, 27), (27, 28)}
T = {k: v[0] for k, v in R.table().items()}; led = R.ledger()
P = sorted(k for k in T if sum(k) < m + n and k not in led and k not in DROP)
for a, b in P: json.dump(dict(m=a, n=b, ex=T[a, b], complete=True, assumed=True), open("%s/%d_%d.json" % (O, a, b), "w"))
j = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cond", "%d_%d.json" % (m, n))))
rec = {(a, b): v for a, b, v, _ in j["assumes"]}
j["prior"] = [list(k) for k in P]; j["complete"] = True
p = "%s/%d_%d.json" % (O, m, n); json.dump(j, open(p, "w"))
jj, U, _ = R.load(p)
assert all(U[k] == v for k, v in rec.items()), "bounds differ from the recorded 'assumes'"
print("all", len(rec), "recorded bounds agree with referee_check's own U")
R.check_cell(p); R.check_sha(p)
jj, U, _ = R.load(p); ok = same = k = 0
for (_, _, V), L, x in R.replay_specs(jj, U, local):
    q = local.certify(V.spec(x["config"], L), 600, O, "r", 1500); k += 1
    ok += q["verdict"] == "s VERIFIED UNSAT" and q["rc"] == 20 and q["cnf_sha"] == x["cnf_sha"]; same += q["proof_sha"] == x["proof_sha"]
print("(%d,%d): %d refutations rerun, %d verified with the same CNF, %d with the identical proof" % (m, n, k, ok, same))
sys.exit(ok != k)
