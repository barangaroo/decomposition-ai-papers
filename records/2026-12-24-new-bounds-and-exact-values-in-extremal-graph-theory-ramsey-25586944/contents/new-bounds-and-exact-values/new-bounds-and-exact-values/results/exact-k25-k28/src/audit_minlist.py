# Print a minimal list of leaves whose independent re-check (audit.py proofs with AUDIT_LIST=...) completes the
# case tree: for every required group not yet covered by leaves with status OK in logs/audit_proofs.txt, pick the
# alternative that is fully recorded as verified at solve time (split leaves expanded into their branches) and has
# the fewest leaves not yet re-checked. Only chooses WHAT to re-check; `audit.py tree` remains the coverage verdict.
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit
R = audit.records(); ok = {}
p = os.path.join(audit.LOG, 'audit_proofs.txt')
if os.path.exists(p):
    for l in open(p):
        d = json.loads(l)
        if d['status'] == 'OK': ok[d['name']] = True
def expand(nm, have):
    """leaves needed to establish nm, or None if not establishable from `have`"""
    if have.get(nm): return [nm]
    if nm in audit.SPLITS and audit.split_covers(audit.SPLITS[nm]):
        out = []
        for j in range(len(audit.SPLITS[nm])):
            e = expand('%s_s%d' % (nm, j), have)
            if e is None: return None
            out += e
        return out
    return None
want = []; unres = []
for desc, alts in audit.required_leaves():
    if any(all(audit.leaf_ok(nm, ok) for nm in alt) for alt in alts): continue
    best = None
    for alt in alts:
        leaves = []
        for nm in alt:
            e = expand(nm, ok) or expand(nm, {**{k: True for k in R}, **ok})
            if e is None: leaves = None; break
            leaves += e
        if leaves is None: continue
        new = [x for x in leaves if not ok.get(x)]
        if best is None or len(new) < len(best): best = new
    if best is None: unres.append(desc)
    else: want += best
seen = set(); out = [x for x in want if not (x in seen or seen.add(x))]
for x in out: print(x)
print('# %d leaves to re-check; groups not establishable from solve logs: %d %s' % (len(out), len(unres), unres[:10]), file=sys.stderr)
