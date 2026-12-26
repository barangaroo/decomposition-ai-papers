"""Power test of audit.py: tampered copies of good lines must be rejected.  usage: audit_mut.py FILE"""
import sys, json, copy; sys.dont_write_bytecode = True
import audit
def check(r):
    try:
        U = audit.Only(r); z, n, s = audit.structure(r, U)
        for e in r['profiles']:
            if audit.cnfsha(*audit.rebuild(r, z, U, e)) != e['cnf_sha']: return 'CNF hash'
        return 'ACCEPTED'
    except Exception as x: return type(x).__name__ + ': ' + str(x)[:90]
L = [json.loads(l) for l in open(sys.argv[1])]; g = lambda *c: next(r for r in L if (r['m'], r['n'], r['ub']) == c)
T = dict(plain=g(17, 25, 65), split=g(21, 24, 72), zero=g(18, 19, 56))
for n, r in T.items(): print(n, 'unchanged ->', check(r))
def mut(name, base, f):
    r = copy.deepcopy(T[base]); f(r); print('%-6s %-44s -> %s' % (base, name, check(r)), flush=True)
mut('profile entry deleted', 'plain', lambda r: r['profiles'].pop())
mut('all profile entries deleted', 'plain', lambda r: r['profiles'].clear())
mut('row split deleted', 'split', lambda r: r['profiles'].pop())
mut('row split duplicated', 'split', lambda r: r['profiles'].append(r['profiles'][0]))
mut('verdict changed', 'plain', lambda r: r['profiles'][0].update(verdict='FAILED'))
for b in T:
    mut('ub lowered by 1', b, lambda r: r.update(ub=r['ub'] - 1))
    mut('assumption at equal m+n added', b, lambda r: r['assumes'].append([r['m'] - 1, r['n'] + 1, 60]))
# every single assumption: deleted, and weakened by 1 (small lines only)
T = dict(zero=T['zero'], small=g(16, 21, 56), pair=g(16, 16, 47))
for b in T:
    print(b, 'unchanged ->', check(T[b])); dele = []; weak = []
    for i in range(len(T[b]['assumes'])):
        r = copy.deepcopy(T[b]); del r['assumes'][i]; dele.append(check(r))
        r = copy.deepcopy(T[b]); r['assumes'][i][2] += 1; weak.append(check(r))
    print(b, 'assumptions', len(dele), '| deleted one, still accepted:', dele.count('ACCEPTED'), '| weakened one by 1, still accepted:', weak.count('ACCEPTED'), flush=True)
