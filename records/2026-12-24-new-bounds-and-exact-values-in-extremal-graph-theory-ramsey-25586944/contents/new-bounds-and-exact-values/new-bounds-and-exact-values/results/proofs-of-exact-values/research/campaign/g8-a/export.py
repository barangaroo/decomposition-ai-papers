"""Write certified.csv and deps.csv from cells.jsonl, cubes.jsonl and lb.json."""
import csv, hashlib, json, driver as D
from audit import load, replay
def main(NMAX=28, MMAX=14):
    cells, cubes = load()
    LB = {tuple(map(int, k.split(','))): sum(map(len, v)) for k, v in json.load(open('lb.json')).items()}
    U, why = D.closure()
    G8 = D.ledger()
    rows, deps = [], []
    sat = {}
    for c, used, cs in replay(cells, cubes): sat[c['m'], c['n']] = (c, used, cs)
    for m in range(1, 41):
        for n in range(m, 40):
            if (m, n) not in LB or m < 3: continue
            if m > MMAX or n > NMAX: continue
            u, w = U[m, n], why[m, n]
            ex = LB[m, n]
            st = ex if ex == u else 'ex in %d..%d' % (ex, u)
            if w == 'g8-a/cells.jsonl':
                c, used, cs = sat[m, n]
                h = lambda f: hashlib.sha256(''.join('%s %s\n' % (r['P'], r[f]) for r in sorted(cs, key=lambda r: r['P'])).encode()).hexdigest()
                rows.append(['g8', m, n, st, h('cnf_sha'), h('proof_sha'), sum(r['proof_bytes'] for r in cs), 's VERIFIED UNSAT (%d cubes)' % len(cs) if cs else 'no cube survives the counting lemma', round(sum(r['seconds'] for r in cs), 1),
                             'rows=%d cols=%d k=%d --rowmin %d --colmin %d' % (c['rows'], c['cols'], u + 1, c['rowmin'], c['colmin']) + ''.join(' ' + o for o in c.get('opts', []))])
                for a, b, src, what in used: deps.append(['g8', m, n, what, a, b, src])
            elif w.startswith('min-degree'):
                rows.append(['g8', m, n, st, '', '', 0, 'DERIVED', 0, w])
                q = w.split('ex(')[1].split(')')[0].split(','); deps.append(['g8', m, n, 'min-degree deletion', '(%s;%s)' % tuple(q), w.split('<=')[1], why[int(q[0]), int(q[1])]])
            # rows from the older ledgers or trivial ones are not repeated here
    csv.writer(open('certified.csv', 'w'), lineterminator='\n').writerows([['family', 'm', 'n', 'ex', 'cnf_sha', 'proof_sha', 'proof_bytes', 'verdict', 'seconds', 'encode_args']] + rows)
    csv.writer(open('deps.csv', 'w'), lineterminator='\n').writerows([['family', 'm', 'n', 'use', 'cell', 'bound', 'source']] + deps)
    print(len(rows), 'rows', sum(1 for r in rows if not isinstance(r[3], int)), 'open')
if __name__ == '__main__': main()
