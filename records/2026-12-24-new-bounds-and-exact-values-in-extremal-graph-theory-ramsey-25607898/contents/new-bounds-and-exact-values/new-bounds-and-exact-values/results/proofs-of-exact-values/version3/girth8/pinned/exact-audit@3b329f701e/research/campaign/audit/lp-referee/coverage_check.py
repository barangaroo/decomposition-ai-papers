"""coverage_check.py DIR m n e : own check of coverage_m_n_e.csv: every pair of my own list exactly once, and what each row that is not a pure LP certificate points to."""
import sys,csv,os
exec(open('lpcheck.py').read().split("if __name__=='__main__':")[0])
par=lambda s:tuple(sorted(int(x.split('x')[0]) for x in s.split(',') for _ in range(int(x.split('x')[1]))))
P=set(degree_pairs()); rows=list(csv.DictReader(open(f'{D}/coverage_{t}.csv'))); got=Counter((par(r['rows']),par(r['columns'])) for r in rows)
print('own pairs',len(P),'table',len(rows),'missing',len(P-set(got)),'extra',len(set(got)-P),'twice',sum(v>1 for v in got.values())); print(dict(Counter(r['route'] for r in rows)))
cache={}
for r in rows:
    f=os.path.join(D,'..',r['file']); 
    if f not in cache: cache[f]=open(f).read().splitlines() if os.path.exists(f) else None
    L=cache[f]
    if r['route'].startswith('LP'):
        z=json.loads(L[int(r['line'])-1]); a=(tuple(z[0]),tuple(z[1])) if isinstance(z,list) else (tuple(z['R']),tuple(z['C']))
        if a!=(par(r['rows']),par(r['columns'])): print('POINTS TO ANOTHER PAIR',r)
    if r['route'] not in('LP star','LP neighbourhood'):
        print(r['rows'],'|',r['columns'],'|',r['route'],'|',r['file'],r['line'],'\n     ',(L[0]+'\n      '+L[int(r['line'])-1])[:600] if L and r['line'].isdigit() and 'jsonl' not in f else (L is not None))
