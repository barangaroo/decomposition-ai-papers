"""merge_subv.py OUTDIR FILE.json .. : merges subv_*.json files of ONE root type (and the .csv next to each).  Same root, k0, groups, parent steps and number of cases are required; a case is taken from the first file where it is closed.  Only assembles: final7.py / subv.py check does the proof."""
import sys,json,os
out,fs=sys.argv[1],sys.argv[2:]; J=[json.load(open(f)) for f in fs]; a=J[0]; rows=[]
for j in J[1:]: assert all(j[k]==a[k] for k in ('R','C','root','k0','GR','parent')) and len(j['subs'])==len(a['subs'])
closed=lambda s: bool(s and (s.get('end') or s.get('sha')))
S=[next((j['subs'][i] for j in J if closed(j['subs'][i])),None) for i in range(len(a['subs']))]
for f in fs:
    c=f[:-5]+'.csv'
    for l in (open(c) if os.path.exists(c) else []):
        q=l.strip().split(';'); s=S[int(q[0])]
        if s and s.get('sha')==q[1] and not any(r.split(';')[:2]==q[:2] for r in rows): rows.append(l.strip())
b=os.path.basename(fs[0]); json.dump(dict(a,subs=S),open(out+'/'+b,'w')); open(out+'/'+b[:-5]+'.csv','w').write('\n'.join(rows)+'\n')
print(b,'closed',sum(map(closed,S)),'of',len(S),'open',[i for i,s in enumerate(S) if not closed(s)],'rows',len(rows))
