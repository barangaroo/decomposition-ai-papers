"""usesprior.py THEORYDIR m_n a_b : does the bound table inside (m,n) change when the prior cell (a,b) is removed?"""
import sys,os,json
TD=os.path.abspath(sys.argv[1]); k=tuple(map(int,sys.argv[2].split('_'))); d=list(map(int,sys.argv[3].split('_'))); src=open('cfg.py').read(); pre=src[:src.index('class Side')]; z=json.load(open(f'{TD}/cells/{k[0]}_{k[1]}.json')); T=[]
for pr in (z['prior'],[x for x in z['prior'] if x!=d]):
    tmp='/tmp/up_%d.json'%os.getpid(); json.dump(dict(m=k[0],n=k[1],e=z['ex']+1,ex=z['ex'],prior=pr),open(tmp,'w')); g={'__file__':os.path.abspath('cfg.py'),'__name__':'x'}; sys.argv=['cfg.py',TD,tmp]; exec(pre,g); os.remove(tmp); T.append({(a,b):g['U'](a,b) for a in range(k[0]+1) for b in range(k[1]+1) if (a,b)!=k})
print(k,'without',tuple(d),': listed' if d in z['prior'] else ': not listed',', entries that change:',[(q,T[0][q],T[1][q]) for q in T[0] if T[0][q]!=T[1][q]])
