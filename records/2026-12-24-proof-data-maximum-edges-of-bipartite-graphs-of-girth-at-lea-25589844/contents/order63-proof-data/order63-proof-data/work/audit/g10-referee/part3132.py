#!/usr/bin/env python3
"""part3132.py THEORYDIR ORDER63DIR JOBS [LEFT.json] : state of (31,32) at 91 edges (g10-theory, unfinished).  Makes a cell file out of the state and lets cfg.py's own code build bound table, types, configurations and live sets; then
(1) for every value of 'after' my live set lies inside theirs; (2) every CNF of the finished refutations is made again and hashed; (3) with the finished and the pending roots dead, my live configurations with a row of degree <= 2 are exactly
the listed roots.  91 < 3*31, so some row has degree <= 2: when these are dead too, no graph is left; no LP needed.
With LEFT.json: nothing is pending, and the roots left are those of the file ([] for a finished record)."""
import sys,os,json,hashlib,tempfile
from collections import Counter
from multiprocessing import Pool
TD,O,J=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),int(sys.argv[3]); HERE=os.path.dirname(os.path.abspath(__file__)); st=json.load(open(O+'/state_31_32.json')); B=json.load(open(O+'/base_31_32.json')); D2=json.load(open(O+'/roots_deg2.json'))
if len(sys.argv)>4: B=dict(sat=[dict(config=z['config']) for z in st['sat']],pending=[]); D2=json.load(open(sys.argv[4]))
import glob
out=[json.load(open(f)) for f in glob.glob(O+'/out/*_e*.json')]; A=json.load(open(O+'/assumed.json')); inp=[[z['m'],z['n'],z['ex']] for z in out]; cells=[[z['m'],z['n']] for z in (json.load(open(f)) for f in glob.glob(TD+'/cells/*.json')) if z.get('complete',True)]
Zf=dict(m=31,n=32,e=91,ex=90,mode='one-sided',side=0,configs=[219648],sat=st['sat'],farkas='x',final_live=[0],assumed=A,inputs=inp,prior=[list(x) for x in sorted({tuple(x[:2]) for x in A+inp+cells}) if sum(x)<=63 and tuple(x)!=(31,32)])
tmp=tempfile.NamedTemporaryFile('w',suffix='.json',delete=False); json.dump(Zf,tmp); tmp.close(); sys.argv=['cfg.py',TD,tmp.name]; __file__=HERE+'/cfg.py'; exec(open(HERE+'/cfg.py').read().split("L,_=lives(len(sat))")[0])
c=th[0,'c']; H=lambda t:hashlib.sha256(local.encode(t)).hexdigest(); assert len({z['config'] for z in sat})==len(sat)
def group(k):
    lv=c.live({z['config'] for z in sat[:k]}); s=set(lv); return [(z['config'],z['config'] in s and H(c.spec(z['config'],lv))==z['cnf_sha']) for z in sat if z['after']==k]
with Pool(J) as p: r=Counter(g for o in p.imap_unordered(group,sorted({z['after'] for z in sat})) for _,g in o)
print('finished refutations',len(sat),'CNF hashes equal',r[True],'different',r[False],flush=True)
done={th[0][z['config']] for z in sat}; pend={th[0][i] for i in B['pending']}; assert {z['config'] for z in B['sat']}=={z['config'] for z in sat}|set(B['pending'])
M=live1(me[0].F-done); M2=live1(me[0].F-done-pend); lo={f for f in M2 if len(f[0])<=2}; want={th[0][i] for i in D2}
print('live now',len(M),'; with the pending',len(pend),'roots (row degrees',sorted(len(f[0]) for f in pend),') dead',len(M2),'; of these with row degree <= 2:',len(lo),'; listed',len(want),'; not listed',len(lo-want),'; min and max row degree of a graph: some row <=',91//31)
E3=live1(M2-want); print('live after all',len(pend)+len(want),'are dead:',len(E3),'with row degree <= 2:',sum(len(f[0])<=2 for f in E3),'->','ENOUGH' if not lo-want and not any(len(f[0])<=2 for f in E3) else 'NOT ENOUGH')
