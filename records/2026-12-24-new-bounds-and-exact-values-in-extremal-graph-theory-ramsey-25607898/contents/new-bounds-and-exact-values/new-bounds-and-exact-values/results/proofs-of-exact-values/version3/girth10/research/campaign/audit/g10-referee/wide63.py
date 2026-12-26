#!/usr/bin/env python3
"""wide63.py THEORYDIR : own check of the logic of the girth-10 order-63 files (g10-theory order63/out, wide.py), no code of theirs.  Certificates: cfg.py.
Start: ledger cells with a cake_lpr verdict, complete cell files (not assumed ones), the assumed bounds, star lemma with A006856 (small side <= 24), deletion of a least-degree vertex.
The result files are taken in an order in which every one uses only what is there before; for each file every bound in its 'inputs' and its bound of the 'prior' cells must be available.
Then the 31 splits of 63, and for every assumed bound: the splits that become weaker without it (logic only: a certificate is dropped if some bound inside its cell becomes weaker)."""
import sys,os,json,csv,glob
from functools import lru_cache
TD=os.path.abspath(sys.argv[1]); RES=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../results/bipartite-girth10-rect'); F4=[0,0,1,2,3,5,6,8,10,12,15,16,18,21,23,26,28,31,34,38,41,44,47,50,54]
LED={}
for f in ('certified_upper.csv','certify/aux_certified.csv'):
    for r in csv.DictReader(open(f'{RES}/{f}')):
        if r['cake_lpr_verdict'].strip()=='s VERIFIED UNSAT': k=(int(r['m']),int(r['n'])); LED[k]=min(LED.get(k,999),int(r['ex']))
CELL={}; notdone=[]
for f in glob.glob(TD+'/cells/*.json'):
    q=json.load(open(f)); k=(q['m'],q['n'])
    if q.get('by')=='assumed' or not q.get('complete',True): notdone.append(k)
    else: CELL[k]=q['ex']
OUT=[json.load(open(f)) for f in sorted(glob.glob(TD+'/order63/out/*_e*.json'))]; AS=[tuple(x) for x in OUT[0]['assumed']]; assert all([tuple(x) for x in z['assumed']]==AS and z['complete'] for z in OUT)
def table(IN):
    @lru_cache(None)
    def U(a,b):
        a,b=min(a,b),max(a,b)
        if a<=0: return 0
        if a==1: return b
        def dl(u,s):
            x=u
            while x+1-(x+1)//s<=u: x+=1
            return x
        return min([a*b,dl(U(a-1,b),a),dl(U(a,b-1),b),IN.get((a,b),10**9)]+([b+F4[a]] if a<=24 else [])+([a+F4[b]] if b<=24 else []))
    return U
def run(assumed,talk=False):
    IN=dict(LED)
    for d in (CELL,{(a,b):v for a,b,v in assumed}):
        for k,v in d.items(): IN[k]=min(v,IN.get(k,999))
    left=list(OUT); full={}
    while left:
        U=table(dict(IN)); go=None
        for z in left:
            m,n=z['m'],z['n']; J=dict(LED)                                  # the bounds under which the file was made
            for a,b in z['prior']: J[a,b]=min([J.get((a,b),999)]+[x[2] for l in ('assumed','inputs') for x in z[l] if tuple(x[:2])==(a,b)]+([CELL[a,b]] if (a,b) in CELL else []))
            V=table(J)
            if all(U(a,b)<=V(a,b) for a in range(1,m+1) for b in range(1,n+1) if (a,b)!=(m,n)): go=z; break
        if not go: break
        left.remove(go); IN[go['m'],go['n']]=min(go['ex'],IN.get((go['m'],go['n']),999))
        if talk: print('available before use:',(go['m'],go['n']),'<=',go['ex'],'was',U(go['m'],go['n']))
    return table(dict(IN)),[(z['m'],z['n']) for z in left]
if __name__=='__main__':
    print('ledger cells',len(LED),'complete cell files',len(CELL),'assumed or unfinished cell files',sorted(notdone)); U,left=run(AS,True); s=[(m,63-m,U(m,63-m)) for m in range(1,32)]; print('files whose bounds are not available',left); print(s); print('splits above 90:',[x for x in s if x[2]>90])
    for a in AS:
        W,l=run([x for x in AS if x!=a]); print('without',a,': own bound',W(*a[:2]),'; files lost',l,'; splits above 90',[(m,63-m,W(m,63-m)) for m in range(1,32) if W(m,63-m)>90])
