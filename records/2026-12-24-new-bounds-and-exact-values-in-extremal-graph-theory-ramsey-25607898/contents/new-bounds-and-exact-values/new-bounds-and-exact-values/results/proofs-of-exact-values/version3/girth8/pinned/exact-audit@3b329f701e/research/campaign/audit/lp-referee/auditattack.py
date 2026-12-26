#!/usr/bin/env python3
"""auditattack.py DIR : forgeries against audit.verify_rows and merge.py of g8-hard (00fa98f), (26,34)@105.  DIR must be a throwaway copy: merge.py writes to it (files are restored)."""
import sys,csv,json,os,subprocess,shutil
D=os.path.abspath(sys.argv[1]); LEAN=json.load(open('used_caps_26_34_105.json')); sys.path.insert(0,D); sys.argv=sys.argv[:1]
import audit as A,nbhd_lp as L
from run_rooted import pairs,fmt
m,n,e=26,34,105; P=pairs(m,n,e)
def ledger():
    led={}
    for i,r in enumerate(csv.DictReader(open(f'{D}/ad_26_34_105.csv'))):
        if r['verdict']=='s VERIFIED UNSAT': led.setdefault(int(r['pair']),{}).setdefault((r['side'],int(r['D']),r['type']),(r['cnf_sha'],r['opt'] or '',i))
    return led
led=ledger(); ne={(p,tuple(q)):[tuple(x) for x in l] for p,q,a,u,l in LEAN}
def depth(k): return 1+max([depth((k[0],x)) for x in ne.get(k,[])],default=0)
ks=sorted(ne,key=lambda k:-depth(k)); print('deepest chains of needs:',[depth(k) for k in ks[:5]])
# a path q0 -> q1 -> q2 where q2 is NOT needed by q0 directly
hit=None
for k in ks:
    for x in ne[k]:
        for y in ne.get((k[0],x),[]):
            if y not in ne[k]: hit=(k,x,y); break
        if hit: break
    if hit: break
def types(p):
    V,*_=L.model(*P[p],m,n,e); return {(('row','col')[v[0]],v[1],fmt(v[2])):v for v in V if v[0]!='slack'}
def go(p,q,dead): A._rc.clear(); return A.verify_rows(m,n,e,tuple(P[p][0]),tuple(P[p][1]),types(p),dead,{q})
if hit:
    (p,q),x,y=hit; d=led[p]; r=go(p,q,d); print('honest, two levels:',r[0],'rows followed',len(r[1]),'contains the second level:',y in r[1]); print('second-level row forged:',go(p,q,{**d,y:('0'*64,'b',d[y][2])})[0])
    print('second-level row moved behind first-level row:',go(p,q,{**d,y:d[y][:2]+(d[x][2]+1,)})[0])
else: print('no two-level chain with a row not needed directly')
k=ks[0]; p,q=k; d=led[p]
# several records: a later record with another upto
A._rc.clear(); A.RCAPS(m,n,e); key=(tuple(P[p][0]),tuple(P[p][1]),q); old=A._rc[key]
A._rc[key]={**old,'upto':d[q][2]+5}; print('last record of a repeated type has a later upto:',A.verify_rows(m,n,e,*key[:2],types(p),d,{q})[0],'(refused although the first record is good: false alarm, not a false pass)')
A._rc[key]={**old,'needs':[]}; print('needs field emptied:',A.verify_rows(m,n,e,*key[:2],types(p),d,{q})[0])
z={**old}; z.pop('needs',None); A._rc[key]=z; print('record without needs:',A.verify_rows(m,n,e,*key[:2],types(p),d,{q})[0])
c=json.loads(json.dumps(old['caps'])); c[0][3]-=1; A._rc[key]={**old,'caps':c}; print('cap lowered by one:',A.verify_rows(m,n,e,*key[:2],types(p),d,{q})[0])
c=json.loads(json.dumps(old['caps'])); c.append([c[0][0],c[0][1],c[0][2],0,1,[]]); A._rc[key]={**old,'caps':c}; print('extra cap 0 without certificate:',A.verify_rows(m,n,e,*key[:2],types(p),d,{q})[0])
# merge.py: split the ledger, forge in the foreign part
led_f,rc_f=f'{D}/ad_26_34_105.csv',f'{D}/rcaps_26_34_105.jsonl'; [shutil.copy(f,f+'.keep') for f in (led_f,rc_f)]
try:
    R=list(csv.DictReader(open(led_f))); C=[json.loads(l) for l in open(rc_f)]; cut=min(i for i,r in enumerate(R) if 'r' in (r['opt'] or '')); head=list(R[0]); ck=lambda r:(int(r['pair']),r['side'],int(r['D']),r['type'])
    for c in C: c['needs']=ne[c['pair'],(c['side'],c['D'],c['type'])]
    def trial(name,theirs,recs):
        w=csv.DictWriter(open(led_f,'w'),head,lineterminator='\n'); w.writeheader(); w.writerows(R[:cut]); open(rc_f,'w').close()
        w=csv.DictWriter(open(D+'/t_ad.csv','w'),head,lineterminator='\n'); w.writeheader(); w.writerows(theirs); open(D+'/t_rc.jsonl','w').write(''.join(json.dumps(x)+'\n' for x in recs))
        o=subprocess.run([sys.executable,'merge.py','26','34','105','t_ad.csv','t_rc.jsonl'],cwd=D,capture_output=True,text=True); g=ledger(); r=go(p,q,g[p]) if q in g.get(p,{}) else ('row not merged',[]); print('merge,',name+':',o.stdout.strip().splitlines()[-1:] or o.stderr.strip().splitlines()[-1:],'; audit of the deepest row:',r[0],len(r[1]))
    T=R[cut:]; trial('honest foreign ledger',T,C); f=ne[k][0]
    i=next(j for j,r in enumerate(R) if ck(r)==(p,*f)); F=dict(R[i]); F['cnf_sha']='0'*64
    trial('needed row forged' ,[F if ck(r)==(p,*f) else r for r in ([] if i>=cut else [F])+T],C) if i>=cut else print('needed row lies in our own part; choose another',i,cut)
    trial('records without needs',T,[{a:b for a,b in c.items() if a!='needs'} for c in C])
    trial('foreign rows in reverse order',T[::-1],C)
    trial('needs emptied in all records, rows reversed',T[::-1],[{**c,'needs':[]} for c in C])
finally: [shutil.move(f+'.keep',f) for f in (led_f,rc_f)]
