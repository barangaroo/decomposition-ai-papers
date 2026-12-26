#!/usr/bin/env python3
"""joinproof.py DIR m n e PAIR FOLDER make | check : one proof of a degree pair out of two partial ones and a last type split into cubes.  FOLDER holds
 A.json, A.csv  steps and ledger of liverun.py (CNFs in the encoding livethree.py; hashes are made again here);
 B.json, B.csv  steps and ledger of another thread with g10-c's livegen.py (only the verdicts are read here; hashes: livegen.py check; or solve again with liveown.py);
 last.csv       cubes of lasttype.py for one type v;   gaps_m_n_e.json.
Why this is a proof: the final lists of A and of B both hold for EVERY graph of the pair, hence so does their intersection.  LP steps from there give K, again valid for every graph.  All 2^KK cubes of the CNF "root of type v, all types in K, ball
limit = largest w of that side in K" are unsatisfiable, so no vertex has type v; LP steps then leave some degree without a type.  make writes join.json (the LP steps after the intersection, K, v, KK, the LP steps after v)."""
import os,sys,json,hashlib
CC=sys.argv; HERE=os.path.dirname(os.path.abspath(__file__)); FO=CC[6]; sys.argv=['liverun.py',*CC[1:6],'1','1']; SRC=open(HERE+'/liverun.py').read(); exec(SRC[:SRC.index("import threading\nif os.path")]); ALL=frozenset(ids); assert not SYM and [sorted(R),sorted(C)]==[sorted(x) for x in json.load(open(f'{FO}/gaps_{t}.json'))[int(PK)]]
sha=lambda F:hashlib.sha256(F.text().encode()).hexdigest(); csvr=lambda p:[l.strip().split(';') for l in open(p)]
def setL(K): L.clear(); L.update(K)
def part(name,remake):
    """replay of one partial proof from the full list; returns its final list"""
    J=json.load(open(f'{FO}/{name}.json')); assert [J['R'],J['C']]==[R,C]; led={(r[0],r[1],int(r[2]),r[3]) for r in csvr(f'{FO}/{name}.csv') if r[6]=='s VERIFIED UNSAT'}; setL(ALL); hist=[ALL]; c=Counter()
    for a,b,kind,y in J['steps']:
        v=(a,b); assert v in L; c[kind]+=1
        if kind=='P': assert exact(v,y)
        else:
            assert kind=='R' and 0<=y[0]<len(hist) and (a,b,y[0],y[1]) in led
            if remake: assert sha(cnf_own(hist[y[0]],v))==y[1]
        L.discard(v); hist.append(frozenset(L))
    print('part',name,dict(c),'left',len(L),flush=True); return frozenset(L)
KA,KB=part('A',True),part('B',False); setL(KA&KB); last=csvr(f'{FO}/last.csv'); vv,KK={(r[0],r[1]) for r in last},{int(r[2]) for r in last}; assert len(vv)==1==len(KK); vv,KK=vv.pop(),KK.pop()
if CC[7]=='make':
    steps.clear(); lp(); S1=[s for s in steps]; K=frozenset(L); assert vv in K; drop(vv); steps.clear(); lp(); json.dump(dict(S1=S1,K=sorted(K),v=list(vv),KK=KK,S2=steps),open(f'{FO}/join.json','w')); print('made, LP steps',len(S1),len(steps)); sys.exit()
J=json.load(open(f'{FO}/join.json'))
def lps(S):
    for a,b,kind,y in S: assert kind=='P' and (a,b) in L and exact((a,b),y); L.discard((a,b))
print('intersection',len(L)); lps(J['S1']); K=frozenset(L); assert K=={tuple(x) for x in J['K']} and tuple(J['v'])==vv in K and J['KK']==KK
F=cnf_own(K,vv); T=pt(vv[1]); base=list(F.cl); lits=[F.cols[j].ge(4) for j in chosen(F,T,len(T),len(R if vv[0]=='col' else C),KK)]; cube={int(r[3]):r for r in last if r[7]=='s VERIFIED UNSAT'}; assert set(cube)==set(range(2**KK))
for c,r in cube.items(): F.cl=base+[(l if c>>b&1 else -l,) for b,l in enumerate(lits)]; assert sha(F)==r[4]
L.discard(vv); print('K',len(K),'last type',*vv,'cubes',len(cube),'all verified, hashes equal'); lps(J['S2']); print('no type left for',fin(),'PASS' if fin() else 'OPEN')
