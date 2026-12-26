"""Tests of assemble.py: 14 fit / no-fit examples, one complete split, six damaged copies of it (all must be False) and one unchanged copy (True).
Run from g8-b/ with ZAR, COL4 and WORK set as for assemble.py; needs g8-e's run_26_30_C.csv."""
import sys,os,csv,json
sys.argv=['x','26','29','94','assembly/26_29','assembly/routes_26_29.json','--jobs','1']; sys.path.insert(0,'assembly')
import assemble as a
x=lambda s:[int(q.split('x')[0]) for q in s.split(',') for _ in range(int(q.split('x')[1]))]
U={'kind':'U','cell':'26,8,92,3,1'}; V={'kind':'U','cell':'26,6,96,2,0,5'}; K={'kind':'C','cell':'4x16,3x10@7'}; c2='4x8,3x20,2x1'
T=[(U,'5x3,4x10,3x13',c2,1),(U,'4x16,3x10',c2,1),(U,'5x4,4x8,3x14',c2,0),(U,'6x1,4x13,3x12',c2,0),(U,'4x17,3x8,2x1',c2,0),(U,'4x16,3x10','4x7,3x22',0),(U,'4x16,3x10','5x1,4x6,3x21,2x1',0),(K,'4x16,3x10','4x7,3x22',1),(K,'5x1,4x14,3x11','4x7,3x22',0),(K,'4x16,3x10',c2,0),
(V,'5x2,4x14,3x10','4x6,3x24',1),(V,'4x18,3x8','4x6,3x24',1),(V,'5x3,4x12,3x11','4x6,3x24',0),(V,'5x2,4x14,3x10','4x7,3x22,2x1',0)]
print(all(a.fits(r,x(R),x(C))==bool(w) for r,R,C,w in T), len(T))
f=os.path.expandvars('$COL4/run_26_30_C.csv'); r={'kind':'C','cell':'4x18,3x8@6','csv':[f]}; print('complete:',a.route(r))
L=[l for l in csv.DictReader(open(f)) if l['pair']=='4x18,3x8@6']; W=os.environ['WORK']
def alt(name,fn):
    M=[dict(l) for l in L]; fn(M); p=W+'/neg.csv'; h=open(p,'w'); w=csv.DictWriter(h,list(L[0])); w.writeheader(); w.writerows(M); h.close(); print(name,a.route({**r,'csv':[p]})[0])
alt('one case removed',lambda M:M.pop(17)); alt('proof hash blank',lambda M:M[5].update(proof_sha='')); alt('cnf hash changed',lambda M:M[9].update(cnf_sha='0'*64)); alt('verdict changed',lambda M:M[3].update(verdict='NOT CERTIFIED'))
import hashlib
alt('one row more, SAT',lambda M:M.append(dict(M[0],verdict='SAT'))); alt('proof hash of empty file',lambda M:M[5].update(proof_sha=hashlib.sha256(b'').hexdigest())); alt('unchanged copy (must be True)',lambda M:None)
