import csv,sys
from collections import defaultdict
G=sys.argv[1]; E=G+'/e/research/campaign/g8-e/col4/'; B=G+'/b/research/campaign/g8-b/assembly/'; L=G+'/led/'
def rd(fs):
    W=defaultdict(lambda:defaultdict(set))
    for f in fs:
        for x in csv.DictReader(open(f)):
            if x['cell'].startswith('26,8,92,3,1') and x['verdict']=='s VERIFIED UNSAT' and len(x['cnf_sha'])==64: W[x['case']][x['cnf_sha']].add(f.split('/')[-1])
    return W
U=rd([B+'run_U_26_29_b.csv',E+'run_U_26_29.csv']+[L+f for f in('run_U_26_29_zar.csv','coord_U_26_29.csv','run_U_26_29_c4star.csv','second_U_26_29.csv')]); V=rd([E+'run_V_26_29.csv',L+'coord_V.csv']); W=rd([E+'run_W_26_29.csv',L+'coord_W.csv'])
sys.path.insert(0,E); sys.argv=['runU.py','none','1','1','26,8,92,3,1']; import runU,confU
C=[runU.name(c) for c in confU.cases(26,8,mark=True,smin=0) if 2 not in c[2]]; print('needed by D0',len(C)); print('hash conflicts',sum(len(h)>1 for X in(U,V,W) for h in X.values()))
nu=lambda X,c: max((len(s) for s in X[c].values()),default=0) if c in X else 0
pat=defaultdict(list); [pat[c.split(' |')[0]].append(c) for c in C]
bad=[c for c in C if nu(U,c)<2]; bp={c.split(' |')[0] for c in bad}; print('U cases with fewer than two machines',len(bad),'in patterns',len(bp))
for p in sorted(bp): v=[c for c in set(V) if c.split(' |')[0]==p]; w=[c for c in set(W) if c.split(' |')[0]==p]; print(p,'| U cases',len(pat[p]),'once+',sum(nu(U,c)>0 for c in pat[p]),'twice',sum(nu(U,c)>1 for c in pat[p]),'| V',len(v),'twice',sum(nu(V,c)>1 for c in v),'| W',len(w),'twice',sum(nu(W,c)>1 for c in w))
