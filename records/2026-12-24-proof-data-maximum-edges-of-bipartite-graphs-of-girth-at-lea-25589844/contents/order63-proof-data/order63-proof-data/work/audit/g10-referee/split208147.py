#!/usr/bin/env python3
"""split208147.py THEORYDIR SPEC SPLIT.json JOBS LIST.jsonl ... : the finished case split of root 208147: its leaves are exactly those of the lists (choices, CNF and proof hash), every verdict is right, and every leaf CNF, written by own code
(recheck.leaf), has the recorded hash.  Cover: cover208147.py."""
import sys,os,json,types,hashlib
from multiprocessing import Pool
sys.modules.setdefault('highspy',types.SimpleNamespace(kHighsInf=float('inf'))); sys.path.insert(0,os.path.abspath(sys.argv[1])); import local
src=open(os.path.dirname(os.path.abspath(__file__))+'/recheck.py').read(); m=31; exec(src[src.index('def parts(t)'):src.index('def group(k)')]); H=lambda t:hashlib.sha256(local.encode(t)).hexdigest(); t=open(sys.argv[2]).read(); PP=parts(t); Z=json.load(open(sys.argv[3])); L=Z['leaves']
def one(x): return H(leaf(PP,x['choices']))==x['cnf_sha']
if __name__=='__main__':
    key=lambda x:(tuple(sorted(map(tuple,x['choices']))),x['cnf_sha'],x['proof_sha']); R=[json.loads(l) for f in sys.argv[5:] for l in open(f)]; print({k:v for k,v in Z.items() if k!='leaves'}); print('leaves',len(L),'lists',len(R),'same set',set(map(key,L))==set(map(key,R)) and len(set(map(key,L)))==len(L)==len(R),'verdicts right',all(x['verdict']=='s VERIFIED UNSAT' and x.get('rc',20)==20 for x in L),'root CNF equal',H(t)==Z['cnf_sha'])
    with Pool(int(sys.argv[4])) as p: o=p.map(one,L,chunksize=8)
    print('leaf CNF hashes equal',sum(o),'of',len(o),'PASS' if all(o) else 'FAIL')
