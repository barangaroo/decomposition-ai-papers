"""ledger.py M N E r2 c2: set of cases vs referee list, verdicts, all CNF hashes (their encoder, fresh)"""
import sys, csv, hashlib, io, time
G='/home/user/decomposition.ai/research/campaign/g8-m26-29'; sys.path.insert(0,G); sys.dont_write_bytecode=True
import encode_root as er, ref_enum as R
job=tuple(map(int,sys.argv[1:6])); rows=list(csv.DictReader(open(sys.argv[6] if len(sys.argv)>6 else G+'/cases_%d_%d_%d.csv'%job[:3])))
K=[(r['shape'],r['sizes']) for r in rows]; mine={R.show(c):c for c in R.cases(*job)}
print(job,'ledger rows',len(K),'distinct',len(set(K)),'referee list',len(mine),'sets equal',set(K)==set(mine))
print('verdicts',{r['verdict'] for r in rows},'proofs distinct',len({r['proof_sha'] for r in rows}),'cnf distinct',len({r['cnf_sha'] for r in rows}))
bad=0; t=time.time()
base=er.girth_text(job[0],job[1]); nb=len(er.girth_part(job[0],job[1])[0])
for r in rows:
    s,q=mine[r['shape'],r['sizes']]
    enc,_=er.build(*job,s,q)
    h=hashlib.sha256(('p cnf %d %d\n'%(enc.nv,nb+len(enc.cl))).encode()); h.update(base.encode()); h.update(er.dimacs(enc.cl).encode())
    if h.hexdigest()!=r['cnf_sha']: bad+=1; print('HASH MISMATCH',r['shape'],r['sizes'])
print('hashes regenerated',len(rows),'mismatches',bad,'%.0f s'%(time.time()-t))
