"""rerun.py: re-solve and re-check ledger cases with small `seconds`, one process pair at a time"""
import sys, csv, hashlib, subprocess, os, random, time
G='/home/user/decomposition.ai/research/campaign/g8-m26-29'; sys.path.insert(0,G); sys.dont_write_bytecode=True
import encode_root as er, ref_enum as R
B='/home/user/decomposition.ai/research/f42-work/bin/'; job=(26,27,90,0,0)
rows=[r for r in csv.DictReader(open('/tmp/claude-0/s/646442141192/scratchpad/referee8/../live/cases_26_27_90.csv')) if float(r['seconds'])<25]
mine={R.show(c):c for c in R.cases(*job)}
random.seed(90); n=0
for r in random.sample(rows,10):
    er.write(26,27,er.build(*job,*mine[r['shape'],r['sizes']])[0],'t.cnf')
    c=hashlib.sha256(open('t.cnf','rb').read()).hexdigest(); t=time.time()
    rc=subprocess.run(['nice',B+'cadical','-q','--unsat','--lrat','--binary=false','t.cnf','t.lrat'],stdout=subprocess.DEVNULL).returncode
    t1=time.time()-t; p=hashlib.sha256(open('t.lrat','rb').read()).hexdigest(); sz=os.path.getsize('t.lrat')
    o=subprocess.run(['nice',B+'cake_lpr','--CML_HEAP_SIZE=1800','--CML_STACK_SIZE=300','t.cnf','t.lrat'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    ok=rc==20 and o.stdout.strip()=='s VERIFIED UNSAT' and o.returncode==0; n+=ok
    print(r['shape'],r['sizes'],'rc',rc,repr(o.stdout.strip()),'cnf same',c==r['cnf_sha'],'proof same',p==r['proof_sha'],sz==int(r['proof_bytes']),'%.1fs'%t1,flush=True)
os.remove('t.cnf'); os.remove('t.lrat'); print(n,'of 10 verified')
