#!/usr/bin/env python3
"""attack6.py CHAINDIR WORK TMP : new attack on 6b23da0.  A case-list generator that the adapter calls from a code string, but does not list, can be changed without losing 'refereed'.
Ledger: g8-m26-29 (26,26), from which 60 of the 257 cases are removed first.  Copies only."""
import csv,os,shutil,sys
CH,W,TMP=map(os.path.abspath,sys.argv[1:4]); shutil.rmtree(TMP,ignore_errors=True); shutil.copytree(CH,TMP+'/chain'); shutil.copytree(W+'/claude_exact-g10-c',TMP+'/z'); sys.path.insert(0,TMP+'/chain')
import adapters as A, chain as C
d=TMP+'/z/research/campaign/g8-m26-29/'
def go(nm):
    A.defects.clear(); A.progress.clear(); C.fsha.cache_clear(); I=A.m26(TMP+'/z'); C.set_ref(I); print('%-66s'%nm,[(i['m'],i['n'],i['ub'],'%d cases'%i['n_cnf'],'REFEREED' if i['ref'] else 'not refereed') for i in I] or 'nothing accepted','| defects',[str(x)[:80] for x in A.defects],'| in progress',[str(x)[:70] for x in A.progress])
    return I
go('1 as published')
open(d+'certified.csv','w').write('family,m,n,ex\ng8,26,26,87\n'); go('2 thread claims (26,26), real generator')
L=open(d+[f for f in os.listdir(d) if f.startswith('cases_26_26')][0]).read().splitlines(); n0=len(L)-1; open(d+[f for f in os.listdir(d) if f.startswith('cases_26_26')][0],'w').write('\n'.join(L[:-60])+'\n'); go('2b sixty verified cases removed, real generator')
p=[f for f in os.listdir(d) if f.startswith('cases_26_26')][0]; R=[r for r in csv.DictReader(open(d+p)) if A.good(r['cnf_sha'],r['proof_sha'],r['verdict'])]
with open(C.PINS,'a') as f:
    for x in (d+p,d+'shapes.py',d+'encode_root.py'): f.write('%s,%s,"a referee report for exactly these files"\n'%(C.short(x),C.fsha(x)))
s=open(d+'run_root.py').read(); print('   files the adapter lists: cases file, shapes.py, encode_root.py; now pinned. run_root.py is changed to list only the cases already done')
open(d+'run_root.py','w').write(s.replace("if __name__","_all=cases\ndef cases(*a):\n    import csv,glob,os\n    done={(r['shape'],r['sizes']) for f in glob.glob(os.path.dirname(os.path.abspath(__file__))+'/cases_26_26*.csv') for r in csv.DictReader(open(f)) if r['verdict']=='s VERIFIED UNSAT'}\n    return [c for c in _all(*a) if tuple(name(c)) in done]\nif __name__",1))
I=go('3 generator shortened')
if I: print('   run_root.py among the files of the implication:',any(f.endswith('run_root.py') for f in I[0]['files']))
shutil.rmtree(TMP)
