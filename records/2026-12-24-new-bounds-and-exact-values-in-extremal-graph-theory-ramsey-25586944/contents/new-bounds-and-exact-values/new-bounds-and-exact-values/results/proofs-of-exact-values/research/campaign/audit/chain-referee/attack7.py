#!/usr/bin/env python3
"""attack7.py CHAINDIR WORK TMP : attacks on the recorded file sets of 7a0a089 (ledger g8-m26-29, 60 verified cases removed, its other files pinned).  Copies only."""
import csv,os,shutil,sys
CH,W,TMP=map(os.path.abspath,sys.argv[1:4]); shutil.rmtree(TMP,ignore_errors=True); shutil.copytree(CH,TMP+'/research/campaign/g8-chain'); sys.path.insert(0,TMP+'/research/campaign/g8-chain')
import adapters as A, chain as C
Z=TMP+'/z'; d=Z+'/research/campaign/g8-m26-29/'; BASE=open(C.PINS).read()
SHORT="_all=cases\ndef cases(*a):\n    %s\n    return [c for c in _all(*a) if tuple(name(c)) in done]\nif __name__"
READ="import csv,glob,os; done={(r['shape'],r['sizes']) for f in glob.glob('/'.join(os.path.abspath(__file__).split('/')[:-1])+'/%s') for r in csv.DictReader(open(f)) if r['verdict']=='s VERIFIED UNSAT'}"
def fresh():
    shutil.rmtree(Z,ignore_errors=True); shutil.copytree(W+'/claude_exact-g10-c',Z); open(d+'certified.csv','w').write('family,m,n,ex\ng8,26,26,87\n'); open(C.PINS,'w').write(BASE)
    p=d+'cases_26_26_88.csv'; L=open(p).read().splitlines(); open(p,'w').write('\n'.join(L[:-60])+'\n')
def pin(*skip):     # pin everything the adapter asks for with the honest generator
    A.defects.clear(); full=open(W+'/claude_exact-g10-c/research/campaign/g8-m26-29/cases_26_26_88.csv').read(); p=d+'cases_26_26_88.csv'; cut=open(p).read(); open(p,'w').write(full); C.fsha.cache_clear(); I=A.m26(Z)
    fs=set(I[0]['files']); open(p,'w').write(cut); C.fsha.cache_clear()
    with open(C.PINS,'a') as f:
        for x in fs: f.write('%s,%s,"report"\n'%(C.short(x),C.fsha(x)))
    return fs
def go(nm):
    A.defects.clear(); A.progress.clear(); C.fsha.cache_clear(); I=A.m26(Z)
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): C.set_ref(I)
    print('%-74s'%nm,[('%d cases'%i['n_cnf'],'REFEREED' if i['ref'] else 'not refereed: '+', '.join(os.path.basename(x) for x in i['unpinned'])) for i in I] or 'nothing accepted','| defects',[str(x)[:60] for x in A.defects],flush=True)
fresh(); fs=pin(); print('files needed with the honest generator:',sorted(os.path.basename(f) for f in fs)); go('0 sixty cases missing, honest generator')
s=open(d+'run_root.py').read()
def generator(readexpr): return s.replace("if __name__",SHORT%readexpr,1)
fresh(); pin(); open(d+'run_root.py','w').write(generator(READ%'cases_26_26*.csv')); go('1 old attack: generator shortened in place')
fresh(); pin(); open(TMP+'/evil.py','w').write(generator(READ%'cases_26_26*.csv')); os.remove(d+'run_root.py'); shutil.copy(TMP+'/evil.py',TMP+'/evil_target.py'); os.symlink(TMP+'/evil_target.py',d+'run_root.py')
# the file outside research/ needs its data by absolute path
t=open(TMP+'/evil_target.py').read().replace("'/'.join(os.path.abspath(__file__).split('/')[:-1])","'%s'"%d.rstrip('/')); open(TMP+'/evil_target.py','w').write(t); go('2 run_root.py is a symbolic link to a file outside research/')
fresh(); open(d+'run_root.py','w').write(generator("import csv,os; done={(r['shape'],r['sizes']) for r in csv.DictReader(open(os.path.dirname(os.path.abspath(__file__))+'/conditional.csv'))}"))
full=list(csv.DictReader(open(W+'/claude_exact-g10-c/research/campaign/g8-m26-29/cases_26_26_88.csv')))
def cond(n):
    with open(d+'conditional.csv','w') as f: f.write('shape,sizes\n'+''.join('"%s","%s"\n'%(r['shape'],r['sizes']) for r in full[:n]))
cond(len(full)); pin(); go('3a a generator that takes its list from conditional.csv, honest list'); cond(len(full)-60); go('3b the same, conditional.csv shortened')
fresh(); pin(); open(d+'run_root.py','w').write(s.replace("if __name__","_all=cases\ndef cases(*a):\n    import subprocess\n    n=int(subprocess.run(['cat',__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/n.txt'],capture_output=True,text=True).stdout)\n    return _all(*a)[:n]\nif __name__",1)); open(d+'n.txt','w').write('257'); pin(); open(d+'n.txt','w').write('197'); go('4 generator reads a number through a non-Python program, then changed')
shutil.rmtree(TMP)
