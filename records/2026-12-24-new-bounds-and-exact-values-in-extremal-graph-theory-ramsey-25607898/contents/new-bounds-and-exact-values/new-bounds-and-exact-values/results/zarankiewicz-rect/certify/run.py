import sys, subprocess, time, hashlib, os
T='/tmp/claude-0/s/621433997555/scratchpad/exact/c4-star/tools'
CAD=T+'/cadical/build/cadical'; CAKE=T+'/cake_lpr/cake_lpr'
ENC='/home/user/decomposition.ai/research/results/zarankiewicz-rect/certify/encode.py'
CAP=5<<30
W=os.path.dirname(os.path.abspath(__file__))
def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda: f.read(1<<20), b''): h.update(b)
    return h.hexdigest()
def run(M,N,K,tmo,proof=True,extra=()):
    cnf=f'{W}/z_{M}_{N}_{K}.cnf'; prf=f'{W}/z_{M}_{N}_{K}.lrat'; out=f'{W}/z_{M}_{N}_{K}.out'
    subprocess.run(['python3',ENC,str(M),str(N),str(K),cnf,*extra],check=True)
    cmd=[CAD,'-q','-t',str(tmo),cnf]
    if proof: cmd+=['--lrat','--binary=false',prf]
    t=time.time()
    capped=False
    with open(out,'w') as fo:
        p=subprocess.Popen(cmd,stdout=fo)
        while p.poll() is None:
            time.sleep(2)
            if proof and os.path.exists(prf) and os.path.getsize(prf)>CAP:
                p.kill(); p.wait(); capped=True
    dt=time.time()-t
    res={10:'SAT',20:'UNSAT'}.get(p.returncode,'UNKNOWN(rc=%d)'%p.returncode)
    if capped: res='PROOF_CAP(>%dGB)'%(CAP>>30)
    return cnf,prf,out,res,dt
if __name__=='__main__':
    M,N,K,tmo=map(int,sys.argv[1:5]); mode=sys.argv[5]
    cnf,prf,out,res,dt=run(M,N,K,tmo,proof=(mode=='unsat'))
    line=f'{M} {N} {K} {res} {dt:.1f}s'
    if res=='SAT':
        line+=' | '+subprocess.run(['python3',W+'/checkmodel.py',out,str(M),str(N)],capture_output=True,text=True).stdout.strip()
    if res=='UNSAT':
        t=time.time()
        v=subprocess.run([CAKE,cnf,prf],capture_output=True,text=True)
        verdict=(v.stdout.strip().splitlines() or ['<none>'])[-1]+' '+v.stderr.strip()[:200]
        pb=os.path.getsize(prf)
        line+=f' | cnf {sha(cnf)} proof {sha(prf)} bytes {pb} cake[{verdict.strip()}] check {time.time()-t:.1f}s'
        if len(sys.argv)>6:
            with open(sys.argv[6],'a') as f: f.write(f'{M},{N},{K-1},{sha(cnf)},{sha(prf)},{pb},{verdict.strip()},{dt:.1f}\n')
    print(line,flush=True)
    for p in (prf,):
        if os.path.exists(p): os.remove(p)
    if res!='SAT' and os.path.exists(out): os.remove(out)
    os.remove(cnf) if os.path.exists(cnf) else None
