import hashlib,os,subprocess,time
BIN='/home/user/decomposition.ai/research/f42-work/bin/'; W='/tmp/claude-0/s/351210180451/scratchpad/ref3/w/'
def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1<<20),b''): h.update(b)
    return h.hexdigest()
def solve(cnf,tl=600):
    """cnf path -> (verdict, proof sha, bytes, seconds)"""
    p=cnf+'.lrat';t=time.time()
    try:
        r=subprocess.run([BIN+'cadical','-q','--unsat','--lrat','--binary=false',cnf,p],capture_output=True,timeout=tl).returncode
        if r!=20: return 'rc=%d'%r,'',0,time.time()-t
        k=subprocess.run([BIN+'cake_lpr','--CML_HEAP_SIZE=1500',cnf,p],capture_output=True,text=True)
        v=k.stdout.strip().splitlines()[-1].strip() if k.returncode==0 and k.stdout.strip() else 'cake rc=%d'%k.returncode
        return v,sha(p),os.path.getsize(p),time.time()-t
    except subprocess.TimeoutExpired: return 'timeout','',0,time.time()-t
    finally:
        if os.path.exists(p): os.remove(p)
