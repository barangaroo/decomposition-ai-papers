"""Independent full replay with a different partition and implementation."""
if not __debug__:
    raise SystemExit('Assertions required')
import hashlib,os,subprocess,sys,time
from pathlib import Path
from joblib import Parallel,delayed

ROOT=Path(__file__).resolve().parent
BITS=ROOT/'rows.txt'
BIN=ROOT.parent/'scratch'/'binaries'/'alternate'
CUT=14336

def ranges():
    values={(l,d):k for l,d,k in (map(int,x.split()) for x in BITS.read_text().splitlines())}
    assert len(values)==32
    for l in (1,2,3):
        for d in range(1,25):
            if d*l*l>24:break
            k=values[l,d]
            first=1
            while first**6<=2**k*l**6:
                if first<60:step=max(1,first//2)
                elif first<1000:step=71
                elif first<CUT:step=514
                else:step=max(100,(first-CUT)//6)
                last=first+step-1
                if first<CUT:last=min(last,CUT-1)
                yield (l,d,k,first,last,CUT)
                first=last+1
def launch(command,where):
    prefix='-'.join(str(x) for x in command)
    outfile=where/(prefix+'.txt')
    if not outfile.exists():
        ret=subprocess.run([BIN,*map(str,command)],capture_output=True)
        if ret.returncode:raise RuntimeError((command,ret.returncode,ret.stderr[:500]))
        tmp=outfile.with_suffix('.partial')
        tmp.write_bytes(ret.stdout)
        tmp.replace(outfile)
    items=outfile.read_text().strip().splitlines()
    summary=items.pop()
    assert summary.startswith('C ')
    counts=tuple(int(i) for i in summary[2:].split())
    assert counts[:6]==command and counts[-1]==len(items) and len(counts)==13
    l,d,k,lo,hi,_=command
    pairs=set()
    for item in items:
        P,b,n=item.split()
        assert P=='P' and lo<=int(b)<=hi and d<int(n)<=2**k
        pairs.add((l,d,int(b),int(n)))
    return counts,pairs
def run(make=False):
    start=time.monotonic()
    subprocess.run(['bash',ROOT/'compile.sh','alternate'],check=True)
    directory=ROOT.parent/'scratch'/('second-'+hashlib.sha256(BIN.read_bytes()+BITS.read_bytes()+Path(__file__).read_bytes()).hexdigest()[:16])
    directory.mkdir(exist_ok=True)
    work=list(ranges())
    print('alternate',len(work),directory,flush=True)
    workers=int(os.environ.get('WORKERS','16'))
    assert 1<=workers<=16
    big=sorted(work,key=lambda x: (x[2],-x[3]),reverse=True)
    done=Parallel(n_jobs=workers,prefer='threads',batch_size=1,verbose=4)(delayed(launch)(arg,directory) for arg in big)
    pairs=set()
    counts={}
    for rec,ps in done:
        assert rec[:6] not in counts
        counts[rec[:6]]=rec
        pairs.update(ps)
    assert len(counts)==len(work)
    for ext,rows in [('counts',(counts[c] for c in work)),('hits',sorted(pairs))]:
        f=ROOT/('alternate.'+ext)
        s=''.join(' '.join(map(str,row))+'\n' for row in rows)
        if make:
            assert not f.exists() or f.read_text()==s
            f.write_text(s)
        assert s==f.read_text()
    print('counts',*[sum(r[i] for r in counts.values()) for i in range(6,13)],'pairs',len(pairs),'seconds',round(time.monotonic()-start,2),flush=True)
    assert (ROOT/'alternate.hits').read_bytes()==(ROOT/'pairs.hits').read_bytes()
    print('Sets agree on every row')
if __name__=='__main__':run('--make' in sys.argv)
