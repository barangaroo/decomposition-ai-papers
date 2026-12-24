"""Two exact sweeps of the tail of the squarefree parameter."""
if not __debug__:
    raise SystemExit('Assertions required')
from widen import ROOT,BUILD,compile_one
from pathlib import Path
from hashlib import sha256
from math import isqrt
from joblib import Parallel,delayed
import os,sys,subprocess,time
FIRST=131072

def tasks(name):
    for d in (2,3,4,5):
        lo=FIRST
        h=135 if d<=3 else 121
        end=(1<<23) if h==135 else (1<<21)
        assert end**6>2**h
        while lo<end:
            step=max(1,lo//(100 if name=='rough' else 173))
            hi=min(lo+step,end)-1
            yield lo,hi,d,h
            lo=hi+1

def execute(exe,cmd,folder):
    output=folder/('_'.join(map(str,cmd))+'.log')
    if not output.exists():
        r=subprocess.run([exe,*map(str,cmd)],capture_output=True)
        if r.returncode:
            raise RuntimeError((cmd,r.returncode,r.stderr[:340]))
        p=output.with_suffix('.tmp')
        p.write_bytes(r.stdout)
        p.replace(output)
    raw=output.read_text().splitlines()
    totals=tuple(map(int,raw.pop().split()))
    assert totals[:4]==cmd and len(totals)==7 and totals[4]>=totals[5]>=totals[6]==len(raw)
    assert not raw,('candidate!',cmd,raw[:4])
    return totals

def main(name,make=False):
    start=time.monotonic()
    assert name in ('rough','stepwise')
    assert isqrt(1<<121)==1630477228166597776
    assert isqrt(1<<135)==(11<<64)+5786900394519447621
    assert isqrt(1<<35)==185363
    exe=compile_one(name)
    code=sha256(exe.read_bytes()+Path(__file__).read_bytes()).hexdigest()[:16]
    folder=BUILD/(name+'-'+code)
    folder.mkdir(exist_ok=True)
    jobs=list(tasks(name))
    workers=int(os.environ.get('WORKERS','16'))
    assert 1<=workers<=16
    print(name,len(jobs),'blocks,',folder,workers,'workers',flush=True)
    rows=Parallel(n_jobs=workers,prefer='threads',verbose=4,batch_size=1)(delayed(execute)(exe,cmd,folder) for cmd in jobs)
    assert [t[:4] for t in rows]==jobs
    text=''.join(' '.join(map(str,t))+'\n' for t in rows)
    f=ROOT/(name+'.counts')
    if make:
        assert not f.exists() or f.read_text()==text
        f.write_text(text)
    assert f.read_text()==text
    print(name,'totals',*[sum(t[k] for t in rows) for k in (4,5,6)],'seconds',round(time.monotonic()-start,3),flush=True)

if __name__=='__main__':main(sys.argv[1],'--make' in sys.argv)
