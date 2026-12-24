"""Complete squarefree blocks below the direct-search threshold. Worker tasks run exact C++ programs."""
if not __debug__:
    raise SystemExit('Assertions required')
import os,sys,time,hashlib,subprocess
from pathlib import Path
from joblib import Parallel,delayed
from widen import compile_one,ROOT,BUILD
LIMIT=1<<17
ROWS=((2,3,135),(1,2,135),(1,4,121),(2,5,121))

def tasks(name):
    for l,d,h in ROWS:
        j=1
        while j<LIMIT:
            step=min(800 if name=='pairs' else 455,max(1,j//5))
            stop=min(j+step,LIMIT)
            yield (l,d,h,j,stop-1,LIMIT)
            j=stop

def runpart(binary,base,args):
    f=base/('_'.join(map(str,args))+'.txt')
    if not f.exists():
        out=subprocess.run([binary,*map(str,args)],capture_output=True)
        if out.returncode:raise RuntimeError((args,out.returncode,out.stderr[:500]))
        part=f.with_suffix('.tmp')
        part.write_bytes(out.stdout)
        part.replace(f)
    lines=f.read_text().splitlines()
    assert lines[-1].startswith('C ')
    tags=tuple(map(int,lines.pop()[2:].split()))
    assert len(tags)==13 and tags[:6]==args and min(tags[6:])>=0 and tags[-1]==len(lines)
    assert tags[10]==tags[11]==0
    l,d,h,lo,hi,stop=args
    result=set()
    for line in lines:
        tag,b,n=line.split()
        b,n=int(b),int(n)
        assert tag=='P' and lo<=b<=hi and n>d and n%b**3==0
        assert n*b**3<=2**h
        if h==135:
            assert n*b*b<=2**123 and n<=2**121
        result.add((d,b,n))
    return tags,result

def run(name,make=False):
    t=time.monotonic()
    assert name in ('pairs','alternate')
    binary=compile_one(name)
    key=hashlib.sha256(binary.read_bytes()+Path(__file__).read_bytes()).hexdigest()[:16]
    base=BUILD/(name+'-'+key)
    base.mkdir(exist_ok=True)
    work=list(tasks(name))
    # Interleave the four rows so their longest tasks start first.
    work.sort(key=lambda a:(a[3],-a[2]))
    workers=int(os.environ.get('WORKERS','16'))
    assert 1<=workers<=16
    print(name,len(work),'blocks at',base,'workers',workers,flush=True)
    out=Parallel(n_jobs=workers,prefer='threads',verbose=4,batch_size=1)(delayed(runpart)(binary,base,a) for a in work)
    counts=sorted(u for u,w in out)
    labels=sorted(set().union(*(v for c,v in out)))
    assert sorted(work)==[a[:6] for a in counts]
    for ext,rows in [('counts',counts),('hits',labels)]:
        f=ROOT/(name+'.'+ext)
        body=''.join(' '.join(map(str,row))+'\n' for row in rows)
        if make:
            assert not f.exists() or body==f.read_text()
            f.write_text(body)
        assert f.read_text()==body
    totals=[sum(a[i] for a in counts) for i in range(6,13)]
    print(name,'totals',*totals,'distinct',len(labels),'seconds',round(time.monotonic()-t,3),flush=True)

if __name__=='__main__':run(sys.argv[1],'--make' in sys.argv)
