"""Replayable, checkpointed split over the squarefree part of the center."""
if not __debug__:
    raise SystemExit('Assertions required')
from pathlib import Path
from hashlib import sha256
import os,sys,subprocess,time,json
from joblib import Parallel,delayed
ROOT=Path(__file__).resolve().parent
BUILD=ROOT.parent/'scratch'/'binaries'
BITS=ROOT/'rows.txt'
def upper(l,h):
    r=1
    while r**6<2**h:r*=2
    return l*r
def jobs(program,split):
    assert program=='pairs'
    for row in BITS.read_text().splitlines():
        l,d,h=map(int,row.split())
        hi=upper(l,h)
        ends=sorted({0,hi}|{x-1 for x in (2,4,9,17,33,65,129,257,513,1025,2049,4097,6145,8193,12289,split,16385,24577,32769,65537,131073) if x<=hi})
        assert ends[0]==0 and ends[-1]==hi and hi<=500000
        for a,b in zip(ends,ends[1:]):
            yield (l,d,h,a+1,b,split)
def one(path,cmd,folder):
    key='_'.join(map(str,cmd))
    f=folder/(key+'.out')
    if not f.exists():
        tmp=f.with_suffix('.part')
        with tmp.open('w') as out:
            pr=subprocess.run([path,*map(str,cmd)],stdout=out)
        if pr.returncode:raise RuntimeError((pr.returncode,key))
        tmp.replace(f)
    return parse(f,cmd)
def parse(f,cmd):
    data=f.read_text().splitlines()
    assert data and data[-1].startswith('C ') and all(s.startswith('P ') for s in data[:-1])
    counts=tuple(map(int,data[-1].split()[1:]))
    assert counts[:6]==cmd and len(counts)==13 and min(counts[6:])>=0 and counts[-1]==len(data)-1
    hits=set()
    for rec in data[:-1]:
        b,N=map(int,rec.split()[1:])
        l,d,h,lo,hi,split=cmd
        assert lo<=b<=hi and d<N<=2**h
        hits.add((l,d,b,N))
    return counts,hits
def merge(results):
    rows=sorted(c for c,_ in results)
    assert len(rows)==len(set(c[:6] for c in rows))
    hits=set().union(*(v for c,v in results))
    return ''.join(' '.join(map(str,row))+'\n' for row in rows),''.join('%d %d %d %d\n'%r for r in sorted(hits))
def run(program,split,workers,make=False):
    t0=time.monotonic()
    assert 1<=workers<=16
    subprocess.run(['bash',ROOT/'compile.sh',program],check=True)
    binary=BUILD/program
    fp=sha256(binary.read_bytes()+BITS.read_bytes()+Path(__file__).read_bytes()).hexdigest()[:16]
    folder=ROOT.parent/'scratch'/('work-'+program+'-'+fp)
    folder.mkdir(exist_ok=True)
    tasks=sorted(jobs(program,split),key=lambda c:-c[2])
    print(program,len(tasks),'parts at',folder,'workers',workers,flush=True)
    def work(cmd):return one(binary,cmd,folder)
    results=Parallel(n_jobs=workers,backend='threading',verbose=4,batch_size=1)(delayed(work)(cmd) for cmd in tasks)
    rows,hits=merge(results)
    for ending,dat in [('counts',rows),('hits',hits)]:
        file=ROOT/(program+'.'+ending)
        if make:
            assert not file.exists() or file.read_text()==dat
            file.write_text(dat)
        assert file.read_text()==dat
    total=[sum(c[i] for c,_ in results) for i in range(6,13)]
    print(program,'totals',*total,'unique',len(hits.splitlines()),'seconds',round(time.monotonic()-t0,2),flush=True)
    print('sha256',sha256(rows.encode()).hexdigest(),sha256(hits.encode()).hexdigest(),flush=True)
if __name__=='__main__':
    name=sys.argv[1]
    run(name,16384,int(os.environ.get('WORKERS','16')),'--make' in sys.argv)
