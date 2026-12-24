"""Run the two upper-neighbor searches at the cutoffs for W. No test of a fictitious symmetric lower term."""
if not __debug__:
    raise SystemExit("Assertions required")
import os,sys,subprocess,time,hashlib
from pathlib import Path
from joblib import Parallel, delayed
ROOT=Path(__file__).resolve().parent
CASES=((1,2,104),(1,4,104),(2,1,96),(2,3,96))
SPLITS={'pairs':500001,'alternate':14336}

def blocks(name):
    split=SPLITS[name]
    for l,d,h in CASES:
        lo=1
        while lo**6<=l**6*2**h:
            step=min(max(1,lo//2),600 if name=='pairs' else 417)
            if lo>=split:step=max(300,(lo-split)//5)
            hi=lo+step-1
            if lo<split:hi=min(hi,split-1)
            yield (l,d,h,lo,hi,split)
            lo=hi+1

def launch(binary,work,terms):
    f=work/('_'.join(map(str,terms))+'.out')
    if not f.exists():
        tmp=f.with_suffix('.tmp')
        with tmp.open('wb') as out:
            proc=subprocess.run([binary,*map(str,terms)],stdout=out)
        if proc.returncode!=0:
            raise RuntimeError((proc.returncode,terms))
        tmp.replace(f)
    parts=f.read_text().splitlines()
    line=parts.pop()
    assert line.startswith('C ')
    counts=tuple(map(int,line[2:].split()))
    assert len(counts)==13 and counts[:6]==terms and counts[-1]==len(parts)
    assert min(counts[6:])>=0
    l,d,h,start,end,split=terms
    assert end<split or start>=split
    if binary.name=='pairs':assert split>end and counts[10]==counts[11]==0
    hits=set()
    for part in parts:
        tag,b,N=part.split()
        assert tag=='P'
        b,N=int(b),int(N)
        assert d<N<=2**h and start<=b<=end
        if N%2:hits.add((d,b,N))
    return counts,hits

def compile_source(name):
    assert name in SPLITS
    path=ROOT.parent/'scratch'/'diameter'
    path.mkdir(exist_ok=True,parents=True)
    src=ROOT/'input'/(name+'.cpp')
    binary=path/name
    subprocess.run(['clang++','-std=c++20','-Wall','-Wextra','-Werror','-O3','-march=native','-fsanitize=undefined','-fsanitize-trap=all',src,'-o',binary],check=True)
    return binary

def replay(name,make=False):
    start=time.monotonic()
    assert name in SPLITS
    binary=compile_source(name)
    code=hashlib.sha256(binary.read_bytes()+Path(__file__).read_bytes()).hexdigest()[:16]
    path=binary.parent/(name+'-'+code)
    path.mkdir(exist_ok=True)
    cmds=list(blocks(name))
    workers=int(os.environ.get('WORKERS','16'))
    assert 1<=workers<=16
    print(name,len(cmds),'blocks',path,'workers',workers,flush=True)
    out=Parallel(n_jobs=workers,backend='threading',batch_size=1,verbose=4)(delayed(launch)(binary,path,cmd) for cmd in cmds)
    allhits=set().union(*(h for _,h in out))
    results=sorted(a for a,_ in out)
    assert sorted(cmds)==[a[:6] for a in results]
    for ext,data in [('counts',results),('hits',sorted(allhits))]:
        f=ROOT/(name+'.'+ext)
        body=''.join(' '.join(map(str,row))+'\n' for row in data)
        if make:
            assert not f.exists() or body==f.read_text()
            f.write_text(body)
        assert f.read_text()==body
    print(name,'counts',*[sum(rec[k] for rec in results) for k in range(6,13)],'distinct',len(allhits),'seconds',round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':replay(sys.argv[1],'--make' in sys.argv)
