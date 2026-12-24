"""Small direct controls, an injected positive case, modular boundaries and table damage."""
if not __debug__:
    raise SystemExit("Assertions required")
from verify import ROOT,SWITCH,read,check,cases
from widen import compile_one
from margins import calculation,w,Z0
from math import isqrt,gcd
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil,subprocess,sys
def negative_tests(td):
    tables=['classes.txt','pairs.counts','alternate.counts','pairs.hits','alternate.hits',
            'rough.counts','stepwise.counts','tests.txt','primes.txt']
    for k in tables:shutil.copy(ROOT/k,td/k)
    check(td)
    def bad(k,new):
        target=td/k
        orig=target.read_text()
        assert orig!=new
        target.write_text(new)
        try:check(td)
        except (AssertionError,KeyError):pass
        else:raise AssertionError(k)
        target.write_text(orig)
    for k in tables:bad(k,(td/k).read_text().split('\n',1)[1])
    f='tests.txt'
    lines=(td/f).read_text().splitlines()
    lines[0]=lines[0].rsplit(' ',1)[0]+' 1'
    bad(f,'\n'.join(lines)+'\n')
    for f in ('lattice.py','direct.py','widen.py','stress.py','verify.py','independent.py',
              'margins.py','input/bounds.py','input/cutoff.py'):
        err=subprocess.run([sys.executable,'-O',ROOT/f],capture_output=True)
        assert err.returncode and b'assertions required' in err.stderr.lower()
    print('Ten damaged tables and nine optimized checks rejected')
def residues():
    terms=cases()
    for s,r,i,a,b,d,f in terms:
        for x in range(r or 4,3*32*9*25+1,4):
            n=x+i
            if any(any(u%p==0 and u%(p*p)!=0 for p in (2,3,5)) for u in [x,x+s,x+5]):continue
            assert gcd(n,d)==1
            if not f:assert n%3!=0
            if b-a==4:assert (n+a)%4==(n+b)%4==0
            if n%2:assert b-a==4 or (a*b)%2==(n+a)*(n+b)%2==0
            elif n%8==4:assert (n+a)*(n+b)%8==0
            else:assert (n+a)*(n+b)%8==4
    for row in Z0:
        calculation(row)
        for p in (2,3):
            for lo,hi,orders in w.frequencies(p):
                for i,k in enumerate(orders):
                    if k==1:continue
                    for cap in (w.Q(1,2),w.Q(1),w.Q(3,2)):
                        end=w.value(p,orders,i,cap)
                        for j in range(31):assert w.value(p,orders,i,j*cap/30)>=j*end/30
    for k in (1,2,4095,4096,4097,SWITCH-1,SWITCH,SWITCH+1):
        cut=min(2**121,2**123//(k*k),2**135//(k**3))
        if k<4096:assert cut==min(2**121,2**123//(k*k))
        if k>=SWITCH:assert cut==2**135//(k**3)
        if k<4096:continue
        q,r=divmod(2**120,k**3)
        assert q*32768+(r*32768)//k**3==2**135//k**3
    print('Small prime residues, defect interpolation and cutoff endpoints checked')
def small():
    # Every powerful n below the cap is u^2 v^3 and conversely.
    cap=2**35
    dense={v**3*u*u for v in range(1,4097) for u in range(1,isqrt((cap+5)//v**3)+1)}
    twice=dense|{2*u for u in dense}
    # The direct and lattice controls intentionally overlap.
    cases4=cases()
    labels=set()
    tally={g:0 for g in range(2,6)}
    triples=set()
    for k in range(1,65):
        if any(k%(u*u)==0 for u in range(2,9)):continue
        for j in range(1,isqrt(cap)//k**3+1):
            n=k**3*j**2
            for g in range(2,6):
                if gcd(n,g)>1:continue
                if n>g and n+g in (twice if g%2 else dense):
                    if g==2 and (k%4!=3 or k%3==0):continue
                    if g==3 and (k%4!=1 or n%4!=1):continue
                    labels.add((g,k,n))
                if g<=3 and n%3==0:continue
                for s,r,i,a,b,d,f in cases4:
                    if d!=g or (n-i)%4!=r or n<=i:continue
                    if n>g:tally[g]+=1
                    if n+a in dense and n+b in dense:triples.add((n-i,s))
    assert triples=={(4,4)}
    for m in ('pairs','alternate'):
        disk={(g,k,n) for g,k,n in read(ROOT/(m+'.hits')) if k<=64 and n*k**3<=cap}
        assert disk==labels,(m,sorted(disk^labels)[:10])
    print('35-bit pilot',len(labels),'pair labels, direct controls',tally)
    return tally
def tail(td,tally):
    for version,key in (('rough','n<=d'),('stepwise','n<=gap')):
        exe=compile_one(version)
        for g,t in tally.items():
            lines=subprocess.check_output([exe,'1','64',str(g),'35'],text=True).splitlines()
            assert len(lines)==1
            r=list(map(int,lines[0].split()))
            assert r[:5]==[1,64,g,35,t] and r[-1]==0
        # Add the boundary value to both direct programs and recover the witness.
        code=(ROOT/(version+'.cpp')).read_text()
        assert code.count(key)==1
        temp=td/(version+'.cpp')
        temp.write_text(code.replace(key,'(n!=4&&'+key+')'))
        alt=td/version
        subprocess.run(['clang++','-std=c++20','-O2','-fsanitize=undefined','-fsanitize-trap=all',temp,'-o',alt],check=True)
        lines=subprocess.check_output([alt,'1','64','5','35'],text=True).splitlines()
        assert len(lines)==2 and lines[0]=='H 5 1 2' and lines[1].split()[-1]=='1'
    print('Both enlarged controls recover 4,8,9')
if __name__=='__main__':
    with TemporaryDirectory() as f:
        td=Path(f)
        negative_tests(td)
        residues()
        tail(td,small())
