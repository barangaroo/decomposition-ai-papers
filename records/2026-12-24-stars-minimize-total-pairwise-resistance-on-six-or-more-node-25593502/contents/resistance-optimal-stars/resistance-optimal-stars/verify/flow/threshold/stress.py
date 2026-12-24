"""Try to invalidate both certificate formats and rederive the local inequalities."""
if not __debug__:
    raise RuntimeError("Assertions required")
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
from math import isqrt
import json,random,shutil,subprocess,sys
import check_shares,rational

def must_reject(f,*args):
    try:f(*args)
    except (AssertionError,ValueError,StopIteration,IndexError):return
    raise AssertionError("mutation not rejected")

def trial(values,r,z,deg,x,small):
    # Evaluate the trace columns themselves, then the claimed lower bound.
    a,b=(F(23,25),F(43,50)) if small else (F(1),F(1))
    L=len(r)
    m=L-1
    q=[v-(1-v*v)/88 for v in r]
    w=[v*v for v in r]
    h=iter(F(n,65536) for n in values)
    V=[[next(h) for _ in range(m)] for _ in range(m)]
    ends=[(next(h),next(h),[next(h) for _ in range(m)]) for _ in (0,1)]
    assert next(h,None) is None
    t0,t1=[[a*v/deg[s] for v in ends[s][2]] for s in range(2)]
    full=[t0]+V+[t1]
    zero=[[F(0)]*m]+V+[[F(0)]*m]
    A=(1-z)**2+2*b*(1-z)
    diag=2*sum(row[j] for j,row in enumerate(V))
    actual=diag-2*z*sum(map(sum,full))-m*A
    actual+=b*sum(q[i]+q[i+1] for i in range(m))
    lower=diag-2*z*sum(map(sum,V))-m*A+2*b*sum(q)
    for i,current in enumerate(w):
        actual-=current*sum((u-v)**2 for u,v in zip(full[i],full[i+1]))
        lower-=current*sum((u-v)**2 for u,v in zip(zero[i],zero[i+1]))
    g=2*a*z-z*z
    root=F(isqrt(g.numerator),isqrt(g.denominator))
    assert root*root==g
    for s,(beta,norm,tau) in enumerate(ends):
        j=0 if not s else -1
        near=1 if not s else -2
        u=F(1,deg[s]);D=x[s]/u
        actual-=(D-w[j])*sum(t*t for t in full[j])
        actual+=b*q[j]-a*a*(1-u)*w[j]+u*(2*a*(1-2*z)-A+z*z)
        actual+=(a*a*(w[j]-x[s])**2+z*z*(1-w[j]))/D
        actual+=(a*w[j]-z)**2*(1/(w[j]+w[near])-1/D)
        lower+=-a*a*w[j]+2*beta*(a*w[j]-z)-beta*beta*(w[j]+w[near])
        P=-1+2*(a-1)*(1-2*z)-2*(b-1)*(1-z)
        lower+=u*(P-a*a*w[j]+2*a*norm*r[j]*root
                  +2*a*sum(t*(w[j]*v-z) for t,v in zip(tau,V[j])))
    assert actual>=lower
    return lower

def paths(base,tmp):
    mutations=direct=0
    rnd=random.Random(456784)
    for l in range(2,11):
        for part in range(4+(l<=6)+(l<=7)):
            file=base/f'{l}-{part}.txt'
            rows=file.read_text().splitlines()
            k=next(i for i,r in enumerate(rows) if r.startswith('C '))
            trial_data=list(map(int,rows[k].split()[1:]))
            for t in (4,5,7,23):
                z=F(2,1+t*t)*(F(23,25) if part>=4 else 1)
                trial(trial_data,[F(rnd.randint(53,100),100) for _ in range(l)],
                      z,[3,13],[F(5,7),F(7,10)],part>=4)
                direct+=1
            if part==0:
                val=trial(trial_data,[F(49,100)]*l,F(0),[3,4],[F(1,2),F(4,7)],False)
                assert val>0
                direct+=1
            bad=rows[:]
            bad[k]='C '+' '.join('0' for _ in trial_data)
            corrupt=[bad]
            if l==2 and part in (0,4):
                corrupt.extend((rows[:-1],rows+rows[-1:],['3']+rows,[],['x']+rows[1:]))
                for item in ([65*65536],[-1],[1,65537],[1,0,65536,1]):
                    mod=rows.copy()
                    mod[k]='C '+' '.join(map(str,item+trial_data[len(item):]))
                    corrupt.append(mod)
            for variant in corrupt:
                f=tmp/'broken.txt'
                f.write_text(''.join(line+'\n' for line in variant))
                must_reject(rational.part,f,l,part)
                cp=subprocess.run([str(base/'vertices'),str(f),str(l),str(part)],capture_output=True)
                assert cp.returncode==1 and b'invalid path' in cp.stderr
                mutations+=1
    assert mutations==65 and direct==197
    print('trace recomputations',direct,'rejected paths',mutations)

def shares(base,tmp):
    private=tmp/'graphs'
    shutil.copytree(base,private,ignore=lambda d,files:[s for s in files if not s.endswith('.json')])
    rows=check_shares.match(private)
    n,edges,form=next(r for r in rows if r[2] and r[2]!='cycle')
    # An unsubdivided negative cone must be rejected.
    must_reject(check_shares.verify,n,edges,None)
    must_reject(check_shares.verify,n,edges,[0,0,None,None])
    must_reject(check_shares.verify,n,edges,[0,len(edges),None,None])
    path=next(private.glob('g-5-6-*.json'))
    contents=json.loads(path.read_text())
    path.unlink()
    must_reject(check_shares.match,private)
    contents['edges'][0]=contents['edges'][1]
    path.write_text(json.dumps(contents))
    must_reject(check_shares.match,private)
    print('rejected graph mutations',5)

def constants():
    assert 10**45*5**88>7**45*6**88 and 10*25<7*36
    assert 24**45*4<25**45 and F(88,45)*F(43,45)*F(24,25)>F(7,4)
    assert 53**45>8*50**45
    for n,m,c,G in [(5,6,253,250),(6,7,635,630),(6,8,639,630)]:
        assert c**45*n**2>G**45*m**2
    for m,u,v in [(1,4,52),(2,8,104),(3,10,163)]:
        cost=F(u,100);rt=F(v,100)
        assert 4*m*(F(m,9)-cost-cost**2)>rt**2
        def value(z):
            t=F(49,100)+F(3,10)*z
            s=t*t
            f=t-(1-s)/88-(2*s+1)/3
            return m*(f-2*s/3)+cost*(2-m*s-2*z-(3-m)*(F(9,50)+z))+rt*(s+z*z)
        c=value(F(0));b=(value(F(1))-value(F(-1)))/2;a=value(F(1))-b-c
        assert a>0 and b**2<4*a*c
    print('exact exponent comparisons and terminal discriminants checked')

def main(paths_dir,shares_dir):
    constants()
    with TemporaryDirectory() as tmp:
        paths(paths_dir,Path(tmp))
        shares(shares_dir,Path(tmp))
    files=sorted(Path(__file__).parent.glob('*.py'))
    for p in files:
        child=subprocess.run([sys.executable,'-O',str(p)],capture_output=True)
        assert child.returncode and b'RuntimeError' in child.stderr
    print('optimization refusals',len(files))
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
