"""Independent frame enumeration and arithmetic checks for the prime-order statement."""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
import json,math,os,tempfile,subprocess,sys
from pathlib import Path
from flint import arb,ctx,fmpz
here=Path(__file__).resolve().parent
lean=here.parent/'lean'
sys.path.insert(0,str(lean))
import scan
from chunks import cuts

def rates(bits=420,j5=3716,j6=4003,fee=501):
    ctx.prec=160
    g=arb(3).log()
    u=arb(2).log()
    t=(arb(4)/3).log()
    S=((-t/8).exp()+(-arb(12).log()/8).exp())/2
    for q,k,j,A,d in [(arb(35)/8,arb(5)/2,j5,arb(14)/5,2),(arb(4),arb(3),j6,arb(5)/2,4)]:
        j=arb(j)/10000
        score=2*(S*(q*(1-1/k**2)).sqrt()-1)/(q-1)
        assert score>j and j>arb(1)/3
        budget=2*q.log()+2*(q/(q-1)*q.log()-(q-1).log())-arb(483)/100
        envelope=arb(3*d).log()+budget
        assert envelope>0
        cost=A.log()+g/2+envelope+arb(4)/3*u+arb(fee)/1000*g
        if d==2:
            cost+=j/d*arb(512).log()
        assert cost<bits*u*(j-arb(1)/3)/d
        assert arb(fee)/1000>=arb(5)/2*j-arb(1)/2

def invalid(fn,*args):
    try:
        fn(*args)
    except AssertionError:
        return 1
    raise AssertionError('accepted mutation')

def boundaries():
    assert 10**12*6522**30 < 2**420 < 10**12*6523**30
    assert 142**2*10<6523*31<143**2*10 and 86**2*1000<6523*1156<87**2*1000
    assert 512*45**2>1000**2 and 22**2*1000>45*100**2 and 101**2*512>513*100**2
    assert 146**2*1000>2*(45+1010)*100**2 and (2*22+146)*4**3<100*5**3
    assert 3*5**3+2*5**3<=2*7**3
    for x,y,w in [(0,1,1),(1,0,1),(1,-1,0),(3*2**15,-2**6,2**11)]:
        assert x*x+y**5==w**3 and not (x*y*w and math.gcd(y,w)==1)
    assert 3**2+(-1)**5==2**3
    assert cuts[0]==0 and cuts[-1]==768 and all(a<b for a,b in zip(cuts,cuts[1:]))
    assert sorted(i for a,b in zip(cuts,cuts[1:]) for i in range(a+1,b+1))==list(range(1,769))
    blocks=[(k,math.factorial(k)) for k in [9,65,4097]]
    edges=[k+u for k in (9,65,4097,81,65**2,4097**2,2**24) for u in range(-3,4)]
    for p in [*range(1,1027),*edges]:
        trial=(p in (2,3,5,7)) or (p>=2 and any(p<=k*k and math.gcd(p,m)==1 for k,m in blocks))
        assert trial==(p<=4097**2 and fmpz(p).is_prime()==1)

def checkprime(c):
    if isinstance(c,int):
        assert 2<=c<=2**24 and fmpz(c).is_prime()==1
        return c
    p,a,fs=c
    assert 1<p<=2**140 and fmpz(p).is_prime()==1
    q=[checkprime(f) for f in fs]
    assert math.prod(q)==p-1 and pow(a,p-1,p)==1
    assert all(pow(a,(p-1)//r,p)!=1 for r in set(q))
    return p

def right_order(n,p):
    assert p>=2 and fmpz(p).is_prime()==1 and n%p==0 and n%(p*p)!=0

def verify_table(values,table):
    assert table and all(a[0]<b[0] for a,b in zip(table,table[1:]))
    hints=dict(table)
    block=math.factorial(1025)
    used=set()
    for n in values:
        assert 1<n<=2**140
        d=math.gcd(n,block)
        if d>1:
            q=min(int(a) for a,e in fmpz(d).factor())
            if n%(q*q):
                right_order(n,q)
                continue
        assert n in hints
        right_order(n,checkprime(hints[n]))
        used.add(n)
    assert used==set(hints)

def match(d,expected):
    assert d==expected

def main():
    rates();boundaries()
    count=0
    scripts=[here/s for s in ['scan.py','oracle.py','cross.py','stress.py']]+[lean/s for s in ['adapt.py','render.py','chunks.py','replay.py']]
    for script in scripts:
        res=subprocess.run([sys.executable,'-O',str(script)],capture_output=True)
        assert res.returncode!=0 and b'Verification requires assertions' in res.stderr
        count+=1
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        scan.run(420,int(os.environ.get('WORKERS','16')),tmp)
        R=tmp/'420'
        d=json.loads((R/'counts.json').read_bytes())
        expected=json.loads((here/'counts.json').read_bytes())
        match(d,expected)
        vals=sorted({r[0] for f in R.glob('points-*.json') for r in json.loads(f.read_bytes())['rows'][2]})
        assert scan.digest(vals)==d['height_hash']
    table=json.loads((lean/'primes.json').read_bytes())
    verify_table(vals,table)
    assert len(table)==24257
    mutations=invalid(rates,419)+invalid(rates,420,3718)+invalid(rates,420,3716,4004)
    mutations+=invalid(rates,420,3716,4003,500)
    mutations+=invalid(right_order,49,7)+invalid(right_order,15,15)+invalid(right_order,12,7)
    mutations+=invalid(match,dict(d,distinct=d['distinct']-1),expected)
    mutations+=invalid(match,dict(d,height_hash='0'*64),expected)
    p,a,children=next(c for n,c in table if isinstance(c,list))
    mutations+=invalid(checkprime,[p,1,children])+invalid(checkprime,[p,a,children[1:]])
    mutations+=invalid(verify_table,[table[0][0]],[[table[0][0],1]])
    assert mutations==12
    print(d['distinct'],'absolute Hessians,',len(table),'hints,',count,'optimized refusals,',mutations,'mutations rejected')
if __name__=='__main__':
    main()
