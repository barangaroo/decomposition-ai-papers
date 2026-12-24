"""Independent boundary, mutation and direct rational tests of the path inequality."""
if not __debug__:
    raise RuntimeError("Do not run the stress test with assertions disabled")
from fractions import Fraction as F
from pathlib import Path
import itertools, math, random, subprocess, sys, tempfile
import rational

def direct(length,entry,qs,z,y,terminal_averages):
    # Return the actual trace test surplus plus the lower estimate. Take z=0
    # or 2z-z^2 a rational square, so the AM-GM step can be tested directly.
    nlow=length-1
    it=iter(F(i,65536) for i in entry)
    v=[[next(it) for _ in range(nlow)] for _ in range(nlow)]
    ends=[[next(it) for _ in range(length+1)] for _ in [0,1]]
    mat=[[y[0]*t for t in ends[0][2:]]]+v+[[y[1]*t for t in ends[1][2:]]]
    w=[r*r for r in qs]
    # Actual terminal columns are accounted for by the transferred surplus.
    lower=actual=F(0)
    for j in range(nlow):
        actual+=2*mat[j+1][j]-2*z*sum(row[j] for row in mat)
        actual-=3-4*z+z*z-qs[j]-qs[j+1]
        lower+=2*v[j][j]-2*z*sum(row[j] for row in v)-(3-4*z+z*z)
    for k in range(length):
        actual-=w[k]*sum((a-b)**2 for a,b in zip(mat[k],mat[k+1]))
    for u,h in zip(y,terminal_averages):
        assert u>0 and h>0
    padded=[[F(0)]*nlow]+v+[[F(0)]*nlow]
    for k,r in enumerate(qs):
        lower+=2*r-r*r*sum((a-b)**2 for a,b in zip(padded[k],padded[k+1]))
    g=2*z-z*z
    root=F(math.isqrt(g.numerator),math.isqrt(g.denominator))
    assert root**2==g
    for s,(b,u,*t) in enumerate(ends):
        f=-1 if s else 0
        j=-2 if s else 1
        a=qs[f]; w0=w[f]; D=terminal_averages[s]/y[s]; k=1/y[s]
        actual-=(D-w0)*sum(h*h for h in mat[f])
        actual+=(1-a)*((k-1)*a-1)/k+(w0-D/k)**2/D+(1-w0)*z*z/D
        actual+=(w0-z)**2*(1/(w0+w[j])-1/D)
        lower+=-w0+2*b*(w0-z)-b*b*(w0+w[j])
        lower+=y[s]*(-1-w0+2*u*a*root+2*w0*sum(h*h2 for h,h2 in zip(t,v[f]))-2*z*sum(t))
    assert actual>=lower
    return actual,lower

def first_box(file,length,slab):
    # Follow the extreme left branch by rational bisection.
    cap=(458751//max(7,length+1))+1
    bounds=[[F(cap*slab//4,458752),F(cap*(slab+1)//4,458752)]]+[[F(1,2),F(1)] for i in range(length)]
    text=file.read_text().splitlines()
    for j,line in enumerate(text):
        if line.startswith('C '):
            return bounds,list(map(int,line.split()[1:])),text,j
        u=int(line)
        bounds[u][1]=F((sum(bounds[u])*458752)//2,458752)
    raise AssertionError("missing leaf")
def rejected(base,folder,lines,l,s,why):
    test=folder/(why+'.txt')
    test.write_text('\n'.join(lines)+'\n')
    ret=subprocess.run([str(base/'vertices'),str(test),str(l),str(s)],capture_output=True)
    assert ret.returncode==1 and b'invalid path' in ret.stderr, (why,ret)
    try:rational.part(test,l,s)
    except (AssertionError,ValueError,IndexError,StopIteration):return
    raise AssertionError("mutation accepted: "+why)

def check(base):
    rng=random.Random(271828)
    inequalities=mutations=0
    with tempfile.TemporaryDirectory() as folder:
        folder=Path(folder)
        for l in range(2,11):
            bounds,coeff,lines,index=first_box(base/f'{l}-0.txt',l,0)
            assert bounds[0][0]==0
            for edge in [0,1]:
                for t in [3,4,19]:
                    _,value=direct(l,coeff,[u[edge] for u in bounds[1:]],F(0),[F(1,t),F(1,t+1)],[F(7,13),F(3,4)])
                    assert value>0
                    inequalities+=1
            for _ in range(8):
                # Synthetic trials include negative tangent gaps, identical endpoint
                # low vertices at L=2, and three interior choices of z.
                q=[F(rng.randint(5,10),10) for i in range(l)]
                z=rng.choice([F(1,13),F(2,17),F(2,37)])
                direct(l,coeff,q,z,[F(1,3),F(1,6)],[F(1),F(2,3)])
                inequalities+=1
            # Destroy a whole trial potential, leaving every format rule intact.
            bad=lines.copy();bad[index]='C '+' '.join(['0']*len(coeff))
            rejected(base,folder,bad,l,0,'zero-'+str(l));mutations+=1
        l=2
        bounds,coeff,lines,index=first_box(base/'2-0.txt',2,0)
        cases={
            'dropped':lines[:-1], 'duplicate':lines+lines[-1:],
            'bad-axis':['3']+lines[1:], 'sign':['-1']+lines[1:],
            'midpoint':['0']*26+lines,'spurious':['C 1']+lines[1:],
            'missing-path':[], 'shifted':lines[index:],
        }
        # Check the reference table first to ensure these are rejected as mutations.
        assert rational.part(base/'2-0.txt',2,0)==22
        assert subprocess.run([str(base/'vertices'),str(base/'2-0.txt'),'2','0']).returncode==0
        for name,delta in [('negative',{0:-1}),('row-cap',{0:65*65536}),
                           ('norm',{2:65536,3:65536}),('beta',{1:65537}),
                           ('zero-v',{0:0}),('bad-tau',{5:65536,6:2}),
                           ('tangent',{1:65536,4:65536})]:
            f=coeff.copy()
            for j,val in delta.items():f[j]=val
            bad=lines.copy()
            bad[index]='C '+' '.join(map(str,f))
            cases[name]=bad
        for k,lines in cases.items():
            rejected(base,folder,lines,2,0,k);mutations+=1
    assert mutations==24 and inequalities==126
    for name in ['rational.py','stress.py']:
        proc=subprocess.run([sys.executable,'-O',str(Path(__file__).with_name(name)),str(base)],capture_output=True)
        assert proc.returncode!=0 and b'RuntimeError' in proc.stderr and b'assertions' in proc.stderr
    print('direct rational comparisons',inequalities,'mutations rejected by both',mutations,'optimization refusals 2')
if __name__=='__main__':
    check(Path(sys.argv[1]))
