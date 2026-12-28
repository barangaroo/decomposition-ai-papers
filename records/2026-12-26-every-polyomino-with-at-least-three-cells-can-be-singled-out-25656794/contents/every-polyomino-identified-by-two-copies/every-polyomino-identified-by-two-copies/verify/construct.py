"""Build an identifying frame for any polyomino (Theorem 1). Coordinates are Cartesian.
Run python3 construct.py '###/#.#/###' to obtain a sparse coordinate list.
No packages outside the standard library are required.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
from check import check, parse, norm, canonical, adj, connected, short_L

E,N,W,S=(1,0),(0,1),(-1,0),(0,-1)

def left(d):return -d[1],d[0]
def neg(d):return -d[0],-d[1]
def add(x,y,t=1):return (x[0]+y[0]*t,x[1]+y[1]*t)
def sub(x,y):return add(x,y,-1)
def line(a,d,n):return {add(a,d,t) for t in range(1,n+1)}
def move(p,d):return {add(z,d) for z in p}
def orientations(p):
    return {norm([(s*i,t*j) if not swap else (s*j,t*i) for i,j in p])
               for s,t,swap in product((-1,1),(-1,1),(False,True))}
def dims(p):
    return max(a for a,b in p)+1,max(b for a,b in p)+1

def matches(p,field,limit=0):
    """Enumerate all copies by exact cell coordinates."""
    out=set()
    for ori in orientations(p):
        a=ori[0]
        rest=sorted((sub(t,a) for t in ori if t!=a),key=lambda d:abs(d[0])+abs(d[1]),reverse=True)
        for t in field:
            if all(add(t,d) in field for d in rest):
                out.add(frozenset(move(ori,sub(t,a))))
                if limit and len(out)>=limit:return out
    return out

def front(p,d):
    k=max(x*d[0]+y*d[1] for x,y in p)
    return sorted((x,y) for x,y in p if x*d[0]+y*d[1]==k)

def depth(p,d):
    side=front(p,d)
    if len(side)>1:return 0
    z=side[0]
    h=z[0]*d[0]+z[1]*d[1]
    return next(i for i in range(len(p)+1)
                if sum(x*d[0]+y*d[1]==h-i for x,y in p)!=1)

def upright(p,a,d):
    """Put the chosen ray upward with first contact at the origin."""
    u=(d[1],-d[0])
    return {((x-a[0])*u[0]+(y-a[1])*u[1],(x-a[0])*d[0]+(y-a[1])*d[1]) for x,y in p}

def attach(p):
    # First maximize height, then the length of the initial singleton run.
    P=set(max(orientations(p),key=lambda s:(dims(s)[1],depth(s,N),s)))
    k=len(P)
    w,h=dims(P)
    v=front(P,N)[0]
    check(matches(P,P|line(v,N,k))=={frozenset(P)},'unsafe first ray',P)
    Q=P-{v}
    if not connected(Q):return upright(P,v,N),None
    def finish(R,u,d):
        A=upright(R,u,d)
        check(len(A)<=2*k and connected(A) and max(y for x,y in A)==0,'tip',P,A)
        check(not matches(P,A|line((0,0),N,k),1),'unsafe deletion',P,A)
        return upright(P,v,N),A
    if len(front(P,N))>1:return finish(Q,front(P,N)[1],N)
    if h==w:return finish(Q,front(Q,E)[0],E)
    if w>=3:
        for u in front(P,S):
            if matches(P,P|line(u,S,k),2)=={frozenset(P)}:return finish(Q,u,S)
        j=next(i for i in range(w) if i not in (v[0],w-1-v[0]))
        y=max(t for s,t in Q if s==j)
        R=Q|{(j,z) for z in range(y+1,h-1)}
        return finish(R,(j,h-2),N)
    # Both lateral directions in the two-column case are small to test.
    for d in E,W:
        for u in front(P,d):
            if u!=v and matches(P,P|line(u,d,k),2)=={frozenset(P)}:
                return finish(Q,u,d)
    raise ValueError(('no second port',P))

def cross_arms(p):
    for x,y in sorted(p):
        if all(a==x or b==y for a,b in p):
            return [sum((a-x)*d[0]+(b-y)*d[1]>0 for a,b in p) for d in (E,N,W,S)]
    return None

@lru_cache(maxsize=1)
def small():
    return {canonical(parse(a)):parse(b) for a,b in (s.split() for s in (Path(__file__).parent/'small.txt').read_text().splitlines())}

def steps(k,d,bent,stem=False,flip=False):
    e=left(d) if not flip else neg(left(d))
    block=[d,d,e,d,d,neg(e)] if bent else [d]*6
    return block*(k if stem else 5*k)+[d]*(2*k if stem else 2)

def run(start,steps):
    for d in steps:
        start=add(start,d)
        yield start

def mounted(tip,d,p):
    return {add(add(tip,left(d),x),d,1-y) for x,y in p}

def chain(p):
    k=len(p)
    bent=cross_arms(p) is not None
    U,exception=attach(p)
    v=(0,0)
    # The leftmost cell of the lowest row of U touches the rightmost
    # cell of the highest row of V. The seam is a single vertical edge.
    V=move(U,sub(add(front(U,S)[0],S),front(U,N)[-1]))
    B=U|V
    terms=[]
    for z in sorted(U):
        if not connected(U-{z}):continue
        terms.append(U-{z} if z!=v else exception)
    o=(0,0)
    special_stem=list(run(o,steps(k,S,bent,True)))
    block=mounted(special_stem[-1],S,B)
    special=set(special_stem)|block
    arms=[]
    junctions=[]
    slots=[]
    for d in E,N,W:
        arm=set()
        root=o
        e=left(d)
        runs=[]
        for piece in terms:
            link=list(run(root,steps(k,d,bent)))
            root=link[-1]
            stem=list(run(root,steps(k,e,bent,True)))
            tip=mounted(stem[-1],e,piece)
            arm.update(link,stem,tip)
            runs.append((root,stem,tip))
        link=list(run(root,steps(k,d,bent)))
        z=link[-1]
        arm.update(link)
        for u in (neg(e),e,d):arm.update(run(z,steps(k,u,bent,u==e,True)))
        arms.append(arm)
        junctions.append(z)
        slots.append(runs)
    F={o}|special|set.union(*arms)
    return dict(F=F,U=U,V=V,stem=special_stem,special=special,block=block,arms=arms,junctions=junctions,slots=slots,terms=terms,bent=bent)

def base_frame(p,trace=False):
    p=frozenset(p)
    check(connected(p),'input is not a polyomino')
    k=len(p)
    arms=cross_arms(p)
    if k<=2:return set(p),None
    if min(dims(norm(p)))==1:
        return ({(x,0) for x in range(k)}|{(0,y) for y in range(2*(k-1))}),None
    if canonical(p) in small():return set(small()[canonical(p)]),None
    if arms:
        nonzero=[x for x in arms if x]
        if len(nonzero)==2 and min(nonzero)==1:
            return short_L(max(nonzero))[1],None
    data=chain(p)
    return data['F'],data if trace else None

def seam(frame,p):
    # Each new terminal block has only one edge into the previous frame.
    u=max(front(frame,E),key=lambda q:q[1])
    v=min(front(p,W),key=lambda q:q[1])
    return move(p,sub(add(u,E),v))

def construct(p,trace=False,t=None):
    check(connected(p),'input is not a polyomino')
    k=len(p)
    if t is None:t=1 if k<=2 else 2
    check(isinstance(t,int) and t>=(1 if k<=2 else 2),'impossible count',k,t)
    if k<=2:return {(i,0) for i in range(k*t)},None
    F,data=base_frame(p,True)
    if data is None:
        for i in range(t-2):F.update(seam(F,p))
        return F,None
    k=len(p)
    width=max(x for x,y in F)
    O=data['arms'][0]
    single=set(data['stem'])|mounted(data['stem'][-1],S,data['U'])
    if trace:data['extra']=[]
    F=set(F)
    for i in range(1,t-1):
        w=(i*width,0)
        check(w in F and w in front(F,E),'outer tip',w)
        one=move(single,w)
        arm=move(O,w)
        if trace:data['extra'].append((w,one,arm))
        F.update(one,arm)
    check(len(F)<=100*t*k*k,'size')
    return F,data if trace else None

if __name__=='__main__':
    if len(sys.argv) not in (2,3):sys.exit("Usage: python3 construct.py '###/#.#/###' [COUNT]")
    p=parse(sys.argv[1])
    count=int(sys.argv[2]) if len(sys.argv)==3 else (1 if len(p)<3 else 2)
    F,data=construct(p,True,count)
    check(connected(F) and len(F)<=100*count*len(p)**2,'invalid output')
    print('target area',len(p),'frame area',len(F),'count',count,file=sys.stderr)
    print('x,y')
    for x,y in norm(F):print(f'{x},{y}')
