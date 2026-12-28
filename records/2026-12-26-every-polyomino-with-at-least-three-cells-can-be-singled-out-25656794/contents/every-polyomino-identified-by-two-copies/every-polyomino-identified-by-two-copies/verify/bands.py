"""Finite tests of the piece R of Lemma 8 on 40 parameter pairs."""
from math import isqrt
from check import check,connected

def build(L,H):
    check(L>=64 and L<=H<=L+3)
    q=isqrt(L-1)+1
    k=3*L+H-3
    groups=[]
    for row in range(3):
        for parity in range(2):
            xs=list(range(2*q+parity,L,2))
            groups.extend((row,xs[j:j+q]) for j in range(0,len(xs),q))
    G=len(groups)
    top=4*G+H+8*k
    width=L+2*q-2
    R={(x,y) for x in range(0,2*q,2) for y in range(top+1)}
    for j,(r,xs) in enumerate(groups):
        R.update((x,4*j+y) for x in range(width) for y in range(3) if (x,y)!=(xs[-1],r))
    return R,groups,width,top

def audit(L,H):
    k=3*L+H-3
    q=isqrt(L-1)+1
    R,groups,width,top=build(L,H)
    check(connected(R) and width<2*k and top+1<10*k)
    covered=set()
    for j,(r,xs) in enumerate(groups):
        h=xs[-1]
        for x in xs:
            c=h-x
            check((h,4*j+r) not in R)
            check(all((c+dx,4*j+dy) in R for dx in range(L) for dy in range(3) if (dx,dy)!=(x,r)))
            check(all((c,y) in R for y in range(4*j+3,4*j+H+8*k)))
            covered.add((x,r))
    check(covered=={(x,r) for x in range(2*q,L) for r in range(3)})
    # Check every horizontal and vertical forbidden rectangle with
    # a sliding scan, including the first k additional cells of the ray.
    R.update((0,-y) for y in range(1,k+1))
    row={}
    col={}
    for x,y in sorted(R):
        if (x,y+1) in R and (x,y+2) in R:
            row[x,y]=1+row.get((x-1,y),0)
            check(row[x,y]<L,'horizontal rectangle')
        if (x+1,y) in R and (x+2,y) in R:
            col[x,y]=1+col.get((x,y-1),0)
            check(col[x,y]<L,'vertical rectangle')
    print(f'checked L={L} H={H} k={k} groups={len(groups)} deletions={len(covered)} cells={len(R)-k}',flush=True)
if __name__=='__main__':
    for L in (64,65,80,81,82,100,121,160,225,256):
        for h in range(L,L+4):audit(L,h)
    print('BANDS OK: 40 parameter pairs, every translated deletion present, no target rectangle')
