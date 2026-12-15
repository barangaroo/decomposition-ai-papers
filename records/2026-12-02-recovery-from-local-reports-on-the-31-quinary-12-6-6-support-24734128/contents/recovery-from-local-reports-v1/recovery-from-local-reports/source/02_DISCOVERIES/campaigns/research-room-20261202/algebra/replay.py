"""Independent physical Pauli support check for every minimum and erasure witness."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
import json
from pathlib import Path

here=Path(__file__).resolve().parent
lab=here.parents[3]

def echelon(rows, width):
    a=[r[:] for r in rows]
    piv=[]
    for j in range(width):
        i=len(piv)
        p=next((h for h in range(i,len(a)) if a[h][j]),None)
        if p is None: continue
        a[i],a[p]=a[p],a[i]
        c=pow(a[i][j],3,5)
        a[i]=[(c*x)%5 for x in a[i]]
        for h in range(i+1,len(a)):
            c=a[h][j]
            if c: a[h]=[(v-c*x)%5 for v,x in zip(a[h],a[i])]
        piv.append(j)
    return piv,a

def kernel(rows,n):
    p,a=echelon(rows,n)
    result=[]
    for f in set(range(n))-set(p):
        v=[0]*n;v[f]=1
        for i in reversed(range(len(p))):
            v[p[i]]=-sum(x*y for x,y in zip(a[i],v))%5
        result.append(v)
    return result

def stabilizers(G,H,phase):
    # Explicit rows, first twelve X exponents then twelve Z exponents.
    B=[[0]*6 for _ in range(6)]
    for v,(i,j) in zip(phase,combinations_with_replacement(range(6),2)):
        B[i][j]+=v
        B[j][i]+=v
    return [g+[v%5 for v in b]+[0]*6 for g,b in zip(G,B)]+[[0]*12+h for h in H]

def local(rows,A):
    constraints=[]
    for j in set(range(12))-set(A):
        for col in (j,12+j):
            constraints.append([r[col] for r in rows])
    return kernel(constraints,12)

def span(vectors):
    return len(echelon(vectors,12)[0])

def main():
    src=lab/'02_DISCOVERIES/results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json'
    phases=json.loads((lab/'02_DISCOVERIES/campaigns/discovery-web-20261201/formal/quadratic_phases.json').read_text())
    unph=json.loads((here/'witnesses.json').read_text())['classes']
    phased=json.loads((here/'phase_witnesses.json').read_text())
    robust=json.loads((here/'erasure_menus.json').read_text())
    classes=json.loads(src.read_text())['classes']
    six=list(combinations(range(12),6))
    totals=[Counter(),Counter()]
    nchecks=0
    for c in classes:
        k=c["name"]
        for j,Q in enumerate(([0]*21,phases[k])):
            s=stabilizers(c["G"],c["H"],Q)
            w=unph[k] if not j else phased[k]
            if j:
                dims=[len(local(s,A)) for A in six]
                if w["rank"]<12:
                    assert span([v for A in six for v in local(s,A)])==w["rank"]
                    totals[j][None]+=1
                else:
                    ids=w["basis_menu"]
                    assert sum(sorted(dims,reverse=True)[:len(ids)-1])<12
                    assert span([v for i in ids for v in local(s,six[i])])==12
                    totals[j][len(ids)]+=1
            else:
                ids=w["menu"]
                assert span([v for i in ids for v in local(s,six[i])])==12 and len(ids)==6
                totals[j][6]+=1
            root={0,1,2,3,4,7}
            star=[local(s,root|{a}) for a in range(12) if a not in root]
            assert span(sum(star,[]))==12
            for r,entry in robust[k].items():
                bases=[local(s,A) for A in entry["sites"]]
                assert all(len(b)==2 for b in bases)
                for keep in combinations(range(len(bases)),len(bases)-int(r)):
                    assert span([v for i in keep for v in bases[i]])==12
                    nchecks+=1
    print('Six-site minima, unphased and phased:',*totals)
    print('Universal seven-site star verified for 62 states.')
    print(nchecks,'exact punctured physical generator-rank checks passed.')

if __name__=='__main__':main()
