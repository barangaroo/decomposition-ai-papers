#!/usr/bin/env python3
"""maxsym.py DIR n e PAIR [TYPE ..] : for a degree pair with R = C (square cell, bounds symmetric): stronger form of maxroot.py.
The possible types of rows and of columns are the same list; order it as in maxroot.py.  Let a (b) be the place of the largest type that occurs among the rows (columns).  The transposed graph has the same degree
pair and exchanges a and b, so if any graph exists, one exists with a >= b.  In it a row of type T = type number a exists, and NO vertex of either side has a larger type.
So the LP for the other vertices may drop the larger types on both sides, and in the CNF the ball sum of every row AND every column is at most W(T).
Prints for each type (default: all that max_*.json leaves to SAT) whether the LP with an exact integer certificate excludes it.  Writes maxsym_n_n_e_PAIR.json."""
import os,sys
A1=sys.argv; D0,n0,e0,PK=A1[1],A1[2],A1[3],int(A1[4]); want=A1[5:]; sys.argv=['maxroot.py',D0,n0,n0,e0,str(PK),'0']
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'maxroot.py')).read().split("\nif __name__=='__main__':")[0])
if __name__=='__main__':
    R,C=json.load(open(f'gaps_{t}.json'))[PK]; assert sorted(R)==sorted(C) and m==n; names,row,A,rhs=table(tuple(R),tuple(C)); A=A.tocsc(); h=[rhs(k) for k in row]; ks=list(row)
    r=[i for i,q in enumerate(names) if q[0]=='row']; c=[i for i,q in enumerate(names) if q[0]=='col']; key={q:(wt(q[2]),q[1]) for q in names}
    assert {q[1:] for q in names if q[0]=='row'}=={q[1:] for q in names if q[0]=='col'}
    z=json.load(open(f'max_{t}_{PK}_0.json')); order=[o[2] for o in z['order']]; pos={f:i for i,f in enumerate(order)}; assert len(pos)==len(r)            # the order of maxroot.py, used for both sides
    todo=want or [o[2] for o in z['order'] if o[4] is None]; res=[]; left=0
    for f in todo:
        p=pos[f]; live=[i for i,q in enumerate(names) if pos[q[2]]<=p]; i=next(i for i in r if names[i][2]==f); hh=[int(a-b) for a,b in zip(h,A[:,[i]].toarray().ravel())]; y=farkas(row,A,hh,live)
        left+=y is None; print(f,'w',wt(f),'live types',len(live),'of',len(names),'->','excluded by LP' if y is not None else 'left',flush=True); res.append([f,wt(f),None if y is None else [[list(k),v] for k,v in zip(ks,y) if v]])
    json.dump(dict(R=R,types=res),open(f'maxsym_{t}_{PK}.json','w')); print('left to SAT',left,'of',len(todo))
