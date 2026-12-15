"""Test whether nine check queries alone can cover all message frequencies."""
from itertools import product,combinations
from pathlib import Path
import json
import subprocess
import sys
import numpy as np
from construct import HERE, DATA


def main(binary):
    items = json.loads(DATA.read_text())['classes']
    pts = np.array([v for v in product(range(5),repeat=6) if next((x for x in v if x),0)==1])
    pg2 = np.array([v for v in product(range(5),repeat=3) if next((x for x in v if x),0)==1])
    rows_by_class={}
    lines=[]
    for item in items:
        c=item['id']
        words=(pts@np.array(item['G']))%5
        rows=pts[np.count_nonzero(words,axis=1)==6]
        rows_by_class[c]=rows
        lines.append(f"{c} {len(rows)}")
        lines.extend(' '.join(map(str,row)) for row in rows)
    cp=subprocess.run([binary],input='\n'.join(lines)+'\n',check=True,text=True,capture_output=True)
    counts={}
    example=None
    for line in cp.stdout.splitlines():
        parts=line.split(); kind,c=parts[:2]; c=int(c)
        if kind=='class':
            counts[c]=[int(parts[3]),int(parts[5]),0,0,0]
            continue
        ids=list(map(int,parts[2:]))
        R=rows_by_class[c][ids]
        # Sum over all possible nonzero restriction functionals on this plane.
        # Any three columns which span its dual yield the linear form coordinates.
        for abc in combinations(range(6),3):
            W=R[:,abc]
            if all(np.any(W@d%5!=0) for d in pg2):
                break
        else:
            raise AssertionError("purported plane rank below three")
        match=(W@pg2.T)%5==0
        if not np.all(np.any(match,axis=0)):
            continue
        counts[c][2]+=1
        for sub in combinations(range(len(R)),9):
            if np.all(np.any(match[list(sub)],axis=0)):
                counts[c][3]+=1
                # Retrieve dual check normals associated with these primal zero-pattern queries.
                G=np.array(items[c]['G']);H=np.array(items[c]['H'])
                dual_words=(pts@H)%5
                eq=[]
                for i in sub:
                    complement=np.flatnonzero(R[i]@G%5)
                    active=pts[np.all(dual_words[:,complement]==0,axis=1)]
                    assert len(active)==1
                    eq.append(active[0])
                EQ=np.array(eq)
                weights=np.count_nonzero(pts@EQ.T%5,axis=1)
                dist=int(np.min(weights))
                assert dist==2
                if c==16 and example is None:
                    checks=[[int(j)+1 for j in np.flatnonzero(R[i]@G%5==0)] for i in sub]
                    eq_rows=EQ@H%5
                    target=pts[np.flatnonzero(weights==2)[0]]
                    # Solve H w = target to find a physical shift with this syndrome.
                    from construct import inverse
                    for support in combinations(range(12),6):
                        hg=inverse(H[:,support])
                        if hg is not None:break
                    w=np.zeros(12,dtype=int)
                    w[list(support)]=hg@target%5
                    changed=np.flatnonzero(eq_rows@w%5)
                    assert len(changed)==2
                    example={"support":"M_16","nine_singular_marginals":checks,
                             "uniform_coset_shift":w.tolist(),"changed_query_positions":(changed+1).tolist()}
                if dist>=3:
                    counts[c][4]+=1
    (HERE/"two-report-collision.json").write_text(json.dumps(example,indent=2)+"\n")
    print("id,max_points_per_plane,planes_with_nine,covering_planes,covering_nines,robust_nines")
    for i,vals in counts.items(): print(i,*vals,sep=',')

if __name__=='__main__': main(sys.argv[1])
