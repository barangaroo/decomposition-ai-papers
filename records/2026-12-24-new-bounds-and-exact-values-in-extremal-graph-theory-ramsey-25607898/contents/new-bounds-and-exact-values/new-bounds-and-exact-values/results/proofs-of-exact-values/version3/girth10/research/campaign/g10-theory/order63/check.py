"""Run referee_check.py (unchanged) on the order-63 files: check.py cell|sha FILE...   Builds a scratch directory with every prior cell under the name m_n.json:
cells/, the assumed bounds (marked assumed), and the results of order63/out. The only patch: table() gets the claimed value of the file, since these cells are outside exact_table.csv."""
import sys,os,json,tempfile,shutil
H=os.path.dirname(os.path.abspath(__file__));R=os.path.dirname(H);sys.path.insert(0,R);os.chdir(R)
import referee_check as C
mode,files=sys.argv[1],sys.argv[2:];T=tempfile.mkdtemp(prefix='o63_');old=C.table
for f in files:
    j=json.load(open(f));A={(a,b):v for a,b,v in j['assumed']};I={(a,b):v for a,b,v in j['inputs']}
    for a,b in j['prior']:
        p=f'cells/{a}_{b}.json';v=json.load(open(p))['ex'] if os.path.exists(p) else 999;w=min(v,A.get((a,b),999),I.get((a,b),999));assert w<999,(a,b)
        json.dump(dict(m=a,n=b,ex=w,complete=True),open(f'{T}/{a}_{b}.json','w'))
    g=f'{T}/x_{os.path.basename(f)}';shutil.copy(f,g);C.table=lambda j=j:{**old(),(j['m'],j['n']):(j['ex'],None)}
    print(f, 'assumed',j['assumed'],flush=True);(C.check_cell if mode=='cell' else C.check_sha)(g)
shutil.rmtree(T)
