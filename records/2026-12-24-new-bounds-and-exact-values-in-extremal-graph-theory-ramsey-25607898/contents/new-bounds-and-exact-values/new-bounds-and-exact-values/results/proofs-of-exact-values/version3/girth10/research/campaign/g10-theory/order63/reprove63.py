"""Second run of the SAT refutations of an order-63 file, with ../reprove.py unchanged: reprove63.py out/30_33_e91.json LOG.csv [--procs=4 ...]   (needs G10WORK; run from research/campaign/g10-theory)
Writes the priors (cells/, assumed.json, earlier results) as m_n.json into a scratch directory, as check.py does, and widens the bounds table to 62 columns."""
import sys,os,json,tempfile,shutil,runpy
sys.path.insert(0,'.');import chain
f=sys.argv[1];j=json.load(open(f));T=tempfile.mkdtemp(prefix='r63_');A={(a,b):v for a,b,v in j['assumed']};I={(a,b):v for a,b,v in j['inputs']}
for a,b in j['prior']:
    p=f'cells/{a}_{b}.json';v=json.load(open(p))['ex'] if os.path.exists(p) else 999
    json.dump(dict(m=a,n=b,ex=min(v,A.get((a,b),999),I.get((a,b),999))),open(f'{T}/{a}_{b}.json','w'))
shutil.copy(f,f'{T}/x_target.json');old=chain.bounds;chain.bounds=lambda c:old(c,j['m']+j['n'],62)
sys.argv=['reprove.py',f'{T}/x_target.json']+sys.argv[2:]
try: runpy.run_path('reprove.py',run_name='__main__')
finally: shutil.rmtree(T,ignore_errors=True)
