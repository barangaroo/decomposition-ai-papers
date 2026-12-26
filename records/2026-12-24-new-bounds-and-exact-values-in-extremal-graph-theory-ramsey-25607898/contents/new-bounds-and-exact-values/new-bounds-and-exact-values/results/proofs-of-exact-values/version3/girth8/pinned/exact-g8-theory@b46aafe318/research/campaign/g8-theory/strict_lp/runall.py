"""LP with strictly proved bounds only, cell after cell; a finished cell improves the bound for the next ones.  B = strictB.csv (m,n,ub)"""
import csv,os,subprocess,sys
B={(int(r['m']),int(r['n'])):int(r['ub']) for r in csv.DictReader(open(sys.argv[1]))}
for a in sys.argv[2:]:
    m,n=map(int,a.split(','))
    f='in_%d_%d.csv'%(m,n)
    def u():      # bound now, deletion closed
        open(f,'w').write('m,n,ex_at_most\n'+''.join('%d,%d,%d\n'%(*k,v) for k,v in sorted(B.items()))); return int(subprocess.run([sys.executable,'-c','import bounds;print(bounds.u(%d,%d))'%(m,n)],env={**os.environ,'G8BOUNDS':f},capture_output=True,text=True).stdout)
    e=u(); B.pop((m,n),None); u()
    r=subprocess.run([sys.executable,'shard.py',str(m),str(n),str(e),'0','1','2'],env={**os.environ,'G8BOUNDS':f,'OMP_NUM_THREADS':'1'},capture_output=True,text=True)
    left=open('left_%d_%d_%d.shard_0_1.txt'%(m,n,e)).read().strip().splitlines() if r.returncode==0 else [r.stderr[-300:]]
    ok=left[-1].endswith(' 0 left'); print((m,n),'@',e,left[-1] if r.returncode==0 else 'ERROR',flush=True)
    for x in left[:-1][:6]: print('    ',x,flush=True)
    B[m,n]=e-1 if ok else e
print('END')
