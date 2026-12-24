import sys,json,os
import pairs as Q
from multiprocessing import Pool
if __name__=='__main__':
    jobs=int(sys.argv[2])
    with Pool(jobs) as P:
        r=Q.prove((27,31,82,{2:11,3:20},{2:4,3:18,4:5}),P,jobs,1200,14000,sys.argv[1])
    if r: open(Q.OUT,'a').write(json.dumps(r)+'\n');print('REFUTED',len(r['refuted']),r['final_live'],flush=True)
    else: print('OPEN',flush=True)
