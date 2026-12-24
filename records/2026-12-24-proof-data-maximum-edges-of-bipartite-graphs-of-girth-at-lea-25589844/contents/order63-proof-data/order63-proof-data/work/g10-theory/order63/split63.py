"""Case split of one root of (31,32)@91 with split.py (both unchanged): split63.py BASE.json ROOT LEAF_SECONDS RESULT.json [procs]      (needs G10WORK)"""
import sys,json,os,time;sys.path.insert(0,'.');sys.path.insert(0,'order63')
import shard63 as Z,split
if __name__=='__main__':
    B=json.load(open(sys.argv[1]));i=int(sys.argv[2]);c=Z.cell();L=c.live({x['config'] for x in B['sat']});print('after',len(B['sat']),'live',len(L),Z.H(L)[:16],flush=True);assert i in L
    sp=c.spec(i,L);r=split.split_parallel(sp,int(sys.argv[5]) if len(sys.argv)>5 else 4,int(sys.argv[3]),Z.W,lambda s:print(time.strftime('%H:%M:%S'),s,flush=True));print(r['rc'],r['verdict'],len(r.get('leaves',[])))
    if r['rc']==20: r.pop('rc');z=dict(side=0,config=i,after=len(B['sat']),**r);assert split.check(z,sp);json.dump(z,open(sys.argv[4],'w'));print('DONE, record checked')
