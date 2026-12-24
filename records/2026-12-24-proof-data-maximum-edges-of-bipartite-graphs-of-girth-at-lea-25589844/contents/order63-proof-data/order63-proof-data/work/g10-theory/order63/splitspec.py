"""splitspec.py SPEC LEAF_SECONDS RESULT.json [procs]: certified case split of one root given as an encoder input file (needs G10WORK)"""
import sys,json,os,time;sys.path.insert(0,'.')
import split
if __name__=='__main__':
    sp=open(sys.argv[1]).read();r=split.split_parallel(sp,int(sys.argv[4]) if len(sys.argv)>4 else 4,int(sys.argv[2]),os.environ['G10WORK'],lambda s:print(time.strftime('%H:%M:%S'),s,flush=True));print(r['rc'],r['verdict'],len(r.get('leaves',[])))
    if r['rc']==20: assert split.check(r,sp);json.dump(r,open(sys.argv[3],'w'));print('DONE, record checked')
