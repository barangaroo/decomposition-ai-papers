"""cake_lpr-verified proofs for the 31 instances -> pbd22_33_proofs.csv"""
import json,sys,os,csv,subprocess,tempfile,hashlib,shutil,time
import sattype as Q; from pbd22_33_sat import enc,S
from multiprocessing import Pool
B=os.path.abspath('../../f42-work/bin')+'/'
def go(x):
    i,T=x; txt=Q.text(enc(T)[0]); h=hashlib.sha256(txt.encode()).hexdigest(); d=tempfile.mkdtemp(dir=S); open(d+'/f.cnf','w').write(txt); t=time.time()
    subprocess.run(['bash','-c',f'cd {d}; mkfifo p1 p2; ({B}cadical -q -n -t 900 f.cnf --lrat --binary=false p1 >o; echo $? >rc)& (tee p2 <p1 | sha256sum | cut -d" " -f1 >ps)& {B}cake_lpr f.cnf p2 >c 2>&1; wait'],stderr=subprocess.DEVNULL)
    r=[i,json.dumps(T),h,open(d+'/ps').read().strip(),open(d+'/c').read().strip().splitlines()[-1],round(time.time()-t,1)]; shutil.rmtree(d); return r
if __name__=='__main__':
    C=json.load(open(S+'pbd/c113.json')); w=csv.writer(open('pbd22_33_proofs.csv','w')); w.writerow('i,configuration,cnf_sha,proof_sha,verdict,seconds'.split(','))
    with Pool(int(sys.argv[1])) as p: R=sorted(p.imap_unordered(go,enumerate(C)),key=lambda r:r[0])
    w.writerows(R); print(len(R),sum(r[4]=='s VERIFIED UNSAT' for r in R),'verified')
