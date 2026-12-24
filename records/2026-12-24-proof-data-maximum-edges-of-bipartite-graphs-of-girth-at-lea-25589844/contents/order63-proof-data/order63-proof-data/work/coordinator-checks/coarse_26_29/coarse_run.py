"""Run part of g8-e's coarse split of (26,29) at 94 edges (cell 26,8,92,3,1; PROOF5.md) in a chosen order.  Same encoder, certify function and CSV fields as runU.py.
Copy next to runU.py (research/campaign/g8-e/col4 at edc6d19 or newer, encoder files unchanged), then
  CAKE_HEAP=1500 WORK=<scratch> python3 coarse_run.py OUT.csv JOBS HALF START STEP
HALF = 0 or 1: the cases C[HALF::2].  START = index in that half to begin at.  STEP = 1 (upwards) or -1 (downwards); it runs to the end of the half in that direction.
LIMIT = seconds per case (environment, default 300).  A case that hits it gets a row TIMEOUT and is left for a finer split; it is tried again when the script is restarted.
Resumable: cases already verified in OUT.csv are skipped.  Rows are written as soon as a case ends."""
import csv, os, sys
out, J, H, A, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
sys.argv = ['runU.py', out, str(J), os.environ.get('LIMIT','300'), '26,8,92,3,1']
import runU, confU
from concurrent.futures import ProcessPoolExecutor, as_completed
if __name__ == '__main__':
    C = confU.cases(runU.M, runU.Y, mark=bool(runU.MK), smin=runU.SM); assert len(C) == 21897 and len({runU.name(c) for c in C}) == len(C)
    ok = {r['case'] for r in csv.DictReader(open(out)) if r['verdict'] == 's VERIFIED UNSAT'} if os.path.exists(out) else set()
    if not os.path.exists(out): open(out, 'w').write('cell,case,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    T = [c for c in C[H::2][A::D] if runU.name(c) not in ok]; print(len(T), 'to run', flush=True)
    with ProcessPoolExecutor(J) as p, open(out, 'a') as f:
        w = csv.writer(f, lineterminator='\n')
        for k, q in enumerate(as_completed([p.submit(runU.go, c) for c in T])):
            a, r = q.result(); w.writerow([runU.cell, a] + r); f.flush()
            if r[3] != 's VERIFIED UNSAT': print('NOT VERIFIED', a, r[2:], flush=True)
            if k % 200 == 0: print(k, 'done', flush=True)
    print('ALL OVER', flush=True)
