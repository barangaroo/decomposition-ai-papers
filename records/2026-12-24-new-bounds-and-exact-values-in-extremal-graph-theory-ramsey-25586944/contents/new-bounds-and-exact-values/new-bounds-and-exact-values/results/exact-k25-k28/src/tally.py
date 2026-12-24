# tally verified cubes per case.
# Working helper: it reads the solver/checker logs of the original run (LOGDIR, not part of this archive;
# the per-formula verdicts are summarised in ../AUDIT). Exits with status 1 unless every case is complete.
import glob, re, os, sys
LOGDIR=os.environ.get('LOGDIR','logs')
L={}
for f in glob.glob(os.path.join(LOGDIR,'res*.txt'))+glob.glob(os.path.join(LOGDIR,'test_ii4.txt')):
    for l in open(f):
        nm=l.split()[0]
        import re as _re
        m=_re.match(r'(c[a-zA-Z0-9]*?_)(\d+)$',nm)
        if m: nm=m.group(1)+str(int(m.group(2)))
        ok=('s UNSATISFIABLE' in l and 's VERIFIED UNSAT' in l)
        L[nm]=L.get(nm,False) or ok
cases={'c11_':266,'c9_':790,'c91_':123,'c92_':790,'ci_':29,'cii_':420,'ciii1_':123,'ciiiA_':906,'iiiB_k':24,'cii1_':123,'cii2_':420}
for p,tot in cases.items():
    ks=[k for k in L if k.startswith(p)]
    v=sum(1 for k in ks if L[k])
    print('%-8s verified %4d / %4d   (entries %d, unverified entries %d)'%(p,v,tot,len(ks),len(ks)-v))

ok9=all(L.get('c9_%d'%i,False) or L.get('c92_%d'%i,False) for i in range(790)) and all(L.get('c91_%d'%i,False) for i in range(123))
print('Delta=9 case complete:',ok9, '(c9_ i or c92_ i for all i<790, and all c91_)')
okii=all(L.get('cii_%d'%i,False) or L.get('cii2_%d'%i,False) for i in range(420)) and all(L.get('cii1_%d'%i,False) for i in range(123))
print('case (ii) complete:',okii)
okiii=all(L.get('ciii1_%d'%i,False) for i in range(123)) and all(L.get('ciiiA_%d'%i,False) for i in range(906)) and all(L.get('iiiB_k%d_d%d'%(k,d),False) for k in (2,4,6) for d in range(8))
print('case (iii) complete:',okiii)
print('timeouts/unverified:',sorted(k for k,v in L.items() if not v))
sys.exit(0 if (ok9 and okii and okiii) else 1)
