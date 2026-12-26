#!/usr/bin/env python3
"""spec208147.py THEORYDIR ORDER63DIR LISTS.json SPEC : does last_208147.spec (root of g10-b's case split) belong to a live set reached WITHOUT 208147?  Live rows: own two-sided closure of the own lists after stage 1 (twostage3132.py) without the
other three roots of stage 2, 210661, 208401, 202139, nothing else.  208147 must not be among the refuted roots used, and must be live.  The spec made from this set must equal the file byte for byte."""
import sys,os
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'stage2rerun.py')).read(); exec(s[:s.index("for k,z in enumerate(json.load(open(O+'/two_sided_steps.json')))")])
import hashlib
one=[x['config'] for x in json.load(open(O+'/state_31_32.json'))['sat']]; two=[num[z['small']] for z in json.load(open(O+'/two_sided_steps.json'))]; two=[i for i in two if i!=208147]; assert sorted(two)==[202139,208401,210661] and 208147 not in one;     # since f5280c9 the file also holds the direct refutation of 208147: left out here
X,_=live2(A-{back[i] for i in two},B); t=c.spec(208147,sorted(name[g] for g in X)); ok=t==open(sys.argv[4]).read() and back[208147] in X
print('stage 1 refuted roots',len(one),'stage 2 roots used',two,'208147 among them: no; live rows',len(X),'208147 live',back[208147] in X,'; root CNF',hashlib.sha256(local.encode(t)).hexdigest(),'; spec equal to the file',ok,'->','PASS' if ok else 'FAIL')
