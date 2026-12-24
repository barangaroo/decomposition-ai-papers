#!/usr/bin/env python3
"""Exercise positive and false witnesses independently of saved output files."""
import json
from pathlib import Path
import subprocess
import sys
if not __debug__:
    raise SystemExit("Keep assertions enabled.")
root=Path(__file__).resolve().parent

def call(args):
    return subprocess.run(args,cwd=root,capture_output=True,text=True,timeout=100)

for script in ('check.py','verify-width.py','coefficient_series.py','stress.py'):
    p=call([sys.executable,'-O',script])
    assert p.returncode!=0 and ('assertion' in p.stderr.lower() or 'optimized' in p.stderr.lower())
for script in ('check.py','verify-width.py'):
    base=call([sys.executable,script,'--base'])
    assert base.returncode==0,base.stderr
for script,token in [('check.py','unavailable parent'),('verify-width.py','odd coefficient mutation'),('coefficient_series.py','AssertionError')]:
    p=call([sys.executable,script,'--mutate'])
    assert p.returncode!=0 and 'AssertionError' in p.stderr and token in p.stderr,p.stderr
p=call(['node','stress.mjs'])
assert p.returncode==0,p.stderr
data=json.loads(p.stdout)
assert len(data['rejected'])==16
assert len(set(r[0] for r in data['rejected']))==16
assert data['permutationTests']==2010
print("Four optimized-mode refusals, two base cases, three mutated controls (one threshold lowered by a squared unit, two altered expected series coefficients) and sixteen damaged witnesses checked.")
print("Two permutations of every forward row checked by intervals and by finite-field projection.")
