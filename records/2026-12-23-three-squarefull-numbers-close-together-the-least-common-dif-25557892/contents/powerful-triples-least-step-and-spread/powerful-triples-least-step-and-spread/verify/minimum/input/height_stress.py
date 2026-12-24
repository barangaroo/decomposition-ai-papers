"""Probe both cutoff checks, including mutations and optimized mode."""
if not __debug__:
    raise SystemExit('Assertions required')
import os,sys,subprocess,tempfile,shutil
from pathlib import Path
from fractions import Fraction as F
import cutoff as c
import independent_height as h
def main():
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        for name in ['cutoff.py','independent_height.py','height_stress.py','bits.txt']:
            shutil.copy(c.ROOT/name,root/name)
            if name.endswith('py'):
                p=subprocess.run([sys.executable,'-O',name],cwd=root,capture_output=True)
                assert p.returncode and b'Assertions required' in p.stderr
        data=(root/'bits.txt').read_text()
        for trial in [data.replace('1 23 104','1 23 103'),data.split('\n',1)[1],data.replace('2 1 49','2 1 52'),data+'1 1 48\n']:
            assert trial!=data
            (root/'bits.txt').write_text(trial)
            for name in ('cutoff.py','independent_height.py'):
                p=subprocess.run([sys.executable,name],cwd=root,capture_output=True)
                assert p.returncode and b'AssertionError' in p.stderr
    for x in [F(1,2**19),F(4,3),F(1),F(2),F(32,17),F(23),F(882,613)]:
        a,b=c.logs(x)
        assert a-F(1,10**18)<=h.lg(x)<=b+F(1,10**18)
    for ex in (2,3,4,5,6,8,15,99,10000):
        charge=ex*c.HEIGHT+3*c.A*(ex%2)
        assert charge<(ex-1)*h.rates[2]+F(1,10)
        assert charge<(ex-1)*h.rates[ex>=3]+c.TH/2
    assert c.R==h.R
    assert max(abs(x-y) for x,y in zip(c.local_checks(),h.rates))<F(1,10**10)
    assert abs(c.fees()[0]-h.E)<F(1,100000)
    print('Height tests rejected 8 mutations and three optimized runs')
if __name__=='__main__':main()
