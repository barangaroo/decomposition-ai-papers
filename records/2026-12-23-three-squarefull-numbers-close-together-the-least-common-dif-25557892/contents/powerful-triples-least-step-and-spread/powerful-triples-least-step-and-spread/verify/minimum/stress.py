"""Exercise the search boundary, two classes of checkers and deliberate corruptions."""
if not __debug__:
    raise SystemExit('Assertions required')
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copyfile
from subprocess import run
from math import prod
import sys
from sympy import factorint
from verify import ROOT,coverage,witnesses,rows,records
from calibrate import tests

def independent_factors():
    allowed=[]
    for l,d,b,N in records(ROOT/'pairs.hits'):
        for n in (N,N+d,N-d):
            powers=factorint(n)
            assert prod(p**k for p,k in powers.items())==n
            odd=prod(p for p,k in powers.items() if k%2)
            bad=sorted(p for p,k in powers.items() if k==1 and p!=l)
            if n==N:assert odd==b
            if n!=N-d:assert not bad,(n,l,d,b,N)
            elif not bad:allowed.append((l,d,N))
    assert allowed==[(1,24,25)]
    print('Independent factorizations found one survivor')

def mutate(base):
    for n in ['pairs.hits','alternate.hits','obstructions.txt','rows.txt','primes.txt','pairs.counts','alternate.counts']:
        copyfile(ROOT/n,base/n)
    # Each fresh change must be detected by the corresponding test.
    count=0
    changes=[('rows.txt',lambda z:z[:-1]),
             ('pairs.hits',lambda z:z[1:]),
             ('alternate.hits',lambda z:z+[z[0]]),
             ('primes.txt',lambda z:[z[0].replace('3 2 2','3 1 2')]+z[1:]),
             ('obstructions.txt',lambda z:z[:-1]),
             ('obstructions.txt',lambda z:[z[0].rsplit(' ',1)[0]+' 1']+z[1:]),
             ('pairs.counts',lambda z:z[1:]),
             ('alternate.counts',lambda z:z+[z[5]])]
    for n,change in changes:
        p=base/n
        s=p.read_text()
        p.write_text('\n'.join(change(s.splitlines()))+'\n')
        assert s!=p.read_text()
        try:
            if n.endswith('.counts'):coverage(p,rows(base/'rows.txt'),16384 if n=='pairs.counts' else 14336)
            else:witnesses(base)
        except AssertionError:count+=1
        p.write_text(s)
    assert count==len(changes)==8
    print('Certificate and coverage mutations rejected',count)

def refusals():
    files=['verify','calibrate','sweep','second','certify','stress']
    for name in files:
        res=run([sys.executable,'-O',ROOT/(name+'.py')],capture_output=True)
        assert res.returncode and b'Assertions required' in res.stderr
    for name in ('pairs','alternate'):
        res=run(['clang++','-std=c++20','-DNDEBUG','-fsyntax-only',ROOT/(name+'.cpp')],capture_output=True)
        assert res.returncode and b'error:' in res.stderr and b'assertion' in res.stderr.lower()
    print('Refused six optimized Python scripts and both NDEBUG builds')

def main():
    refusals()
    with TemporaryDirectory() as d:mutate(Path(d))
    independent_factors()
    run(['bash',ROOT/'compile.sh','pairs','alternate'],check=True)
    for binary in ['pairs','alternate']:
        for bits in [24,32]:
            tests(ROOT.parent/'scratch'/'binaries'/binary,bits)
if __name__=='__main__':main()
