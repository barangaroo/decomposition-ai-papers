"""Fail-closed checks, branch-provenance changes and exact endpoint estimates."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from pathlib import Path
import sys, os, subprocess, tempfile
import struct
from fractions import Fraction as Q
from verify_bulk import OUT,verify_file,window

HERE=Path(__file__).resolve().parent
B=HERE/'out'

def core(stem,idx):
    return subprocess.run([str(B/'reader'),str(stem),str(idx)],capture_output=True,text=True)

def change(buf,pos,pair):
    return buf[:pos]+struct.pack('<HH',*pair)+buf[pos+4:]

def bad_proofs():
    failures=0
    x=(B/'core/edge.bin').read_bytes()
    with tempfile.TemporaryDirectory(dir=B) as d:
        here=Path(d);p=here/'edge.bin'
        p.write_bytes(x)
        assert core(here,128).returncode==0
        for w,expected in [(b'\x00\x00','gap in the covered target'),
                           (x[:-1],'short proof'),
                           (x+b'\x00','surplus proof data'),
                           (change(x,0,(1,1)),'identity recursion'),
                           (change(x,0,(4,5)),'invalid digit'),
                           (change(x,0,(1,511)),'ineligible ratio')]:
            p.write_bytes(w)
            r=core(here,128)
            assert r.returncode!=0 and expected in r.stderr,(r.returncode,r.stderr)
            failures+=1
        p.unlink()
        assert core(here,128).returncode!=0
        failures+=1
    body=(OUT/'bulk-0.txt').read_text()
    assert verify_file(0,body)[2]>0
    rest=body[body.index('\n'):]
    for text in ('L\n',body+'L\n',body[:body.rindex('L')], '3 3 22 22'+rest,
                 '3 1 4 22'+rest,'3 1 5 22'+rest, '4 1 22 22'+rest):
        try:verify_file(0,text)
        except AssertionError:failures+=1
        else:raise AssertionError('accepted corrupt shear certificate')
    for f in ('stress.py','verify_bulk.py'):
        r=subprocess.run([sys.executable,'-O',str(HERE/f)],text=True,capture_output=True)
        assert r.returncode and 'Verification requires assertions' in r.stderr
    return failures

def endpoints():
    l,L=Q(2637626,10**7),Q(2637627,10**7)
    assert 3*l*(1+l)<1<3*L*(1+L)
    # r'=2l/(digit+l+c), c=r/(2l-rl).
    assert 2*l/(3+L+Q(3,8)/(l*(2-Q(3,8))))>Q(1,8)
    assert 2*L/(1+l+Q(1,8)/(L*(2-Q(1,8))))<Q(3,8)
    lo=Q(129,1000);hi=Q(131,1000)
    T=lambda c:(1+c)/(4+3*c)
    g=lambda x:(3+x)/(4+x)
    low,high=T(T(Q(0))),T(T(Q(1000,1999)))
    assert T(low)>low and T(high)<high
    assert lo<2*l*low/(1+l*low)<=2*L*high/(1+L*high)<hi
    c,d=g(g(l)),g(g(L))
    assert Q(11,10000)<3*l-d<3*L-c<Q(12,10000)
    assert 2*L/(4+l)<1
    assert Q(39,100)<Q(4999,1000)/(Q(4999,1000)+(2+3*L)**2)
    assert Q(5)/(5+(Q(1999,1000)+c)*(Q(1999,1000)+3*l))<Q(392,1000)
    assert Q(2,1000)<Q(7,8)*Q(11,10000)*(Q(1999,1000)+3*l)
    assert 1/((4+3*L)**2*(1+hi))>Q(3,100)
    assert 1/(4+l)**2<Q(6,100)
    assert Q(6,100)/8<Q(1,100)<Q(7,8)*Q(3,100)
    # Genuine no-transfer control at the unbalanced D=3 height test.
    assert (Q(3,2)+3*L)*(Q(3,2)+(2+3*L)/(3+3*L))<Q(41,8)<(Q(3,2)+g(l))**2
    for n in range(5,8):
        x=window(n)
        assert x[1][0]>0 and x[2][1]<1

if __name__=='__main__':
    endpoints()
    count=bad_proofs()
    assert count==14
    print('core_rejections=7 bulk_rejections=7 opt_refusals=2 boundary_checks=exact')
