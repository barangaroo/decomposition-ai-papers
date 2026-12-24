"""Derive the larger, lattice-only programs from the audited C++ sources.
Every editing context must occur exactly once. The direct ranges are handled separately.
"""
if not __debug__:
    raise SystemExit("Assertions required")
import sys,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parent
BUILD=ROOT.parent/'scratch'/'span'
def change(s,x,y):
    assert s.count(x)==1,x
    return s.replace(x,y)
def primary(s):
    s=change(s,'(H(1)<<106)','(H(1)<<123)')
    s=change(s,'0x1p54:(k==3?0x1p37:0x1p22)','0x1p62:(k==3?0x1p42:0x1p25)')
    s=change(s,'bits<=104','(bits==135||bits==121)&&hi<split')
    s=change(s,'hi<=500000','hi<=1048576')
    s=change(s,'Z b0=b/gcd(b,Z(l));','''Z b0=b;
        if(D==2&&(b%4!=3||b%3==0))continue;
        if(D==3&&b%4!=1)continue;''')
    s=change(s,'limit=(H(1)<<bits)/pw<3>(b0);','''limit=(H(1)<<121);
        if(bits==121)limit/=base;
        else {
            limit=min(limit,(H(1)<<123)/pw<2>(b0));
            H dividend=H(1)<<120;
            if(b>=4096) {
                H third=(dividend/base)*(H(1)<<15)+(dividend%base)*(H(1)<<15)/base;
                limit=min(limit,third);
            }
        }''')
    s=change(s,'            lattice(1,1);','            if(D!=3)lattice(1,1);')
    # d=3 needs the M divisible by four class (tau=2) only.
    return s

def alternate(s):
    s=change(s,'(number(1)<<106)','(number(1)<<123)')
    s=change(s,'power==2?53:(power==3?36:22)','power==2?61:(power==3?41:24)')
    s=change(s,'H<=104&&limit>0','(H==121||H==135)&&limit>hi')
    s=change(s,'hi<=500000','hi<=1048576')
    s=change(s,'word b0=b/(b%l==0?l:1);','''word b0=b;
        if(d==2&&(b%4!=3||b%3==0))continue;
        if(d==3&&b%4!=1)continue;''')
    s=change(s,'maxN=(number(1)<<H)/cube(b0);','''maxN=(number(1)<<121);
        if(H==121) maxN/=cube(b0);
        else {
            if(b>1)maxN=std::min(maxN,(number(1)<<123)/sq(b));
            if(b>=4096) {
                // Complete the last 12 binary divisions with an exact remainder.
                number top=number(1)<<123,Q=top/cube(b),R=top%cube(b);
                for(int j=0;j<12;j++){
                    Q*=2;R*=2;
                    if(R>=cube(b)){++Q;R-=cube(b);}
                }
                maxN=std::min(maxN,Q);
            }
        }''')
    s=change(s,'word m1=eval','number m1=eval')
    s=change(s,'word m2=eval','number m2=eval')
    s=change(s,'poly={a,m1-a-e,e,0};','poly={a,small(m1-a-e),e,0};')
    s=change(s,'poly={a,(m1-m2)/2-e,(m1+m2)/2-a,e};','poly={a,small((m1-m2)/2-e),small((m1+m2)/2-a),e};')
    s=change(s,'for(word a=std::max(word(1),x);','for(word a=std::max(word(1),2*x/tau);')
    s=change(s,'tau=even=r=1;cover();','tau=even=r=1;if(d!=3)cover();')
    return s

def compile_one(name):
    assert name in ('pairs','alternate','rough','stepwise')
    BUILD.mkdir(exist_ok=True,parents=True)
    f=BUILD/(name+'.cpp')
    if name in ('pairs','alternate'):
        t=(ROOT/'input'/f.name).read_text()
        s=(primary if name=='pairs' else alternate)(t)
        f.write_text(s)
    else:
        f=ROOT/(name+'.cpp')
    binary=BUILD/name
    subprocess.run(['clang++','-Wall','-Wextra','-Werror','-std=c++20','-march=native','-O3','-fsanitize=undefined','-fsanitize-trap=all',f,'-o',binary],check=True)
    return binary
if __name__=='__main__':
    for name in sys.argv[1:]:compile_one(name)
