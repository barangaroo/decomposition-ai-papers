"""Build Lean terms from the untrusted table. Only numerals and constructors.
The evaluator rechecks a prime divisor at the precise n where it is used.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
from pathlib import Path
import argparse,json,hashlib
here=Path(__file__).resolve().parent
ns='OAI.NumberTheory.Beal.Edwards.Simple.Sift'

def cert(c):
    if isinstance(c,int):
        return f'(small {c})'
    p,a,fs=c
    def tree(items):
        if len(items)==1:
            return cert(items[0])
        k=len(items)//2
        return f'(pair {tree(items[:k])} {tree(items[k:])})'
    return f'(big {int(p)} {int(a)} {tree(fs)})'

def table(rows):
    if len(rows)==1:
        return f'(tip {cert(rows[0][1])})'
    k=len(rows)//2
    return f'(fork {int(rows[k-1][0])}\n {table(rows[:k])}\n {table(rows[k:])})'

def head(imports):
    return ('module\n\n'+''.join(f'public import Hx{x}\n' for x in imports)+
        '\n@[expose] public section\nnoncomputable section\nset_option autoImplicit false\n'
        f'set_option maxHeartbeats 2000000\nnamespace {ns}\n\nopen Table Cert\n\n')

def group(rows,idx,folder,batch=32):
    out=head(['Pratt'])
    children=[]
    for i in range(0,len(rows),batch):
        name=f'part{idx}_{i//batch}'
        part=rows[i:i+batch]
        out+=f'def {name} : Table :=\n{table(part)}\n\n'
        children.append((part[-1][0],name))
    out+=f'def leaf{idx} : Table :=\n{combine(children)}\n\nend {ns}\n'
    (folder/f'HxLeaf{idx}.lean').write_text(out)

def combine(kids):
    if len(kids)==1:
        return kids[0][1]
    k=len(kids)//2
    return f'(fork {int(kids[k-1][0])} {combine(kids[:k])} {combine(kids[k:])})'

def generate(folder=here/'lean',count=None):
    raw=(here/'primes.json').read_bytes()
    rows=json.loads(raw)
    assert rows and all(rows[i-1][0]<rows[i][0] for i in range(1,len(rows)))
    chunks=[]
    if count:
        group(rows[-count:],0,folder)
        return
    for idx,i in enumerate(range(0,len(rows),1024)):
        part=rows[i:i+1024]
        group(part,idx,folder)
        chunks.append((part[-1][0],f'leaf{idx}'))
    text=head([f'Leaf{i}' for i in range(len(chunks))])
    text+=f'def hints : Table :=\n{combine(chunks)}\n\nend {ns}\n'
    (folder/'HxHints.lean').write_text(text)
    print(len(rows),'hints',len(chunks),'files',hashlib.sha256(raw).hexdigest())

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--pilot',type=int,default=None)
    p.add_argument('--out',default=here/'lean',type=Path)
    a=p.parse_args()
    generate(a.out,a.pilot)
