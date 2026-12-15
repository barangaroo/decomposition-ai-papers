# Agreement test on length 15: lemma predicate (S7/NI k-sets) vs definitional predicate (all codeword
# supports) on (i) random permutations, (ii) every transposition-neighbour of every found MI permutation.
import random
from expand_verify import load_codes, supports, within_table, is_mi_def, img
codes=load_codes('../mine/classes.txt',7); n=15
L=open('tables15.txt').read().split('\n'); S=[];NI=[]
for c in range(4): S.append(set(map(int,L[2+3*c].split()))); NI.append(set(map(int,L[3+3*c].split())))
def is_mi_lemma(a,b,pi):
    return not any(img(u,pi) in NI[a] for u in S[b]) and not any(img(u,pi) in S[a] for u in NI[b])
random.seed(1); stats={}
for a in range(4):
    Ta=within_table(supports(codes[a]),n)
    for b in range(4):
        Sb=supports(codes[b]); tests=[]
        for _ in range(300): p=list(range(n)); random.shuffle(p); tests.append(p)
        if (a,b) in ((0,0),(1,1)):
            X=[list(map(int,l.split())) for l in open(f'X/X_{a}{b}.txt')]
            for pi in random.sample(X,min(40,len(X))):
                tests.append(pi)
                for i in range(n):
                    for j in range(i+1,n):
                        q=pi[:]; q[i],q[j]=q[j],q[i]; tests.append(q)
        agree=sum(is_mi_lemma(a,b,p)==is_mi_def(Ta,Sb,p,n) for p in tests); mi=sum(is_mi_def(Ta,Sb,p,n) for p in tests)
        print(f"({a},{b}) tests={len(tests)} agree={agree} definitional-MI among tests={mi}")
