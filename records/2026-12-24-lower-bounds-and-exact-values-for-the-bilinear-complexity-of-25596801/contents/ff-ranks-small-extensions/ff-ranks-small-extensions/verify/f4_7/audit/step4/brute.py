# Brute force over all of S_n (small n) with the definitional MI test; prints count and writes list.
import sys, itertools
from expand_verify import load_codes, supports, within_table, is_mi_def
codes=load_codes(sys.argv[1],int(sys.argv[2])); a=int(sys.argv[3]); b=int(sys.argv[4]); n=len(codes[0][0])
Ta=within_table(supports(codes[a]),n); Sb=supports(codes[b])
sols=[pi for pi in itertools.permutations(range(n)) if is_mi_def(Ta,Sb,pi,n)]
open(sys.argv[5],'w').write(''.join(' '.join(map(str,p))+'\n' for p in sols))
print(f"brute force S_{n} pair ({a},{b}): MI count={len(sols)} identity_is_MI={tuple(range(n)) in set(sols)}")
