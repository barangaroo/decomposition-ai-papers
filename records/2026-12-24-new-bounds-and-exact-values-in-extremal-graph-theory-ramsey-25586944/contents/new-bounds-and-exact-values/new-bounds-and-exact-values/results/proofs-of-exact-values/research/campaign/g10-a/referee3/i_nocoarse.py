"""Extra: the coarse cubes, covers and case list are not needed. From the live list alone: only sizes 2,3 and p in 4..6, so 12 threes, 20 twos and
p-counts (a,26-2a,a-3); each of these 11 is either certified (certs.json, re-checked in b_combo.py) or split into type vectors."""
import json; from ref_u import *
a=[(i,j,k) for i in range(24) for j in range(24-i) for k in [23-i-j] if 4*i+5*j+6*k==20*2+12*6]; w={';'.join('%dx%d'%(p,c) for p,c in zip((4,5,6),x) if c) for x in a}
c={x['case'] for x in json.load(open(GA+'/combo_23_32/certs.json')) if set(x['profile'])=={'2','3'}}; five={'4x3;5x20','4x4;5x18;6x1','4x5;5x16;6x2','4x6;5x14;6x3','4x7;5x12;6x4'}
print(len(w),'p-distributions; covered by a case certificate',sorted(w&c),'; by types',sorted(w&five),'; uncovered',w-c-five)
