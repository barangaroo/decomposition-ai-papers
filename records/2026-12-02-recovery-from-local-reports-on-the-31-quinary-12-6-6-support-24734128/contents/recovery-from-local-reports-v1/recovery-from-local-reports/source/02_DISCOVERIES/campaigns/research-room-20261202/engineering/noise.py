"""Exhaustive six-batch minimax noise comparison using integer Gram minors."""
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'concept-links-20261202/design'))
from verify import Field, det

def rank(xs):
 b={}
 for v in xs:
  while v:
   i=v.bit_length()-1
   if i not in b:
    b[i]=v
    break
   v^=b[i]
 return len(b)

def run():
 F=Field(5,37); P=F.product
 inv=[0]+[P[i].index(1) for i in range(1,32)]
 # Fifth power labels of all triples having first sum zero and cube sum 1.
 base=[F.fifth[x]^F.fifth[y]^F.fifth[x^y] for x,y in combinations(range(1,32),2)
       if x<y<(x^y) and F.cube[x]^F.cube[y]^F.cube[x^y]==1]
 assert len(base)==5
 # Convert trace-pairing indices h to ordinary bit masks for deployment.
 dual=[sum(F.trace[P[h][1<<j]]<<j for j in range(5)) for h in range(32)]
 bals=[[1-2*F.trace[P[h][w]] for w in base] for h in range(32)]

 @lru_cache(maxsize=None)
 def noise(rep):
  rows=[bals[x] for x in rep]; g=tuple(tuple(sum(r[i]*r[j] for r in rows) for j in range(5)) for i in range(5))
  denominator=det(g)
  assert denominator>0
  numerator=sum(det([row[:i]+row[i+1:] for row in g[:i]+g[i+1:]]) for i in range(5))
  return Fraction(numerator,denominator)

 # Normalize first two labels to 0 and 1 by translation and nonzero scaling.
 seen=set();best=None;bestH=None;scores=Counter();worst=None;worstH=None
 for rest in combinations(range(2,32),4):
  h=(0,1,*rest)
  if h in seen or rank(h)<5:continue
  orbit={tuple(sorted(P[x^u][inv[v^u]] for x in h)) for u in h for v in h if u!=v}
  seen.update(orbit)
  risks=[noise(tuple(sorted(P[t][x] for x in h))) for t in range(1,32)]
  score=max(risks);scores[score]+=1
  if best is None or score<best:
   best,bestH=score,h
  if worst is None or score>worst:
   worst,worstH=score,h
 print("normalized origin-and-unit bases =",len(seen),"orbits =",sum(scores.values()))
 print("min,best H (trace indices), H (bit masks):",best,bestH,[dual[x] for x in bestH])
 print("max,worst H (trace indices), H (bit masks):",worst,worstH,[dual[x] for x in worstH])
 print("worst-block noise distribution:",sorted(scores.items()))
 print("standard coordinate basis worst-block noise:",max(noise(tuple(sorted(P[t][dual.index(x)] for x in [0,1,2,4,8,16]))) for t in range(1,32)))

if __name__=='__main__':run()
