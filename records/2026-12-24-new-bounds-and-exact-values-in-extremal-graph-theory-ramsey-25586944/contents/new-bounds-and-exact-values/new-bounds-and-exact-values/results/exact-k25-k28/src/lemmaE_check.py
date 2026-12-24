import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
from math import comb
def minC(S,n=22):
    q,rm=divmod(S,n); return rm*comb(q+1,2)+(n-rm)*comb(q,2)
ok=[S for S in range(0,22*21+1) if minC(S)<=924 and minC(S)<=20*S-3003]
print(min(ok),max(ok))
