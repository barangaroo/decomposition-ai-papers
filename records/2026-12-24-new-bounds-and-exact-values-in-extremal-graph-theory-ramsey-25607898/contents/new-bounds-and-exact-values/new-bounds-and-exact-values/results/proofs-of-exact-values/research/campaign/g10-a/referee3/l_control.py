"""Negative control for my certificate checker: every single +1 change of one a- or b-entry with a live row/column must be rejected or leave the bound valid."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(open('b_combo.py').read())
bad=tot=0
for x in TC['certs']:
    for i in range(len(lt)):
        a=dict(zip(lt,x['a'])); a[lt[i]]+=1; b={2:x['b'][0],3:x['b'][1]}; tot+=1; bad+=max(certcheck(L,a.__getitem__,b,{(t,(k,j)):v for t,k,j,v in x['delta']}))>0
print('type certificates: +1 on one a_t rejected',bad,'of',tot)
