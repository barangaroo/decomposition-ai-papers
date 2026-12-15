"""Skeptic: v2 correction 2*alpha*sum_h m_h^3/h with m_h = E R^h for rho, computed from the
Beta-integral form (not the author's closed form): m_h = 140/1989 [24 B(h+1,4/3) - 34 B(h+2,4/3) + 37 B(h+3,4/3)],
B(h+1,4/3) = h!/prod_{l=0}^h (l+4/3) via ratio recursion. Decimal 40 digits (estimate) + explicit tail bound:
m_h <= m_H for h>=H (moments decrease), and m_h^3/h <= m_H^3 * (H/h)^5 ... we use the crude bound
sum_{h>H} m_h^3/h <= m_H^2 * sum_{h>H} m_h/h <= m_H^2 * m_H*... (reported only as an estimate)."""
from decimal import Decimal as D, getcontext
getcontext().prec=40
a=D(853357)/D(200000)
b=[D(3)/D(4)]  # B(1,4/3)=1/(4/3)
H=60000
for h in range(1,H+3): b.append(b[-1]*h/(D(h)+D(4)/3))
c=D(140)/D(1989); s=D(0)
for h in range(1,H+1):
    m=c*(24*b[h]-34*b[h+1]+37*b[h+2]); s+=m**3/h
print('m_1',c*(24*b[1]-34*b[2]+37*b[3]))
print('m_H',m,'tail est m_H^3*H/4',m**3*H/4)
print('2a*sum (H=60000) =',2*a*s)
