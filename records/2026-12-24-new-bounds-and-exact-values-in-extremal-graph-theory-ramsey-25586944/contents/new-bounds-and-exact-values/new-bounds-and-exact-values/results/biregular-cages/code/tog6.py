# tog6.py state.txt out.g6 : convert state file to graph6
import sys
t=open(sys.argv[1]).read().split(); n=int(t[0]); e=int(t[1+n]); E=set()
for i in range(e):
    a,b=int(t[2+n+2*i]),int(t[3+n+2*i]); E.add((min(a,b),max(a,b)))
s=chr(n+63) if n<63 else chr(126)+chr(((n>>12)&63)+63)+chr(((n>>6)&63)+63)+chr((n&63)+63)
bits=[1 if (i,j) in E else 0 for j in range(1,n) for i in range(j)]
while len(bits)%6: bits.append(0)
s+="".join(chr(int("".join(map(str,bits[i:i+6])),2)+63) for i in range(0,len(bits),6))
open(sys.argv[2],"w").write(s+"\n")
