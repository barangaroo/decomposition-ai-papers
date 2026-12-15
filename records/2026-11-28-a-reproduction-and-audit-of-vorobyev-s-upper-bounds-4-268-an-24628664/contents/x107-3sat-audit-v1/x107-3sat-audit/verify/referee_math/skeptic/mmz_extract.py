import re,zlib,sys
d=open(sys.argv[1],'rb').read()
out=[]
for m in re.finditer(rb'stream\r?\n(.*?)\r?\nendstream',d,re.S):
    try: out.append(zlib.decompress(m.group(1)))
    except Exception: pass
txt=b'\n'.join(out)
# collect text in TJ / Tj
s=[]
for m in re.finditer(rb'\[(.*?)\]\s*TJ|\((.*?)\)\s*Tj',txt,re.S):
    g=m.group(1) or m.group(2)
    parts=re.findall(rb'\(((?:\\.|[^\\)])*)\)|(-?\d+\.?\d*)',g) if m.group(1) else [(g,b'')]
    w=''
    for p,num in parts:
        if p: w+=p.decode('latin1')
        elif num and float(num)<-200: w+=' '
    s.append(w)
open(sys.argv[2],'w').write('\n'.join(s))
