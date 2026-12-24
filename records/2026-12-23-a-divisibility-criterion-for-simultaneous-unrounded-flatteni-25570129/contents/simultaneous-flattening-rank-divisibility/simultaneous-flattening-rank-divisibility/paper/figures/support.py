"""Rebuild the exact TikZ support diagrams for Figure 2, using only integers."""
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/"verify"))
from mixed import witness
from check import rank


def render(s,a):
    p = s*s
    B = witness((s,s),a)
    C = [[B[i//s*s+j%s][j//s*s+i%s] for j in range(p)] for i in range(p)]
    assert rank(B)==rank(C)==a and B != tuple(map(tuple,C))
    assert sum(x!=0 for row in B for x in row)==sum(x!=0 for row in C for x in row)
    if (s,a)==(7,17):
        assert sum(x!=0 for row in B for x in row)==524
    output = [r"\begin{tikzpicture}[x=0.105cm,y=-0.105cm]"]
    for xoff,M,label in [(0,B,"B"),(67,C,r"B^{\Gamma_{\{2\}}}")]:
        output.append(r"\begin{scope}[shift={("+str(xoff)+",0)}]")
        # Consolidate occupied runs to keep the generated source small.
        for i,row in enumerate(M):
            j = 0
            while j<p:
                if row[j]==0:
                    j += 1
                    continue
                end = j+1
                while end<p and row[end]:
                    end += 1
                output.append(r"\fill[ink] ("+str(j)+","+str(i)+") rectangle ("+
                              str(end)+","+str(i+1)+");")
                j = end
        for u in range(s,p,s):
            for start,end in [((0,u),(p,u)),((u,0),(u,p))]:
                output.append(r"\draw[black!38,line width=.3pt] "+str(start)+
                              " -- "+str(end)+";")
        output.append(r"\draw[ink,line width=.5pt] (0,0) rectangle ("+str(p)+","+str(p)+");")
        output.append(r"\node[font=\small] at (24.5,52.5) {$"+label+"$};")
        output.append(r"\end{scope}")
    output.append(r"\end{tikzpicture}")
    return "\n".join(output)+"\n"


if __name__=="__main__":
    source = render(7,17)
    dest = HERE/"support.tex"
    if sys.argv[1:]==["--check"]:
        assert dest.read_text()==source
        print("Figure 2 agrees with both exact matrices")
    elif len(sys.argv)==1:
        dest.write_text(source)
    else:
        raise SystemExit("Run with no arguments to rebuild or --check to verify.")
