"""Recreate Figure 1. Requires Matplotlib. Run with normal Python settings."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt

mpl.rcParams.update({"font.family":"DejaVu Sans","font.size":11,"pdf.fonttype":42,
                     "mathtext.fontset":"dejavusans"})
ink="#163342"
teal="#006D67"
rust="#B44920"
fig,axes=plt.subplots(1,4,figsize=(9.0,2.60))
fig.subplots_adjust(wspace=.14,left=.006,right=.994,bottom=.03,top=.86)
pos={"A":(-.72,.46),"B":(.64,.46),"C":(.75,-.59),"D_0":(-.72,-.57)}
labels=["Before $AB$","At $AB$","At $AC$","Transverse sites"]
for k,ax in enumerate(axes):
    ax.axis("off")
    ax.set_aspect("equal")
    ax.set_title(labels[k],color=ink,fontsize=12,pad=2)
    ax.set(xlim=(-1.07,1.07),ylim=(-1.12,1.03))
    if k<3:
        if k==2:
            ax.fill(*zip(*pos.values()),color="#E0F0EC")
        for j,(a,b) in enumerate([("A","D_0"),("D_0","C"),("B","C"),("A","B"),("A","C")]):
            if j<k+3:
                ax.plot(*zip(pos[a],pos[b]),color=ink if j<=2 else [teal,rust][j-3],lw=2.7)
        for a,(x,y) in pos.items():
            ax.plot(x,y,"o",color=ink,ms=5.9)
            ax.text(x,y+(.23 if y>0 else -.24),"$"+a+"$",va="center",ha="center",color=ink)
    else:
        from matplotlib.patches import Circle
        ax.set(xlim=(-.91,.91),ylim=(-.94,.88))
        ax.add_patch(Circle((-.04,0),.6,lw=1.2,ec="#96AEB5",fc="none",linestyle=":"))
        ax.plot(-.04,0,"+",color=ink,ms=7)
        v=[(-.04+.6*y,.6*z) for y,z in [(1,0),(-8/17,15/17),(-8/17,-15/17)]]
        for x,y in v:
            ax.plot(x,y,"o",ms=7,color=teal)
        assert min((x-u)**2+(y-vv)**2 for i,(x,y) in enumerate(v) for u,vv in v[:i])>1
        ax.plot([-.54,.46],[-.78,-.78],"|-",color=ink,lw=1.3,ms=6)
        ax.text(-.04,-.66,"unit length",color=ink,fontsize=9,va="center",ha="center")
fig.savefig(Path(__file__).with_suffix(".pdf"),metadata={"CreationDate":None,"ModDate":None})
