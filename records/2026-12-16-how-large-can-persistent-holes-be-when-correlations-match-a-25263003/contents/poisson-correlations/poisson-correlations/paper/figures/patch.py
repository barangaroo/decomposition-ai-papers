"""Schematic of Section 5 using a planar stadium with an opening."""
import math
from pathlib import Path
import matplotlib as mpl
mpl.use('pdf')
from matplotlib import pyplot as plt
from matplotlib.patches import Circle
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'pdf.fonttype':42})
ink='#162d40'
rust='#ae481c'
water='#cedfe6'
body='#376a80'
t=0.85
a=0.24

def points():
    for sign in [1,-1]:
        for i in range(5):
            yield (sign*(a+i*(t-a)/4),1.)
        for i in range(1,18):
            phi=math.pi*(0.5-i/18)
            yield sign*(t+math.cos(phi)),math.sin(phi)
    for i in range(11):
        yield -t+i*2*t/10,-1.

pts=list(points())
fig,axes=plt.subplots(1,3,figsize=(6.36,1.98))
fig.subplots_adjust(left=.01,right=.99,bottom=.06,top=.88,wspace=.055)
for ax,rad,label,foot in zip(axes,[.112,a,1.015],['Open wall','First closure','Ideal boundary'],
                             [r'$b<a$',r'$b=a$',r'$D_{\mathcal{C}}=1$']):
    ax.set_aspect('equal')
    ax.set_xlim(-2.22,2.22)
    ax.set_ylim(-1.88,1.61)
    ax.axis('off')
    ax.set_title(label,pad=2,fontsize=9.4,color=ink,fontweight='bold')
    if rad<1:
        for p in pts:
            ax.add_patch(Circle(p,rad,facecolor=water,edgecolor=body,lw=.38))
    else:
        # Continuous body, without an opening. Its inradius is one.
        arc=[(t+math.cos(k*math.pi/100),math.sin(k*math.pi/100)) for k in range(-50,51)]
        ax.fill(*zip(*(arc+[(-x,-y) for x,y in arc])),facecolor=water,edgecolor=ink,lw=1.)
        ax.add_patch(Circle((0,0),1,facecolor='white',edgecolor=body,lw=.8,ls='--'))
        ax.plot([0,0],[0,1],color=rust,lw=1.3)
        ax.scatter([0,0],[0,1],color=rust,s=10,zorder=5)
    if rad<1:
        ax.scatter(*zip(*pts),s=5.4,color=ink,zorder=4,edgecolor='none')
        ax.scatter([-a,a],[1,1],s=14,marker='D',color=rust,zorder=5,edgecolor='white',lw=.35)
    ax.text(0,-1.68,foot,ha='center',va='center',fontsize=10,color=ink,zorder=8,
            bbox=dict(facecolor='white',pad=.5,edgecolor='none'))
    if rad<=a:
        ax.plot([-a,a],[1,1],color=rust,lw=1,ls=':' if rad<a else '-')
        ax.text(0,1.35,r'$2a$',color=rust,ha='center',va='center')
fig.savefig(Path(__file__).with_name('patch.pdf'),metadata={'CreationDate':None,'ModDate':None})
