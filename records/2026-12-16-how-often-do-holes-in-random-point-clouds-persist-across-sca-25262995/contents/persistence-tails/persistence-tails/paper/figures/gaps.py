"""Illustrate Section 4 with enlarged gaps. Requires Matplotlib."""
from math import sqrt
from pathlib import Path
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
mpl.rcParams.update({'font.size':10.5, 'pdf.fonttype':42,'font.family':'DejaVu Sans'})
cold='#144766'
warm='#B14418'
fig,axes=plt.subplots(1,2,figsize=(6.65,2.9))
fig.subplots_adjust(left=.015,right=.985,top=.85,bottom=.02,wspace=.03)
h=1/4
r=sqrt(1/3+h)
for ax,caption in zip(axes,['Čech · last facet','Rips · last cross edge']):
    ax.set(aspect='equal',xlim=(-1.65,1.65),ylim=(-1.13,1.45))
    ax.set_title(caption,fontsize=11,color=cold,weight='bold',pad=4)
    ax.axis('off')
ax=axes[0]
ax.add_patch(Circle((0,0),1,fill=False,ls=(0,(3,3)),ec='#6D7983',lw=1.05))
ax.plot([-1,0,1],[0,1+h,0],color=cold,lw=1.7)
ax.plot([-1,1],[0,0],color=warm,lw=2.0)
ax.text(0,-.17,'base',ha='center',va='top',color=warm,fontsize=10)
ax.plot([-1,0,1],[0,1+h,0],'o',ms=5.5,color=cold)
arrow={'arrowstyle':'->','lw':1.5,'color':warm,'shrinkA':0,'shrinkB':0}
ax.annotate('',xy=(.27,1+h),xytext=(.27,1),arrowprops=arrow)
ax.text(.41,1.12,'$h$',color=warm,va='center')
ax=axes[1]
ax.plot([-1,0,1,0,-1],[0,r,0,-r,0],color=cold,lw=1.7)
ax.plot([0,0],[-r,r],lw=1.8,color=warm,ls=(0,(3,2)))
ax.plot([-1,0,1,0],[0,r,0,-r],'o',ms=5.5,color=cold)
ax.text(.08,0,'$2r$',ha='left',va='center',color=warm)
for s in [-1,1]:
    ax.annotate('',xy=(0,s*(r+.3)),xytext=(0,s*(r+.08)),arrowprops=arrow)
fig.savefig(Path(__file__).with_suffix('.pdf'),metadata={'CreationDate':None,'ModDate':None})
