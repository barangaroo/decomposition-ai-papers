"""Vector reproduction of Figure 1 from the table data and limiting law."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from pathlib import Path
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator

v=json.loads((Path(__file__).resolve().parents[2]/'values.json').read_text())
ink='#152E40'
sea='#006B67'
lava='#AD481D'
mpl.rcParams.update({'font.size':11.7,'font.family':'DejaVu Sans','axes.labelcolor':ink,
                     'axes.titleweight':'bold','axes.titlecolor':ink,'axes.titlesize':12,
                     'text.color':ink,'pdf.fonttype':42,'mathtext.fontset':'dejavusans'})
fig,(ax,bx)=plt.subplots(1,2,figsize=(8.52,3.26),sharey=True,
                         gridspec_kw={'width_ratios':[.96,1.22]})
fig.subplots_adjust(left=.105,right=.985,bottom=.258,top=.842,wspace=.16)
x,a=float(v['ROOT']),float(v['JUMP'])
for axes in (ax,bx):
    axes.set(ylim=(-.058,.8))
    axes.set_yticks([0,a])
    axes.set_yticklabels(['0',r'$\alpha_*$'])
    axes.spines[['top','right']].set_visible(False)
    axes.grid(axis='y',color='#B6C5CE',ls=(0,(3,4)),lw=.9)
    axes.tick_params(colors=ink,direction='out',length=3.8)
    axes.spines[['bottom','left']].set_color(ink)
ax.set(xlim=(0,1),xlabel=r'Limit of $N/\sqrt{d}$',ylabel=r'Mean degree divided by $d$')
ax.set_xticks([0,x,1])
ax.set_xticklabels(['0',r'$x_*$', '1'])
ax.set_title('A   Limiting fractions',loc='left',pad=10)
ax.plot([0,x],[0,0],lw=3.05,color=sea)
ax.plot([x,1],[a,a],lw=3.05,color=sea)
ax.plot([x,x],[0,a],'--',lw=1.4,color=ink,zorder=0)
ax.plot([x,x],[0,a],'o',color=sea,mfc='white',mew=1.6,ms=6.8)
ax.text(.255,.104,'Finite',ha='center',color=ink)
ax.text(.756,a-.154,'Linear',ha='center',color=ink)
dims=[int(key[4:]) for key in v if key.startswith('MEAN') and key!='MEAN']
assert dims==sorted(dims)
means=[float(v['MEAN'+str(d)])/d for d in dims]
bx.set(xlim=(-.47,len(dims)-.45),xlabel=r'Ambient dimension $d$ (categories)')
bx.set_title('B   Selected dimensions at $N='+v['TAIL']+'$',loc='left',pad=10)
bx.set_xticks(range(len(dims)))
bx.set_xticklabels(dims,fontsize=11)
bx.vlines(range(len(dims)),0,means,color=lava,lw=2.1)
bx.plot(range(len(dims)),means,'s',color=lava,ms=6.2)
fig.savefig(Path(__file__).with_suffix('.pdf'),metadata={'CreationDate':None,'ModDate':None})
