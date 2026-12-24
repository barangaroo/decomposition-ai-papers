"""Draw the three arcs and the exact rectangle example. Run from any directory."""
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use('pdf')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Polygon, Rectangle, Arc
from matplotlib.lines import Line2D

root = Path(__file__).resolve().parents[2]
parameters = json.loads((root/'values.json').read_text())
shapes = json.loads((root/'verify'/'boxes.json').read_text())
plt.rcParams.update({'font.family':'DejaVu Sans','pdf.fonttype':42,'hatch.linewidth':0.55})
fig = plt.figure(figsize=(6.10,1.78))
ink = '#102735'
edge = '#435969'
cold = '#176b85'
warm = '#a1431e'
x = fig.add_axes([0,.04,.248,.86],aspect='equal')
x.axis('off')
x.set_xlim(-1.4,1.4)
x.set_ylim(-1.40,1.40)
n = int(parameters['ARCS'])
for j, (tone, ls) in enumerate(zip([cold,warm,ink],['--',':','-.'])):
    mid = math.pi/2+j*2*math.pi/n
    t = math.cos(math.pi/n)
    centre = (t*math.cos(mid), t*math.sin(mid))
    x.add_patch(Circle(centre,math.sin(math.pi/n),fill=False,lw=1,ec=tone,ls=ls))
    x.add_patch(Arc((0,0),2,2,theta1=math.degrees(mid)-180/n,theta2=math.degrees(mid)+180/n,
                    color=tone,lw=2.25))
    angle = mid-math.pi/n
    x.plot(math.cos(angle),math.sin(angle),marker='o',ms=3.7,color=ink)
fig.text(.125,.915,'Disc cover',ha='center',fontsize=9,color=ink,weight='bold')
fig.add_artist(Line2D([.257,.257],[.05,.95],color='#80929a',lw=.6))
for p, label in enumerate(['Even masks','Odd masks']):
    m = .445 + .368*p
    fig.text(m,.915,label,ha='center',fontsize=9,color=ink,weight='bold')
    fig.add_artist(Line2D([m-.160,m+.160],[.84,.84],color=edge,lw=.65))
for j, (state,label) in enumerate([([], 'Neither'),(['left','right'],'Both'),(['left'],'Left'),(['right'],'Right')]):
    x0 = .266+j*.183
    ax = fig.add_axes([x0,.18,.174,.62],aspect='equal')
    ax.set_xlim(-9,9)
    ax.set_ylim(-5.6,10)
    ax.axis('off')
    def box(rec, fc, ec, hatch=None, z=1):
        a, b, c, d = rec
        ax.add_patch(Rectangle((a,b),c-a,d-b,fc=fc,ec=ec,hatch=hatch,lw=.9,zorder=z))
    box(shapes['base'],'#bad8e2',ink)
    for side in state:
        box(shapes[side],'#e4f2f5',cold,'////')
    for rec in shapes['probes']:
        box(rec,'#f7c69b',warm,None,3)
    fig.text(x0+.087,.088,label,ha='center',fontsize=8.8,color=ink)
fig.savefig(Path(__file__).with_suffix('.pdf'),metadata={'CreationDate':None,'ModDate':None})
