"""settled.csv with prior-art marks. mark.py class_all.csv class_vs_base.csv"""
import csv,sys
P={'18,30':'CRS 1991 L4.3; Betten-Betten 2000 (non-existence)','18,31':'CRS 1991 L4.3; Betten-Betten 2000 (non-existence)','18,32':'Gruttmuller et al. 2005/06, g4(18)=33','18,33':'Betten-Betten 2000; arXiv:2507.06745','18,34':'Betten-Betten 2000','19,34':'Stanton 1988 via CRS 1991 L4.4','19,38':'CRS 1991 L4.4','19,39':'CRS 1991 L4.4','21,39':'CRS 1991 L3.15, L4.5','21,40':'CRS 1991 L4.5','21,38':'deletion from the (21,39) design','20,38':'deletion from the (21,39) design'}
A=list(csv.DictReader(open(sys.argv[1]))); B={(r['m'],r['n']):r for r in csv.DictReader(open(sys.argv[2]))}
w=csv.writer(open('settled.csv','w')); w.writerow('m n z survey_lb survey_ub status upper_from lower_from source'.split())
for r in A:
    k=(r['m'],r['n']); q=B.get(k)
    if q is None: st,src='NOT-NEW',P.get(','.join(k),'published baseline (base.csv)')
    elif k in (('23','25'),('24','26')): st,src='NO-SOURCE-FOUND (already counted, thread zar)',''
    elif 'deletion' in q['upper_from'] : st,src='NO-SOURCE-FOUND (corollary of another cell)',''
    else: st,src='NO-SOURCE-FOUND',''
    q=q or r; w.writerow([*k,r['z'],r['published_lb'],r['published_ub'],st,q['upper_from'],q['lower_from'],src])
