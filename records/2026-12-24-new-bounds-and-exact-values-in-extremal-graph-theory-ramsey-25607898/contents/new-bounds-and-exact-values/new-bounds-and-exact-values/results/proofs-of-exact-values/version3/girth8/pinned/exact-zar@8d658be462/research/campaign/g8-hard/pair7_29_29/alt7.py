import sys; sys.argv=['hit7.py','1']; exec(open('hit7.py').read().split("if __name__=='__main__'")[0])
import itertools
top=sorted(live,key=lambda k:-mm[k])
# all closing pairs / triples: first pairs, then sets avoiding one of the three
A3=[(3,'4:3.3.4 4:3.3.4 4:3.3.4'),(4,'3:3.4 3:3.4 4:3.3.4 4:3.3.4'),(4,'3:3.4 3:4.4 3:4.4 4:3.3.4')]
for bad in [[A3[0]],[A3[1]],[A3[2]],A3]:
    c={k:1 for k in live}
    for b in bad: c[b]=50
    r,it=search(c,70); print('avoid',[b[1] for b in bad],'->',r,it,flush=True)
