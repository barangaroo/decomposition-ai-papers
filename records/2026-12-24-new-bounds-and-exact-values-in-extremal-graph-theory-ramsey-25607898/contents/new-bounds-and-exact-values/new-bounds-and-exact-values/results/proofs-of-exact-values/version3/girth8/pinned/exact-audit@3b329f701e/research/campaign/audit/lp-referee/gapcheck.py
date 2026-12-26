#!/usr/bin/env python3
"""gapcheck.py DIR m n e GAPS.json : are the degree pairs of my own list that have no certificate in pairfar_m_n_e.jsonl exactly those of GAPS.json?  (The certificates themselves: lpcheck2.py.)"""
import sys,json
G=json.load(open(sys.argv[5])); sys.argv=sys.argv[:5]; exec(open('lpcheck.py').read().split("if __name__=='__main__':")[0])
P={(tuple(sorted(r)),tuple(sorted(c))) for r,c in degree_pairs()}; H={(tuple(sorted(z[0])),tuple(sorted(z[1]))) for z in map(json.loads,open(f'{D}/pairfar_{t}.jsonl'))}; g={(tuple(sorted(a)),tuple(sorted(b))) for a,b in G}
print(t,'own pairs',len(P),'without certificate',len(P-H),'gaps file',len(g),'equal' if P-H==g else 'DIFFERENT','; certificates off my list',len(H-P))
