"""Verify a four-chromatic Euclidean unit-distance graph with rational abscissas.
Each integer triple (x,b,c) represents (x/42,(b*sqrt(3)+c*sqrt(5))/42).
Run with Python 3 and the accompanying JSON coordinates; no external packages.
"""
import json
import sys
from itertools import combinations

def edges(points):
    out=[]
    for (i,(x,b,c)),(j,(y,e,f)) in combinations(enumerate(points),2):
        dx,db,dc=x-y,b-e,c-f
        if db*dc==0 and dx*dx+3*db*db+5*dc*dc==42**2:
            out.append((i,j))
    return out

def solve(points, links, k):
    n=len(points)
    graph=[set() for _ in points]
    for i,j in links:
        graph[i].add(j);graph[j].add(i)
    palette=(1<<k)-1
    live=[palette]*n
    triangle=next((i,j,v) for i,j in links for v in graph[i]&graph[j])
    for col,v in enumerate(triangle):live[v]=1<<col
    visited=0
    def explore(live, todo):
        nonlocal visited
        visited+=1
        while todo:
            u=todo.pop()
            mark=live[u]
            for v in graph[u]:
                if live[v]&mark:
                    live[v]^=mark
                    if not live[v]:return None
                    if not live[v]&(live[v]-1):
                        todo.append(v)
        free=[v for v,m in enumerate(live) if m&(m-1)]
        if not free:return live
        i=min(free,key=lambda v:(bin(live[v]).count('1'),-len(graph[v])))
        bits=live[i]
        while bits:
            bit=bits&(-bits);bits-=bit;nxt=live.copy();nxt[i]=bit
            result=explore(nxt,[i])
            if result is not None:return result
        return None
    ans=explore(live,list(triangle))
    return ans,visited

def main():
    points=json.load(open(sys.argv[1]))
    assert all(len(x)==3 and all(isinstance(z,int) for z in x) for x in points)
    assert len(set(map(tuple,points)))==len(points)
    links=edges(points)
    print(len(points),'vertices',len(links),'edges')
    result,count=solve(points,links,3)
    assert result is None
    print('3-colour search exhausted',count,'nodes')
    if len(sys.argv)>2:
        cols=json.load(open(sys.argv[2]))
        assert len(cols)==len(points) and all(c in range(4) for c in cols)
        assert all(cols[i]!=cols[j] for i,j in links)
        print('proper four-colouring checked')
if __name__=='__main__':main()
