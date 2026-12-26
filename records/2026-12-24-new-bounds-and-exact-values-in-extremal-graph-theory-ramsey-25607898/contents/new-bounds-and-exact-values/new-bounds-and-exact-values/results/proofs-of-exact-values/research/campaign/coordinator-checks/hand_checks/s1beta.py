# Omitted structure in Case I, beta, s=1: count quads of trace 1 forced through the five points of F1
# points: c(A), P12,P13,P14,o1 on F1; Q on F2,F3,F4; R2,R3,R4 three each. n3,n4,delta from the formulas.
low={'P12':({1,2},0),'P13':({1,3},0),'P14':({1,4},0),'o1':({1},1),'Q':({2,3,4},0)}
low.update({f'r{k}{j}':({k},int(j==0)) for k in(2,3,4) for j in range(3)})
i={x:int(1 in S) for x,(S,_) in low.items()}
delta={x:1+O-i[x] for x,(S,O) in low.items()}
print("delta",delta,"sum",sum(delta.values()),"= 2*doubles",2*(9-2))
t1={x:7-2*len(S)-O-delta[x] for x,(S,O) in low.items()}
f1=sum(t1[x] for x in('P12','P13','P14','o1'))
print("trace-1 quads through low points of F1",f1,"+3 through c =",f1+3,"; available",22-1-7)
