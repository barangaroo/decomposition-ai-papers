# optimistic version of the Chen-Horsley-Mammoliti / Davies-Gill-Horsley LP for s=t=2 (coefficients clipped at 0, integer n_i)
from ortools.linear_solver import pywraplp
def B(m,n):
    s=pywraplp.Solver.CreateSolver('SCIP'); x=[s.IntVar(0,n,'') for i in range(m+1)]
    s.Add(sum(x)==n); s.Add(sum(i*(i-1)//2*x[i] for i in range(m+1))<=m*(m-1)//2)
    for k in range(2,m+1):
        a=(m-1)%(k-1)
        s.Add(sum((i*(k-1-a) if i>=k else i*max(0,i-1-a))*x[i] for i in range(m+1))<=m*((m-1)//(k-1))*(k-1-a))
    s.Maximize(sum(i*x[i] for i in range(m+1))); assert s.Solve()==0; return round(s.Objective().Value())
for m,n in((23,25),(24,26),(50,57),(50,53),(21,21)): print(m,n,B(m,n),B(n,m))
