// Copy of th_enc.cpp (g10-theory) plus exact totals of column and row degrees; see README.md, 'Profile pairs'.
// CNF encoder for one root configuration. Input is written by local.py:spec (format documented there).
// Models = bipartite graphs, girth>=10, >=E edges, extending the fixed entries, with the listed degree ranges, local types and
// lex-leader symmetry breaking (row blocks, column block, sibling subtrees). Soundness: README.md section 5.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int m,n,E,nv=0; vector<V> cl; int T;
int nw(){return ++nv;}
void add(V c){V d;for(int x:c){if(x==T)return;if(x==-T)continue;d.push_back(x);}cl.push_back(d);}
int main(int argc,char**argv){
  cin>>m>>n>>E; T=nw(); cl.push_back({T}); vector<V> x(m,V(n)); int ones=0;
  for(int i=0;i<m;i++){string s;cin>>s;for(int j=0;j<n;j++){x[i][j]=s[j]=='1'?T:s[j]=='0'?-T:nw();ones+=s[j]=='1';}}
  V rmin(m),rmax(m),cmin(n),cmax(n),rb(m),cb(n);
  for(int&a:rmin)cin>>a;for(int&a:rmax)cin>>a;for(int&a:cmin)cin>>a;for(int&a:cmax)cin>>a;for(int&a:rb)cin>>a;for(int&a:cb)cin>>a;
  // counters
  auto counter=[&](V l,int K,bool both){ // returns outputs o[1..K]: o[k] <-> at least k (forward & backward)
    V p(K+1,-T);p[0]=T; for(int v:l){ if(v==-T)continue; V q(K+1);q[0]=T; for(int k=1;k<=K;k++){
        if(v==T){q[k]=p[k-1];continue;} if(p[k-1]==-T){q[k]=-T;continue;}
        if(p[k]==T){q[k]=T;continue;}
        int z=nw();q[k]=z; add({-z,p[k],v});add({-z,p[k],p[k-1]});add({z,-p[k]});add({z,-p[k-1],-v}); }
      p=q;} return p;};
  for(int i=0;i<m;i++){V l(x[i]);int K=min(n,rmax[i]+1);V o=counter(l,K,1);if(rmin[i]>0){if(rmin[i]>K)add({});else add({o[rmin[i]]});}if(rmax[i]<n)add({-o[rmax[i]+1]});}
  for(int j=0;j<n;j++){V l;for(int i=0;i<m;i++)l.push_back(x[i][j]);int K=min(m,cmax[j]+1);V o=counter(l,K,1);if(cmin[j]>0){if(cmin[j]>K)add({});else add({o[cmin[j]]});}if(cmax[j]<m)add({-o[cmax[j]+1]});}
  {V l;for(int j=0;j<n;j++)for(int i=0;i<m;i++)if(x[i][j]!=T)l.push_back(x[i][j]); int K=E-ones; if(K>0){V o=counter(l,K,1);add({o[K]});}}
  // types: nk, ks...; nt, each: counts per k; forced type per row (-1 unknown); forced degree index per col (-1); then nbad: k-index, size, types...
  {int nk;cin>>nk;V ks(nk);for(int&a:ks)cin>>a;int nt;cin>>nt;vector<V> A(nt,V(nk));for(auto&a:A)for(int&b:a)cin>>b;
   V ft(m),fd(n);for(int&a:ft)cin>>a;for(int&a:fd)cin>>a;
   vector<V> tv(m,V(nt)),dg(n,V(nk));
   for(int i=0;i<m;i++){V d;for(int t=0;t<nt;t++){tv[i][t]=ft[i]>=0?(ft[i]==t?T:-T):nw();d.push_back(tv[i][t]);}if(ft[i]<0){add(d);for(int a=0;a<nt;a++)for(int b=a+1;b<nt;b++)add({-d[a],-d[b]});}}
   for(int j=0;j<n;j++){V d;for(int k=0;k<nk;k++){dg[j][k]=fd[j]>=0?(fd[j]==k?T:-T):nw();d.push_back(dg[j][k]);}if(fd[j]<0){add(d);for(int a=0;a<nk;a++)for(int b=a+1;b<nk;b++)add({-d[a],-d[b]});
      V l;for(int i=0;i<m;i++)l.push_back(x[i][j]);V o=counter(l,ks[nk-1]+1,1);for(int k=0;k<nk;k++){add({-d[k],o[ks[k]]});add({-d[k],-o[ks[k]+1]});}}}
   auto AND=[&](int a,int b){if(a==-T||b==-T)return -T;if(a==T)return b;if(b==T)return a;int z=nw();add({-z,a});add({-z,b});add({z,-a,-b});return z;};
   for(int i=0;i<m;i++)if(ft[i]<0)for(int k=0;k<nk;k++){int M=0;for(auto&a:A)M=max(M,a[k]);V l;for(int j=0;j<n;j++)l.push_back(AND(x[i][j],dg[j][k]));V o=counter(l,M+1,1);for(int t=0;t<nt;t++){if(A[t][k])add({-tv[i][t],o[A[t][k]]});add({-tv[i][t],-o[A[t][k]+1]});}}
   int nb;cin>>nb;vector<pair<int,V>> B(nb);for(auto&b:B){int z;cin>>b.first>>z;b.second=V(z);for(int&a:b.second)cin>>a;}
   vector<vector<V>> O(n);
   for(int j=0;j<n;j++){vector<V>&o=O[j];o=vector<V>(nt);for(int t=0;t<nt;t++){V l;for(int i=0;i<m;i++)l.push_back(AND(x[i][j],tv[i][t]));o[t]=counter(l,3,1);}
     for(auto&b:B){V c={-dg[j][b.first]};map<int,int> q;for(int t:b.second)q[t]++;for(auto&z:q)c.push_back(-o[z.first][z.second]);add(c);}}
   // exact totals (pairs.py): nk counts of columns per degree index; then groups of row types with their exact number of rows
   auto exact=[&](V l,int k){V o=counter(l,k+1,1);if(k>0)add({o[k]});add({-o[k+1]});};
   {int c0;for(int k=0;k<nk;k++){cin>>c0;V l;for(int j=0;j<n;j++)l.push_back(dg[j][k]);exact(l,c0);}
    int ng;cin>>ng;for(int g=0;g<ng;g++){int z;cin>>c0>>z;V l;for(int a=0;a<z;a++){int t;cin>>t;for(int i=0;i<m;i++)l.push_back(tv[i][t]);}exact(l,c0);}}
   // per-column forbidden multisets of row types (columns at distance 3, given their parent row's configuration)
   {int nx;cin>>nx;for(int g=0;g<nx;g++){int j,z;cin>>j>>z;map<int,int> q;for(int a=0;a<z;a++){int t;cin>>t;q[t]++;}V c;for(auto&y:q)c.push_back(-O[j][y.first][y.second]);add(c);}}
  }
  // c,p
  vector<vector<V>> c(m,vector<V>(m,V(n,-T))); vector<V> p(m,V(m,-T));
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){ bool one=false; V u;
    for(int j=0;j<n;j++){int s=x[a][j],t=x[b][j],z; if(s==-T||t==-T)z=-T; else if(s==T)z=t; else if(t==T)z=s; else {z=nw();add({-z,s});add({-z,t});add({z,-s,-t});}
      c[a][b][j]=c[b][a][j]=z; if(z==T)one=true; if(z!=-T)u.push_back(z);}
    for(size_t i=0;i<u.size();i++)for(size_t k=i+1;k<u.size();k++)add({-u[i],-u[k]});
    int q; if(one)q=T; else if(u.empty())q=-T; else if(u.size()==1)q=u[0]; else {q=nw(); V d={-q};for(int z:u){add({q,-z});d.push_back(z);}add(d);}
    p[a][b]=p[b][a]=q; }
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int d=0;d<m;d++)if(d!=a&&d!=b){ if(p[a][d]==-T||p[b][d]==-T)continue; for(int j=0;j<n;j++)if(c[a][b][j]!=-T)add({-c[a][b][j],-p[b][d],-p[a][d],x[d][j]});}
  for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int d=a+1;d<m;d++)for(int e=b+1;e<m;e++){ // cycle a-b-d-e, diagonals (a,d),(b,e)
    if(a==b||a==e||d==b||d==e)continue; int P=p[a][b],Q=p[b][d],R=p[d][e],S=p[e][a]; if(P==-T||Q==-T||R==-T||S==-T)continue; add({-P,-Q,-R,-S,p[a][d]}); }
  // lex: adjacent equal blocks nonincreasing
  auto lex=[&](V A,V B){ // A>=B
    int eq=T; for(size_t i=0;i<A.size();i++){ if(eq==-T)break; if(A[i]==B[i])continue; add({-eq,A[i],-B[i]}); if(i+1==A.size())break; int z=nw(); /* z true if eq and A==B so far */ add({z,-eq,A[i],B[i]});add({z,-eq,-A[i],-B[i]}); eq=z; } };
  for(int i=0;i+1<m;i++)if(rb[i]>=0&&rb[i]==rb[i+1])lex(x[i],x[i+1]);
  for(int j=0;j+1<n;j++)if(cb[j]>=0&&cb[j]==cb[j+1]){V A,B;for(int i=0;i<m;i++){A.push_back(x[i][j]);B.push_back(x[i][j+1]);}lex(A,B);}
  {int np;if(cin>>np)for(int z=0;z<np;z++){int a,b,l;cin>>a>>b>>l;V A,B;for(int i=0;i<l;i++)for(int j=0;j<n;j++)if(cb[j]>=0){A.push_back(x[a+i][j]);B.push_back(x[b+i][j]);}lex(A,B);}}
  string s="p cnf "+to_string(nv)+" "+to_string(cl.size())+"\n"; for(auto&c:cl){for(int v:c){s+=to_string(v);s+=' ';}s+="0\n";} fwrite(s.data(),1,s.size(),stdout);
}
