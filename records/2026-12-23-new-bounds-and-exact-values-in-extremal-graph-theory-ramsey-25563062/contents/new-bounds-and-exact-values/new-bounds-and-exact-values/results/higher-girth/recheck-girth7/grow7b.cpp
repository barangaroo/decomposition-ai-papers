// randomised: start graph, delete r random/low-degree vertices, add vertices to reach n, each joined to a large set pairwise at distance>=5; then greedy extra edges (dist>=6).
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B; int N; vector<B> A; mt19937 R;
B ball(int v,int r){B b=(B)1<<v,f=b;for(int i=0;i<r;i++){B g=0;B t=f;while(t){int u=(uint64_t)t?__builtin_ctzll((uint64_t)t):64+__builtin_ctzll((uint64_t)(t>>64));t&=t-1;g|=A[u];}f=g&~b;b|=g;}return b;}
int pc(B x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int main(int c,char**a){ifstream f(a[1]);int n0,m;f>>n0>>m;vector<B>A0(n0,0);for(int i=0,x,y;i<m;i++){f>>x>>y;A0[x]|=(B)1<<y;A0[y]|=(B)1<<x;}
R.seed(atoi(a[2]));double T=atof(a[3]);map<int,int>best;auto t0=chrono::steady_clock::now();long it=0;
while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){it++;A=A0;int r=R()%5;vector<int>keep(n0);iota(keep.begin(),keep.end(),0);
 // delete r vertices, clustered half the time
 set<int>del;int s=R()%n0;while((int)del.size()<r){if(R()%2&&del.size()){int z=*next(del.begin(),R()%del.size());B t=A0[z];int k=R()%pc(t);while(k--)t&=t-1;del.insert((uint64_t)t?__builtin_ctzll((uint64_t)t):64+__builtin_ctzll((uint64_t)(t>>64)));}else del.insert(R()%n0);}
 vector<int>id(n0,-1);int n=0;for(int i=0;i<n0;i++)if(!del.count(i))id[i]=n++;vector<B>C(n,0);int e=0;for(int i=0;i<n0;i++)if(id[i]>=0)for(int j=0;j<n0;j++)if(id[j]>=0&&(A0[i]>>j&1)){C[id[i]]|=(B)1<<id[j];e++;}e/=2;A=C;
 if(e>best[n])best[n]=e;
 while(n<atoi(a[4])){vector<B>b(n);for(int i=0;i<n;i++)b[i]=ball(i,4);vector<int>S;
  for(int t=0;t<60;t++){vector<int>Q;B fb=0;B all=(((B)1)<<n)-1;while(all&~fb){B av=all&~fb;int bi=-1,bs=999;for(int q=0;q<4;q++){int k=R()%pc(av);B t2=av;while(k--)t2&=t2-1;int u=(uint64_t)t2?__builtin_ctzll((uint64_t)t2):64+__builtin_ctzll((uint64_t)(t2>>64));int sc=pc(b[u]&av);if(sc<bs){bs=sc;bi=u;}}Q.push_back(bi);fb|=b[bi];}
   if(Q.size()>S.size()||(Q.size()==S.size()&&R()%3==0))S=Q;}
  A.push_back(0);for(int u:S){A[u]|=(B)1<<n;A[n]|=(B)1<<u;}n++;e+=S.size();
  // extra edges at distance>=6
  vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);for(int u:o){B x=((((B)1)<<n)-1)&~ball(u,5);if(x){int v=(uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));A[u]|=(B)1<<v;A[v]|=(B)1<<u;e++;}}
  if(e>best[n])best[n]=e;}}
 printf("%s it=%ld ",a[1],it);for(auto&p:best)if(p.first>=atoi(a[5]))printf("%d:%d ",p.first,p.second);puts("");}
