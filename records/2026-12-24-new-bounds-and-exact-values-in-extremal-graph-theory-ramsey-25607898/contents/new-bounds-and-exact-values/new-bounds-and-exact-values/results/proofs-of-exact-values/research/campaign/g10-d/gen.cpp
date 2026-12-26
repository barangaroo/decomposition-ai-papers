// one level: read parents (binary records), add one vertex on side X, output all children with e>=need, dedupe
// record: m rows of uint32 column masks, m,n fixed per file.
#define MAXN 64
#define WORDSIZE 64
#include "nauty.h"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <unordered_set>
#include <thread>
#include <mutex>
#include <algorithm>
#include <cstring>
#include <map>
#include <atomic>
using namespace std;
typedef vector<uint32_t> Gr; // rows
static int A,B,need; static bool addrow;
static const int SH=64;
struct Shard{mutex mu; unordered_set<string> s;};
static Shard sh[SH];
static string canon(const uint32_t*r,int m,int n){
  graph g[64],cg[64]; int lab[64],ptn[64],orb[64]; static thread_local DEFAULTOPTIONS_GRAPH(o); statsblk st;
  o.getcanon=TRUE;o.defaultptn=FALSE; int N=m+n; EMPTYGRAPH(g,1,N);
  for(int a=0;a<m;a++){uint32_t x=r[a];while(x){int j=__builtin_ctz(x);x&=x-1;ADDONEEDGE(g,a,m+j,1);}}
  for(int i=0;i<N;i++){lab[i]=i;ptn[i]=1;} ptn[m-1]=0;ptn[N-1]=0;
  densenauty(g,lab,ptn,orb,&o,&st,1,N,cg);
  string s(4*m,'\0'); uint32_t*p=(uint32_t*)&s[0];
  for(int a=0;a<m;a++){uint32_t v=0;for(int j=0;j<n;j++)if(ISELEMENT(GRAPHROW(cg,a,1),m+j))v|=1u<<j;p[a]=v;}
  return s;
}
static void ext(const uint32_t*r){
  // parent has A rows,B cols. new vertex attaches to side S (cols if addrow)
  int s=addrow?B:A, o=addrow?A:B; uint32_t T[32]; // T[o-side vertex] = mask over s-side
  if(addrow) memcpy(T,r,4*A); else for(int j=0;j<B;j++){T[j]=0;for(int a=0;a<A;a++)if(r[a]>>j&1)T[j]|=1u<<a;}
  int e=0; for(int i=0;i<o;i++)e+=__builtin_popcount(T[i]);
  uint32_t D1[32]={0}; for(int i=0;i<o;i++){uint32_t x=T[i];while(x){int v=__builtin_ctz(x);x&=x-1;D1[v]|=T[i];}}
  for(int v=0;v<s;v++)D1[v]|=1u<<v;
  uint32_t ok[32]; for(int v=0;v<s;v++){uint32_t R=D1[v];for(int k=0;k<2;k++){uint32_t Q=R,x=R;while(x){int u=__builtin_ctz(x);x&=x-1;Q|=D1[u];}R=Q;} ok[v]=~R&((s==32?0:(1u<<s))-1);}
  int md=99; int c[33]={0}; for(int i=0;i<o;i++){int d=__builtin_popcount(T[i]);md=min(md,d);}
  // new vertex must have minimum degree on its side: d<=md (parents' other vertices unchanged on that side)
  int lo=max(0,need-e);
  vector<string> out;
  auto emit=[&](uint32_t S){ uint32_t q[33]; int M=A,N=B;
    if(addrow){memcpy(q,r,4*A);q[A]=S;M++;} else {for(int a=0;a<A;a++)q[a]=r[a]|((S>>a&1)<<B);N++;}
    string t=canon(q,M,N); size_t h=hash<string>()(t); Shard&z=sh[h%SH]; lock_guard<mutex> l(z.mu); z.s.insert(move(t)); };
  auto rec=[&](auto&&f,uint32_t S,uint32_t cand,int d)->void{ if(d>=lo)emit(S); if(d==md)return; if(d+__builtin_popcount(cand)<lo)return;
    while(cand){int v=__builtin_ctz(cand);cand&=cand-1;f(f,S|1u<<v,cand&ok[v],d+1);} };
  if(lo<=md)rec(rec,0,s==32?~0u:((1u<<s)-1),0);
}
int main(int c,char**v){ // gen A B addrow need in out
  A=atoi(v[1]);B=atoi(v[2]);addrow=atoi(v[3]);need=atoi(v[4]);
  FILE*f=fopen(v[5],"rb");fseek(f,0,SEEK_END);long z=ftell(f)/4;rewind(f);vector<uint32_t>d(z);if(fread(d.data(),4,z,f)!=(size_t)z)return 1;fclose(f);
  long np=z/A; vector<thread>t; atomic<long> nx{0}; int nt=c>7?atoi(v[7]):4;
  for(int i=0;i<nt;i++)t.emplace_back([&]{long k;while((k=nx.fetch_add(64))<np)for(long q=k;q<min(np,k+64);q++)ext(&d[q*A]);});
  for(auto&x:t)x.join();
  map<int,long>h; f=fopen(v[6],"wb"); long tot=0; for(auto&q:sh)for(auto&g:q.s){int e=0;for(size_t i=0;i<g.size()/4;i++)e+=__builtin_popcount(((uint32_t*)g.data())[i]);h[e]++;tot++;fwrite(g.data(),1,g.size(),f);}fclose(f);
  printf("(%d,%d) e>=%d parents %ld -> %ld :",A+addrow,B+!addrow,need,np,tot);for(auto&p:h)printf(" e%d:%ld",p.first,p.second);puts("");
}
