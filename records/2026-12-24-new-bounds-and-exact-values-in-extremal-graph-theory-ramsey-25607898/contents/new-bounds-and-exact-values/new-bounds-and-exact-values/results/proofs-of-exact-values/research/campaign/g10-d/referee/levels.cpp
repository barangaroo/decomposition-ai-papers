// Independent enumerator of depth-4 tree types, level by level (D1 degrees, then D2 degrees, then D3 degrees).
// Different design from ../enum.cpp: after the D2 level R and C(root) are exact, so B is tested exactly and |D4| is confined to an interval.
// usage: levels m n E rowmin colmin Ufile > trees.txt      no degree cap is assumed.
// Pruning used (each is a necessary condition for a graph with the root chosen as in the README):
//  P1 R<=m, C<=n, B(R,C) for the root with exact R,C
//  P2 max(|D3|(cmin-1), E-U(m-R,n-C)-(R-1+C)) <= A <= m-R                 (minimum degree, D4, size)
//  P3 for a in D2: C(a) >= r_a+(d0-1)+sum_{siblings b}(r_b-1)+|D4 below a|(rmin-1), and (C(a),r_a) <= (C,d0)
//  P4 deletion lemma for every S inside the part of the tree whose degrees are already fixed
// output line: col ; col ; ..   col = e:row,row,..  row = r(c.c.c)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <string>
#include <algorithm>
using namespace std;
typedef vector<int> V;
static int m,n,E,rmin,cmin,U[64][64]; static const int BIG=1000000;
static int up(int a,int b){ int x=U[a][b]; if(x<0){fprintf(stderr,"no U(%d,%d)\n",a,b);exit(3);} return x; }
// tab[s][t] = least number of edges meeting a set of s rows, t columns; two tables: subtree root outside / inside S
struct Tb{ int s,t; V o,i; Tb(int s=0,int t=0):s(s),t(t),o((s+1)*(t+1),BIG),i((s+1)*(t+1),BIG){} int at(int a,int b)const{return a*(t+1)+b;} };
static bool delOK(const Tb&x){
  if(x.s>m||x.t>n) return false;
  for(int a=0;a<=x.s;a++)for(int b=0;b<=x.t;b++){ int w=min(x.o[x.at(a,b)],x.i[x.at(a,b)]); if(w<BIG && w+up(m-a,n-b)<E) return false; }
  return true; }
static Tb rowTb(int r,const V&c){ // c sorted increasing: the best t leaves are the t smallest
  Tb x(1,c.size()); int so=0,si=r; x.o[x.at(0,0)]=0; x.i[x.at(1,0)]=r;
  for(size_t t=1;t<=c.size();t++){ so+=c[t-1]; si+=c[t-1]-1; x.o[x.at(0,t)]=so; x.i[x.at(1,t)]=si; } return x; }
static void hang(Tb&p,const Tb&c){ Tb z(p.s+c.s,p.t+c.t);
  for(int a=0;a<=p.s;a++)for(int b=0;b<=p.t;b++){ int po=p.o[p.at(a,b)],pi=p.i[p.at(a,b)]; if(min(po,pi)>=BIG) continue;
    for(int k=0;k<=c.s;k++)for(int l=0;l<=c.t;l++){ int co=c.o[c.at(k,l)],ci=c.i[c.at(k,l)]; if(min(co,ci)>=BIG) continue; int q=z.at(a+k,b+l);
      z.o[q]=min(z.o[q],po+min(co,ci)); z.i[q]=min(z.i[q],pi+min(co,ci-1)); } }
  for(size_t q=0;q<z.o.size();q++){ z.o[q]=min(z.o[q],BIG); if(z.i[q]>=BIG-50) z.i[q]=BIG; if(z.o[q]>=BIG-50) z.o[q]=BIG; } p=z; }
static Tb colTb(int e){ Tb x(0,1); x.o[0]=0; x.i[1]=e; return x; }
static Tb rootTb(int d){ Tb x(1,0); x.o[0]=0; x.i[1]=d; return x; }

struct CT{ vector<V> leaf; V below; int A; Tb t; };   // leaf degrees per D2 row; |D4| below each row
static map<V,vector<CT>> memo;                         // key e,r1<=r2<=..
static void leaves(int k,int lo,int room,V&c,vector<V>&out){ if(!k){out.push_back(c);return;} for(int x=lo;(x-1)*k<=room;x++){c.push_back(x);leaves(k-1,x,room-(x-1),c,out);c.pop_back();} }
static void fillCol(const V&key,size_t i,int prev,int room,CT&cur,vector<CT>&out){
  if(i==key.size()){ if(delOK(cur.t)) out.push_back(cur); return; }
  int r=key[i]; static map<pair<int,int>,vector<V>> L; auto kk=make_pair(r,m); if(!L.count(kk)){V c;leaves(r-1,cmin,m,c,L[kk]);} const vector<V>&l=L[kk];
  int st=(i>1&&key[i-1]==r)?prev:0;
  for(int q=st;q<(int)l.size();q++){ int A=0; for(int c:l[q]) A+=c-1; if(A>room) continue;
    CT nx=cur; hang(nx.t,rowTb(r,l[q])); if(!delOK(nx.t)) continue;
    nx.leaf.push_back(l[q]); nx.below.push_back(A); nx.A+=A; fillCol(key,i+1,q,room-A,nx,out); } }
static const vector<CT>& types(const V&key){ auto it=memo.find(key); if(it!=memo.end()) return it->second;
  vector<CT> o; CT c; c.A=0; c.t=colTb(key[0]); fillCol(key,1,0,m-key[0],c,o); return memo[key]=o; }

static long total=0,skel=0; static map<pair<int,int>,long> H;
static int d0,R,C,Alo,Ahi; static vector<V> cols; static vector<const CT*> pick;
static void emit(){ total++; H[{d0,C}]++; for(size_t i=0;i<cols.size();i++){ printf("%s%d:",i?" ; ":"",cols[i][0]);
    for(size_t j=1;j<cols[i].size();j++){ printf("%s%d(",j>1?",":"",cols[i][j]); const V&l=pick[i]->leaf[j-1]; for(size_t k=0;k<l.size();k++)printf("%s%d",k?".":"",l[k]); printf(")"); } } puts(""); }
static void third(size_t i,int prev,int A,const Tb&t){
  if(i==cols.size()){ if(A>=Alo&&A<=Ahi) emit(); return; }
  int rest=0; for(size_t j=i+1;j<cols.size();j++)for(size_t k=1;k<cols[j].size();k++) rest+=(cols[j][k]-1)*(cmin-1);
  const V&key=cols[i]; const vector<CT>&ty=types(key); int sib=0; for(size_t k=1;k<key.size();k++) sib+=key[k]-1;
  for(int q=(i&&cols[i-1]==key)?prev:0;q<(int)ty.size();q++){ const CT&c=ty[q]; if(A+c.A+rest>Ahi) continue;
    bool good=true; for(size_t k=1;k<key.size()&&good;k++){ int Ca=key[k]+(d0-1)+(sib-(key[k]-1))+c.below[k-1]*(rmin-1); if(Ca>C||(Ca==C&&key[k]>d0)) good=false; }
    if(!good) continue;
    Tb z=t; hang(z,c.t); if(!delOK(z)) continue; pick.push_back(&c); third(i+1,q,A+c.A,z); pick.pop_back(); } }
static void second(const V&es,size_t i){   // D2 degrees of column i, equal-e columns in non-decreasing key order
  if(i==es.size()){ C=d0; for(auto&c:cols)for(size_t k=1;k<c.size();k++)C+=c[k]-1; if(C>n) return;
    if((m-1)+C+up(m-R,n-C)<E) return;
    Alo=max((C-d0)*(cmin-1),E-up(m-R,n-C)-(R-1+C)); Ahi=m-R; if(Alo>Ahi) return;
    Tb t=rootTb(d0); for(auto&c:cols){ Tb u=colTb(c[0]); for(size_t k=1;k<c.size();k++) hang(u,rowTb(c[k],V())); hang(t,u);} if(!delOK(t)) return;
    skel++; third(0,0,0,rootTb(d0)); return; }
  int used=d0; for(auto&c:cols)for(size_t k=1;k<c.size();k++)used+=c[k]-1; int room=n-used;
  vector<V> L; V c; // degree multisets, r>=rmin, sum(r-1)<=room
  struct G{ static void go(int k,int lo,int room,V&c,vector<V>&o){ if(!k){o.push_back(c);return;} for(int x=lo;(x-1)*k<=room;x++){c.push_back(x);go(k-1,x,room-(x-1),c,o);c.pop_back();} } };
  G::go(es[i]-1,rmin,room,c,L);
  for(auto&l:L){ V key; key.push_back(es[i]); key.insert(key.end(),l.begin(),l.end()); if(i&&es[i-1]==es[i]&&key<cols[i-1]) continue; cols.push_back(key); second(es,i+1); cols.pop_back(); } }
static void first(V&es,int k,int lo,int r){ if(!k){ R=r; second(es,0); return; } for(int e=lo;r+(e-1)*k<=m;e++){ es.push_back(e); first(es,k-1,e,r+e-1); es.pop_back(); if(e>m) break; } }
int main(int c,char**v){ if(c<7) return 2; m=atoi(v[1]);n=atoi(v[2]);E=atoi(v[3]);rmin=atoi(v[4]);cmin=atoi(v[5]); if(rmin<2||cmin<2){fprintf(stderr,"needs minimum degrees >= 2\n");return 2;}
  memset(U,-1,sizeof U); FILE*f=fopen(v[6],"r"); int a,b,x; while(fscanf(f,"%d %d %d",&a,&b,&x)==3) U[a][b]=U[b][a]=x;
  for(d0=rmin;d0<=n;d0++){ V es; first(es,d0,cmin,1); }
  for(auto&h:H) fprintf(stderr,"d0=%d C=%d: %ld\n",h.first.first,h.first.second,h.second);
  fprintf(stderr,"skeletons %ld trees %ld\n",skel,total); }
