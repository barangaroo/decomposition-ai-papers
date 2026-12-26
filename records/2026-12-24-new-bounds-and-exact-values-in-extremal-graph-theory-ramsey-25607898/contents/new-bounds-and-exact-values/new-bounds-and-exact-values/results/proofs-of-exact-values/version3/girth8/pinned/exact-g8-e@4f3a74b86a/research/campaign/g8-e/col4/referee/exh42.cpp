// Exhaustive backtracking, no SAT: all ways to complete the ball of a size-4 line of a given type to a girth-8 geometry
// (line sizes 3,4, all degrees >= 3) on M points.  Prints every realised (degree histogram, y, z) with z <= env ZM (size-2 lines allowed).  usage: exh42 M then d f h four times
#include <bits/stdc++.h>
using namespace std; typedef uint32_t U; int M,ny,nz,ZM; U nb[32]; int dg[32]; set<vector<int>> out; vector<U> cur; int stopv=-1; vector<vector<U>> got; vector<vector<int>> grp; unsigned long long nodes=0,leaves=0;
bool ok(int a,int b){return !(nb[a]>>b&1)&&!(nb[a]&nb[b]);}
int N3=-1,N4=0,YM=0; bool capbad(int v){ if(N3<0)return false; if(ny>YM)return true; int a=0,b=0; for(int i=0;i<M;i++){ if(dg[i]>4)return true; if(dg[i]==4)b++; else if(i<v)a++; } return a>N3||b>N4; }
void rec(int v,U last);
bool prune(int v){ // points >= v still to be decided: lines to come use points >= v only
  for(int u=v;u<M;u++) if(dg[u]<3){int c=0;for(int w=v;w<M;w++) if(w!=u&&ok(u,w))c++; int need=3-dg[u]; if(c<2*need-min(need,max(0,ZM-nz))) return true;} return false;}
void add(int*l,int k,int v,U key){ U s=0;for(int i=0;i<k;i++)s|=1u<<l[i]; U sv[4];for(int i=0;i<k;i++){sv[i]=nb[l[i]];nb[l[i]]|=s&~(1u<<l[i]);dg[l[i]]++;} ny+=k==4; nz+=k==2; cur.push_back(s);
  rec(v,key); cur.pop_back(); ny-=k==4; nz-=k==2; for(int i=0;i<k;i++){nb[l[i]]=sv[i];dg[l[i]]--;} }
void rec(int v,U last){ nodes++; if(v==stopv){ if(!prune(v)) got.push_back(cur); return; }
  if(v==M){if(N3>=0&&(capbad(v)||ny!=YM))return;leaves++;vector<int>h(12,0);for(int i=0;i<M;i++)h[dg[i]]++;h.push_back(ny);h.push_back(nz);if(out.insert(h).second){for(int d=3;d<12;d++)printf("%d ",h[d]);printf("%d %d\n",ny,nz);fflush(stdout);}return;}
  if(capbad(v)||prune(v))return;
  if(dg[v]>=3) rec(v+1,0);              // v finished
  // add one more line whose smallest point is v; lines through v in increasing order of their second point
  for(int a=max<int>(v+1,last);a<M;a++) if(ok(v,a)){ if(nz<ZM){int q[2]={v,a}; add(q,2,v,a+1);} for(int b=a+1;b<M;b++) if(ok(v,b)&&ok(a,b)){
    int l[4]={v,a,b,0}; add(l,3,v,a+1); for(int c=b+1;c<M;c++) if(ok(v,c)&&ok(a,c)&&ok(b,c)){l[3]=c;add(l,4,v,a+1);} }}}
// states whose points < v are decided, up to the ball automorphisms fixing {4..v-1} setwise
vector<vector<U>> dedupe(vector<vector<U>>&S,int v){ vector<vector<int>> H; for(auto&p:grp){bool o=true;for(int i=4;i<v;i++)o&=p[i]<v;if(o)H.push_back(p);}
  set<vector<U>> seen,rep; for(auto s:S){ sort(s.begin(),s.end()); vector<U> best=s,t(s.size()); if(rep.count(s))continue;
    for(auto&p:H){ for(size_t i=0;i<s.size();i++){U x=0;for(U y=s[i];y;y&=y-1)x|=1u<<p[__builtin_ctz(y)];t[i]=x;} sort(t.begin(),t.end()); if(t<best)best=t; } rep.insert(best);} 
  return vector<vector<U>>(rep.begin(),rep.end()); }
void load(const vector<U>&s,int sg){ for(U m:s){ for(U y=m;y;y&=y-1){int a=__builtin_ctz(y); if(sg>0){nb[a]|=m&~(1u<<a);dg[a]++;}else{nb[a]&=~(m&~(1u<<a));dg[a]--;}} ny+=sg*(__builtin_popcount(m)==4); nz+=sg*(__builtin_popcount(m)==2);} cur= sg>0?s:vector<U>(); }
int main(int n,char**A){ M=atoi(A[1]);ny=1;ZM=atoi(getenv("ZM"));if(getenv("N3")){N3=atoi(getenv("N3"));N4=atoi(getenv("N4"));YM=atoi(getenv("YM"));}int v=4;auto L=[&](vector<int>l){for(int a:l){dg[a]++;for(int b:l)if(a!=b)nb[a]|=1u<<b;}};L({0,1,2,3});
  for(int g=0;g<4;g++){int d=atoi(A[2+3*g]),f=atoi(A[3+3*g]),h=atoi(A[4+3*g]);nz+=h;for(int i=0;i<d-1;i++){int k=i<f?3:i<d-1-h?2:1;vector<int>l{g};while(k--)l.push_back(v++);ny+=i<f;L(l);}}
  if(v>M)return 1;
  { // full automorphism group of the ball, built directly: root perm x line perms x point perms x outer perms, kept only up to a size limit
    vector<vector<vector<int>>> bl(4); int q=4; vector<array<int,3>> ty; for(int g=0;g<4;g++){int d=atoi(A[2+3*g]),f=atoi(A[3+3*g]),h=atoi(A[4+3*g]);ty.push_back({d,f,h});for(int i=0;i<d-1;i++){vector<int>l;for(int k=i<f?3:i<d-1-h?2:1;k--;)l.push_back(q++);bl[g].push_back(l);}}
    vector<int> id(M);iota(id.begin(),id.end(),0); vector<vector<int>> gens; auto sw=[&](vector<pair<int,int>> z){auto p=id;for(auto&e:z)swap(p[e.first],p[e.second]);gens.push_back(p);};
    for(int g=0;g<4;g++)for(size_t i=0;i<bl[g].size();i++){auto&l=bl[g][i];for(size_t j=1;j<l.size();j++)sw({{l[j-1],l[j]}});
      if(i&&bl[g][i-1].size()==l.size()){vector<pair<int,int>>z;for(size_t j=0;j<l.size();j++)z.push_back({bl[g][i-1][j],l[j]});sw(z);}}
    for(int g=1;g<4;g++)if(ty[g]==ty[g-1]){vector<pair<int,int>>z{{g-1,g}};for(size_t i=0;i<bl[g].size();i++)for(size_t j=0;j<bl[g][i].size();j++)z.push_back({bl[g-1][i][j],bl[g][i][j]});sw(z);}
    for(int a=q+1;a<M;a++)sw({{a-1,a}});
    set<vector<int>> G{id};vector<vector<int>> Q{id};for(size_t i=0;i<Q.size()&&Q.size()<3000000;i++)for(auto&g:gens){vector<int>r(M);for(int j=0;j<M;j++)r[j]=g[Q[i][j]];if(G.insert(r).second)Q.push_back(r);} grp=Q; fprintf(stderr,"group %zu\n",Q.size()); }
  vector<vector<U>> S{{}}; int at=4; vector<int> lv{5,6}; if(!getenv("NO8"))lv.push_back(8); for(int nx:lv){ stopv=nx; got.clear(); for(auto&s:S){load(s,1);rec(at,0);load(s,-1);} fprintf(stderr,"level %d raw %zu ",nx,got.size()); {size_t h=0;for(auto&p:grp){bool o=true;for(int i=4;i<nx;i++)o&=p[i]<nx;h+=o;} S= got.size()*h<2000000000ull ? dedupe(got,nx):got;} fprintf(stderr,"reps %zu\n",S.size()); at=nx; }
  stopv=-1; size_t c=0; for(auto&s:S){load(s,1);rec(at,0);load(s,-1); if(++c%20000==0)fprintf(stderr,"%zu nodes %llu\n",c,nodes);} fprintf(stderr,"nodes %llu leaves %llu kinds %zu\n",nodes,leaves,out.size()); printf("END\n"); }
