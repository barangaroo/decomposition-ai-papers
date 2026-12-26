// Flexible bi-regular search: every vertex must end with degree r or m (vertex 0 forced to m).
// Keeps girth >= g. SA on penalty P = sum_v pen(deg v), pen(d)= d<r? r-d : (d==r||d==m ? 0 : min(d-r, m-d)); vertex 0: m-d.
// args: g n r m infile|- out seed secs T [tabu]
#include <bits/stdc++.h>
using namespace std;
static const int MAXN=512, MAXD=40;
int n,g,LIM,R,M; int deg_[MAXN], nb[MAXN][MAXD]; unsigned char adj[MAXN][MAXN]; long long tabu_[MAXN][MAXN];
mt19937_64 rng(1);
int pen(int v,int d){ if(v==0) return M-d; if(d<R) return R-d; if(d==R||d==M) return 0; return min(d-R,M-d);} 
bool wantsUp(int v){ int d=deg_[v]; if(v==0) return d<M; if(d<R) return true; if(d==R||d==M) return false; return (M-d)<=(d-R);} 
int P=0;
void addE(int a,int b){ P-=pen(a,deg_[a])+pen(b,deg_[b]); adj[a][b]=adj[b][a]=1; nb[a][deg_[a]++]=b; nb[b][deg_[b]++]=a; P+=pen(a,deg_[a])+pen(b,deg_[b]); }
void remE(int a,int b){ P-=pen(a,deg_[a])+pen(b,deg_[b]); adj[a][b]=adj[b][a]=0;
  for(int i=0;i<deg_[a];i++) if(nb[a][i]==b){nb[a][i]=nb[a][--deg_[a]];break;}
  for(int i=0;i<deg_[b];i++) if(nb[b][i]==a){nb[b][i]=nb[b][--deg_[b]];break;}
  P+=pen(a,deg_[a])+pen(b,deg_[b]); }
int dist_[MAXN],par_[MAXN],q_[MAXN],stamp_[MAXN],st=0;
void bfs(int s){ st++; int h=0,t=0; q_[t++]=s; stamp_[s]=st; dist_[s]=0; par_[s]=-1;
  while(h<t){int x=q_[h++]; if(dist_[x]>=LIM) continue; for(int i=0;i<deg_[x];i++){int y=nb[x][i]; if(stamp_[y]!=st){stamp_[y]=st;dist_[y]=dist_[x]+1;par_[y]=x;q_[t++]=y;}}}}
inline bool near(int v){return stamp_[v]==st;}
struct Op{int a,b;bool add;}; vector<Op> L; long long it=0;
void greedy(){ // add edges between up-wanting vertices that are far apart, only if it lowers P
  vector<int> D; for(int v=0;v<n;v++) if(wantsUp(v)&&deg_[v]<M) D.push_back(v); shuffle(D.begin(),D.end(),rng);
  for(int u:D){ if(!wantsUp(u)) continue; bfs(u); vector<int> C; for(int v:D) if(v!=u&&wantsUp(v)&&!near(v)) C.push_back(v);
    if(C.empty()) continue; int v=C[rng()%C.size()]; addE(u,v); L.push_back({u,v,true}); } }
string state(){ ostringstream o; o<<n<<"\n"; for(int i=0;i<n;i++) o<<deg_[i]<<(i+1<n?" ":"\n"); int E=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)E+=adj[a][b]; o<<E<<"\n";
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(adj[a][b]) o<<a<<" "<<b<<"\n"; return o.str(); }
int main(int argc,char**argv){
  if(argc<10){fprintf(stderr,"usage: g n r m in out seed secs T [tabu]\n");return 1;}
  g=atoi(argv[1]); n=atoi(argv[2]); R=atoi(argv[3]); M=atoi(argv[4]); LIM=g-2; string inf=argv[5],outf=argv[6]; rng.seed(atoll(argv[7]));
  double secs=atof(argv[8]),T=atof(argv[9]); int tabuLen=argc>10?atoi(argv[10]):30;
  for(int v=0;v<n;v++) P+=pen(v,0);
  if(inf!="-"){ ifstream in(inf); int N; in>>N; vector<int> tg(N); for(auto&x:tg) in>>x; int e; in>>e; vector<int> mp(N,-1);
    // vertex with max target becomes 0
    int h=max_element(tg.begin(),tg.end())-tg.begin(); int c=1; for(int i=0;i<N;i++) if(i==h) mp[i]=0; else mp[i]=c++;
    for(int i=0;i<e;i++){int a,b;in>>a>>b; a=mp[a]; b=mp[b]; if(a<n&&b<n&&a>=0&&b>=0&&!adj[a][b]&&deg_[a]<M&&deg_[b]<M){bfs(a); if(!near(b)) addE(a,b);}} }
  greedy(); L.clear();
  int best=P; string bestS=state(); fprintf(stderr,"start P=%d\n",P);
  auto t0=chrono::steady_clock::now(); uniform_real_distribution<double> U(0,1);
  while(P>0){ it++;
    if((it&255)==0){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
      if((it&((1<<17)-1))==0) fprintf(stderr,"it=%lld t=%.0f P=%d best=%d\n",it,el,P,best);}
    vector<int> B; for(int v=0;v<n;v++) if(pen(v,deg_[v])>0) B.push_back(v);
    int u=B[rng()%B.size()]; L.clear(); int P0=P;
    if(wantsUp(u)){
      bfs(u); int v=-1; vector<int> C; int bd=-1;
      bool full = U(rng)<0.3;
      for(int w=0;w<n;w++) if(w!=u&&!adj[u][w]&&deg_[w]<M&&(full||wantsUp(w))){int d=near(w)?dist_[w]:99; if(d>bd){bd=d;C.clear();} if(d==bd)C.push_back(w);} 
      if(C.empty()) continue; v=C[rng()%C.size()];
      while(true){ bfs(u); if(!near(v)) break; vector<pair<int,int>> Pp; int x=v; while(par_[x]>=0){Pp.push_back({par_[x],x}); x=par_[x];}
        vector<pair<int,int>> ok; for(auto&e:Pp) if(tabu_[e.first][e.second]<=it) ok.push_back(e);
        auto e= ok.empty()?Pp[rng()%Pp.size()]:ok[rng()%ok.size()]; remE(e.first,e.second); L.push_back({e.first,e.second,false}); }
      if(deg_[u]>=M||deg_[v]>=M){ for(int i=L.size()-1;i>=0;i--){ if(L[i].add) remE(L[i].a,L[i].b); else addE(L[i].a,L[i].b);} continue; }
      addE(u,v); L.push_back({u,v,true}); greedy();
    } else { // remove an edge at u, prefer neighbour that also wants down
      vector<int> C; for(int i=0;i<deg_[u];i++){int w=nb[u][i]; if(pen(w,deg_[w])>0&&!wantsUp(w)) C.push_back(w);} 
      int w = C.empty()? nb[u][rng()%deg_[u]] : C[rng()%C.size()];
      remE(u,w); L.push_back({u,w,false}); greedy(); }
    int delta=P-P0; bool acc= delta<=0 || (T>0&&U(rng)<exp(-delta/T));
    if(!acc){ for(int i=L.size()-1;i>=0;i--){ if(L[i].add) remE(L[i].a,L[i].b); else addE(L[i].a,L[i].b);} }
    else { for(auto&o:L) if(!o.add) tabu_[o.a][o.b]=tabu_[o.b][o.a]=it+tabuLen+rng()%(tabuLen+1);
      if(P<best){best=P; if(P==0){} } }
  }
  if(P==0){ ofstream o(outf); o<<state(); }
  double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("flex g=%d n=%d r=%d m=%d best=%d %s it=%lld t=%.1f\n",g,n,R,M,best,P==0?"SOLVED":"open",it,el); }
