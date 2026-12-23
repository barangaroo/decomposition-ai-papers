// Local search for (degree-target, girth>=g) graphs: bi-regular cage upper bounds.
// State: graph with girth>=g and deg(v)<=tgt(v). Maximise edges; success when deg==tgt everywhere.
// Move: pick deficient u, pick v (prefer deficient, far), delete edges on all u-v paths of
// length <= g-2 (and one edge at v if v is full), add uv, greedy refill. SA on edge count, tabu on removed edges.
// Input file format (state): line "n", line of n targets, then "e" and e lines "a b". '-' = empty graph.
// args: g targetsfile|spec in out seed seconds T [tabuLen] [pfull]
//   spec form: n:r:m:k  (vertices 0..k-1 get degree m, rest r)
#include <bits/stdc++.h>
using namespace std;
static const int MAXN = 512, MAXD = 40;
int n, g, LIM;  // LIM = g-2: forbidden distance <= LIM for a new edge
int tgt[MAXN], deg_[MAXN], nb[MAXN][MAXD];
unsigned char adj[MAXN][MAXN];
long long tabu_[MAXN][MAXN]; unsigned char frz[MAXN][MAXN]; unsigned char fd[MAXN][MAXN];
int E = 0, goal = 0;
mt19937_64 rng(1);
void addE(int a, int b){ adj[a][b]=adj[b][a]=1; nb[a][deg_[a]++]=b; nb[b][deg_[b]++]=a; E++; }
void remE(int a, int b){ adj[a][b]=adj[b][a]=0;
  for(int i=0;i<deg_[a];i++) if(nb[a][i]==b){ nb[a][i]=nb[a][--deg_[a]]; break; }
  for(int i=0;i<deg_[b];i++) if(nb[b][i]==a){ nb[b][i]=nb[b][--deg_[b]]; break; }
  E--; }
int dist_[MAXN], par_[MAXN], q_[MAXN], stamp_[MAXN], st=0;
// BFS from s capped at depth LIM; dist_ valid where stamp_==st, else "far".
void bfs(int s){ st++; int h=0,t=0; q_[t++]=s; stamp_[s]=st; dist_[s]=0; par_[s]=-1;
  while(h<t){ int x=q_[h++]; if(dist_[x]>=LIM) continue;
    for(int i=0;i<deg_[x];i++){ int y=nb[x][i]; if(stamp_[y]!=st){ stamp_[y]=st; dist_[y]=dist_[x]+1; par_[y]=x; q_[t++]=y; } } } }
inline bool near(int v){ return stamp_[v]==st; }
struct Op{int a,b; bool add;};
vector<Op> logv;
long long it=0;
void greedy(){
  vector<int> D; for(int v=0;v<n;v++) if(deg_[v]<tgt[v]) D.push_back(v);
  shuffle(D.begin(),D.end(),rng);
  bool prog=true;
  while(prog){ prog=false;
    for(size_t i=0;i<D.size();i++){ int u=D[i]; if(deg_[u]>=tgt[u]) continue;
      bfs(u); vector<int> C; for(int v:D) if(v!=u && deg_[v]<tgt[v] && !near(v)) C.push_back(v);
      if(C.empty()) continue; int v=C[rng()%C.size()]; addE(u,v); logv.push_back({u,v,true}); prog=true; }
  }
}
string state(){ ostringstream o; o<<n<<"\n"; for(int i=0;i<n;i++) o<<tgt[i]<<(i+1<n?" ":"\n");
  o<<E<<"\n"; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(adj[a][b]) o<<a<<" "<<b<<"\n"; return o.str(); }
int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage: g spec|- infile out seed secs T [tabu] [pfull]\n");return 1;}
  g=atoi(argv[1]); LIM=g-2; string spec=argv[2], inf=argv[3], outf=argv[4]; rng.seed(atoll(argv[5]));
  double secs=atof(argv[6]), T=atof(argv[7]); int tabuLen=argc>8?atoi(argv[8]):30; double pfull=argc>9?atof(argv[9]):0.3;
  vector<pair<int,int>> ed;
  if(inf!="-"){ ifstream in(inf); in>>n; for(int i=0;i<n;i++) in>>tgt[i]; int e; in>>e; for(int i=0;i<e;i++){int a,b; in>>a>>b; ed.push_back({a,b});} }
  if(spec!="-"){ int N,r,m,k; sscanf(spec.c_str(),"%d:%d:%d:%d",&N,&r,&m,&k);
    // keep edges among vertices < N; reassign targets
    n=N; bool leafHub=k<0; if(k<0) k=1; for(int i=0;i<n;i++) tgt[i]=r; tgt[0]=m;
    // Moore tree from vertex 0 to depth (g-1)/2, frozen; extra hubs are the last k-1 vertices
    for(int i=1;i<k;i++) tgt[n-i]=m;
    int depth=(g-1)/2; vector<int> lvl={0}; int nxt=1;
    for(int d=0; d<depth; d++){ vector<int> nl; for(int x:lvl){ int need=tgt[x]-(x==0?0:1); for(int j=0;j<need;j++){ if(nxt>=n-(k-1)) {fprintf(stderr,"n too small\n"); return 1;} int y=nxt++; ed.push_back({x,y}); frz[x][y]=frz[y][x]=1; nl.push_back(y);} } lvl=nl; }
    if(leafHub) tgt[nxt-1]=m;
    if(!leafHub && k==2 && getenv("STAR")){ int h2=n-1, c=0; for(int x=nxt;x<n-1 && c<m;x++,c++){ ed.push_back({h2,x}); frz[h2][x]=frz[x][h2]=1; } fprintf(stderr,"hub2 star frozen to %d extra vertices\n",c); }
    fprintf(stderr,"tree size %d\n", nxt); }
  for(int i=0;i<n;i++) goal+=tgt[i];
  for(int a=0;a<n;a++){ for(int b=0;b<n;b++) fd[a][b]=99; fd[a][a]=0; deque<int> Q{a}; while(!Q.empty()){int x=Q.front();Q.pop_front(); for(int y=0;y<n;y++) if(frz[x][y]&&fd[a][y]==99){fd[a][y]=fd[a][x]+1;Q.push_back(y);} } }
  if(goal%2){fprintf(stderr,"odd degree sum\n");return 1;} goal/=2;
  for(auto&p:ed) if(p.first<n&&p.second<n){ int a=p.first,b=p.second; if(adj[a][b]||deg_[a]>=tgt[a]||deg_[b]>=tgt[b]) continue; bfs(a); if(near(b)) continue; addE(a,b);}  
  greedy(); logv.clear();
  int best=E; string bestS=state(); {ofstream o(outf); o<<bestS;}
  fprintf(stderr,"start E=%d goal=%d\n",E,goal);
  auto t0=chrono::steady_clock::now(); uniform_real_distribution<double> U(0,1);
  while(E<goal){ it++;
    if((it&255)==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
      if((it&((1<<16)-1))==0) fprintf(stderr,"it=%lld t=%.0f E=%d best=%d/%d\n",it,el,E,best,goal); }
    vector<int> D; for(int v=0;v<n;v++) if(deg_[v]<tgt[v]) D.push_back(v);
    int u=D[rng()%D.size()];
    // choose v
    int v=-1;
    bfs(u);
    bool wantFull = U(rng)<pfull || D.size()<2;
    if(!wantFull){ // deficient v, prefer far
      vector<int> C; int bd=-1; for(int w:D) if(w!=u && !adj[u][w] && fd[u][w]>LIM){ int d=near(w)?dist_[w]:99; if(d>bd){bd=d;C.clear();} if(d==bd) C.push_back(w);} 
      if(!C.empty()) v=C[rng()%C.size()]; }
    if(v<0){ vector<int> C; int bd=-1; for(int w=0;w<n;w++) if(w!=u && !adj[u][w] && fd[u][w]>LIM){ int d=near(w)?dist_[w]:99; if(d>bd){bd=d;C.clear();} if(d>=bd-0) C.push_back(w);} 
      if(C.empty()) continue; v=C[rng()%C.size()]; }
    logv.clear(); int E0=E; bool bad=false;
    if(deg_[v]>=tgt[v]){ // drop a random non-tabu edge at v
      int tries=0; int w; do{ w=nb[v][rng()%deg_[v]]; tries++; } while((tabu_[v][w]>it||frz[v][w]) && tries<20); if(frz[v][w]) bad=true; else {
      remE(v,w); logv.push_back({v,w,false}); } }
    if(deg_[u]>=tgt[u]) { bad=true; }
    while(!bad){ bfs(u); if(!near(v)) break; // shortest path u..v, remove an edge on it
      vector<pair<int,int>> P; int x=v; while(par_[x]>=0){ P.push_back({par_[x],x}); x=par_[x]; }
      vector<pair<int,int>> ok,nf; for(auto&e:P) if(!frz[e.first][e.second]){ nf.push_back(e); if(tabu_[e.first][e.second]<=it) ok.push_back(e);} 
      if(nf.empty()){bad=true;break;} auto e = ok.empty()? nf[rng()%nf.size()] : ok[rng()%ok.size()];
      remE(e.first,e.second); logv.push_back({e.first,e.second,false}); }
    if(bad){ for(int i=(int)logv.size()-1;i>=0;i--){ if(logv[i].add) remE(logv[i].a,logv[i].b); else addE(logv[i].a,logv[i].b);} continue; }
    addE(u,v); logv.push_back({u,v,true});
    greedy();
    int delta=E-E0;
    bool acc = delta>=0 || (T>0 && U(rng)<exp(delta/T));
    if(!acc){ for(int i=(int)logv.size()-1;i>=0;i--){ if(logv[i].add) remE(logv[i].a,logv[i].b); else addE(logv[i].a,logv[i].b);} }
    else { for(auto&o:logv) if(!o.add) tabu_[o.a][o.b]=tabu_[o.b][o.a]=it+tabuLen+rng()%(tabuLen+1);
      if(E>best){ best=E; bestS=state(); ofstream o(outf); o<<bestS; } }
  }
  double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("%s n=%d g=%d best=%d goal=%d %s it=%lld t=%.1f\n", argv[2], n, g, best, goal, best==goal?"SOLVED":"open", it, el);
  return 0;
}
