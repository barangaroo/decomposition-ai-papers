// Ejection-chain repair for near-solutions (total deficit small, e.g. one vertex short by 2).
// From a deficient vertex a: add a-x after removing an edge x-y (x full), y becomes the new open end;
// close when the open end can be joined to a deficient vertex. Every added edge keeps girth >= g.
// Randomised DFS with budget, many restarts; on success re-run until no deficit, write state.
// args: g in out seed secs [depth] [width]
#include <bits/stdc++.h>
using namespace std;
const int MAXN=512,MAXD=40; int n,g,LIM; int tgt[MAXN],deg_[MAXN],nb[MAXN][MAXD]; unsigned char adj[MAXN][MAXN];
mt19937_64 rng(1);
void addE(int a,int b){adj[a][b]=adj[b][a]=1;nb[a][deg_[a]++]=b;nb[b][deg_[b]++]=a;}
void remE(int a,int b){adj[a][b]=adj[b][a]=0;for(int i=0;i<deg_[a];i++)if(nb[a][i]==b){nb[a][i]=nb[a][--deg_[a]];break;}for(int i=0;i<deg_[b];i++)if(nb[b][i]==a){nb[b][i]=nb[b][--deg_[b]];break;}}
int dist_[MAXN],q_[MAXN],stamp_[MAXN],st=0;
void bfs(int s){st++;int h=0,t=0;q_[t++]=s;stamp_[s]=st;dist_[s]=0;while(h<t){int x=q_[h++];if(dist_[x]>=LIM)continue;for(int i=0;i<deg_[x];i++){int y=nb[x][i];if(stamp_[y]!=st){stamp_[y]=st;dist_[y]=dist_[x]+1;q_[t++]=y;}}}}
bool farOK(int a,int b){ if(a==b||adj[a][b]) return false; bfs(a); return stamp_[b]!=st; }
int DEPTH=10, WIDTH=6; long long budget;
vector<pair<int,int>> ops; // (+1 add,-1 rem) encoded
struct Op{int a,b;bool add;}; vector<Op> L;
void undoTo(size_t k){ while(L.size()>k){auto o=L.back();L.pop_back(); if(o.add) remE(o.a,o.b); else addE(o.a,o.b);} }
// open end a has deficit; try to close or extend
bool dfs(int a,int depth){
  if(--budget<0) return false;
  // close: join a to any deficient vertex
  vector<int> D; for(int v=0;v<n;v++) if(deg_[v]<tgt[v]&&v!=a) D.push_back(v);
  shuffle(D.begin(),D.end(),rng);
  bfs(a); for(int v:D) if(stamp_[v]!=st && !adj[a][v]){ addE(a,v); L.push_back({a,v,true}); return true; }
  if(depth>=DEPTH) return false;
  // candidates x full, dist(a,x) >= LIM (i.e. >=5 for g=7): remove x-y then add a-x if ok
  vector<int> C; for(int x=0;x<n;x++) if(x!=a&&!adj[a][x]&&deg_[x]>=tgt[x]&&(stamp_[x]!=st||dist_[x]>=LIM-1)) C.push_back(x);
  shuffle(C.begin(),C.end(),rng); int tried=0;
  for(int x:C){ if(tried>=WIDTH) break;
    // choose y among x's neighbours (not hubs preferably)
    vector<int> Y(nb[x],nb[x]+deg_[x]); shuffle(Y.begin(),Y.end(),rng);
    for(int y:Y){ if(tgt[y]>tgt[x]&&tgt[y]!=4) continue; size_t k=L.size();
      remE(x,y); L.push_back({x,y,false});
      if(farOK(a,x)){ addE(a,x); L.push_back({a,x,true}); tried++;
        if(deg_[y]<tgt[y] && dfs(y,depth+1)) return true; }
      undoTo(k); if(tried>=WIDTH) break; break; }
  }
  return false;
}
int main(int argc,char**argv){
  g=atoi(argv[1]);LIM=g-2; string inf=argv[2],outf=argv[3]; rng.seed(atoll(argv[4])); double secs=atof(argv[5]);
  if(argc>6)DEPTH=atoi(argv[6]); if(argc>7)WIDTH=atoi(argv[7]);
  ifstream in(inf); if(!in){printf("%s missing\n",inf.c_str());return 1;} in>>n; if(n<=0){printf("bad input\n");return 1;} for(int i=0;i<n;i++) in>>tgt[i]; int e; in>>e; for(int i=0;i<e;i++){int a,b;in>>a>>b;addE(a,b);}
  auto def=[&](){int s=0;for(int v=0;v<n;v++)s+=tgt[v]-deg_[v];return s;};
  fprintf(stderr,"n=%d deficit=%d\n",n,def());
  auto t0=chrono::steady_clock::now(); long long att=0;
  while(def()>0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
    vector<int> D; for(int v=0;v<n;v++) if(deg_[v]<tgt[v]) D.push_back(v);
    int a=D[rng()%D.size()]; L.clear(); budget=20000; att++;
    if(dfs(a,0)){ fprintf(stderr,"chain len %zu ok, deficit now %d (att %lld, %.1fs)\n",L.size(),def(),att,el); }
    else undoTo(0);
  }
  int d=def(); printf("%s n=%d deficit=%d %s att=%lld\n",inf.c_str(),n,d,d==0?"SOLVED":"open",att);
  if(d==0){ ofstream o(outf); o<<n<<"\n"; for(int i=0;i<n;i++) o<<tgt[i]<<(i+1<n?" ":"\n"); int E=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)E+=adj[a][b]; o<<E<<"\n"; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(adj[a][b]) o<<a<<" "<<b<<"\n"; }
}
