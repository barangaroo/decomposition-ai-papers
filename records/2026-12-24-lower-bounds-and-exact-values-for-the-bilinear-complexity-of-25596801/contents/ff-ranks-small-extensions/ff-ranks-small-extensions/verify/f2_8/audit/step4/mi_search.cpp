// Method (a): exact backtracking search for a coordinate bijection pi : cols(B) -> positions(A)
// making A and pi(B) mutually intersecting (MI).  Auditor-written, independent of the SAT encoding.
//
// MI <=> for every nonzero u in A: the B-columns placed on supp(u) have rank k  (nullity <= wt(u)-k)
//     <=> for every nonzero v in B: the A-columns receiving supp(v) have rank k.
// Words of weight > n-d never matter (they meet everything), so only wt <= n-d words are tracked.
// Propagation (all sound necessary conditions, nullity never decreases as columns are added):
//  * for u: if nullity(assigned) == slack, every free position of u may only receive a B-column
//    outside span(assigned B-columns of u);   symmetrically for v.
//  * counting lookahead: if u has r free positions and needs rank gain g = k - rank, then at least g
//    free columns outside the span must exist (cheap).
// Branching: choose a free B-column c (MRV: fewest candidate positions), try positions q.
// Symmetry (lossless): if pi is MI then g o pi is MI for g in Aut(A). At a node with assigned
//   positions P, solutions extending the partial map with pi(c)=q and pi(c)=g(q) (g in pointwise
//   stabiliser of P in Aut(A)) correspond bijectively (g o pi keeps the partial map). So only one q per
//   orbit of Stab_Aut(A)(P) is tried. Automorphisms are re-verified before use. Same argument
//   as the search's "left action", but implemented independently; no B-side breaking.
// Modes:  pair A B   |  count A B (enumerate all canonical leaves; prints #leaves = #MI bijections /
//          |Aut(A)| when the chain reaches the trivial group... we print leaves and distinct copies)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <set>
#include <string>
#include <fstream>
#include <chrono>
#include <algorithm>
using namespace std;
typedef uint32_t u32;
int N = 21, K = 8;

struct Code { vector<u32> rows; };
vector<u32> words(const Code& C){ vector<u32> w; for(u32 m=1;m<(1u<<K);m++){u32 x=0; for(int i=0;i<K;i++) if(m>>i&1) x^=C.rows[i]; w.push_back(x);} return w; }
vector<int> cols(const Code& C){ vector<int> c(N,0); for(int p=0;p<N;p++) for(int i=0;i<K;i++) if(C.rows[i]>>p&1) c[p]|=1<<i; return c; }

struct Bas { uint16_t b[16]; int8_t rk, cnt; };
static inline bool inSpan(const Bas& B, int v){ for(int i=K-1;i>=0;i--) if(v>>i&1){ if(B.b[i]) v^=B.b[i]; else return false;} return true; }
static inline void ins(Bas& B, int v){ B.cnt++; for(int i=K-1;i>=0;i--) if(v>>i&1){ if(B.b[i]) v^=B.b[i]; else { B.b[i]=v; B.rk++; return; } } }

struct S {
  vector<u32> wa, wb; vector<int> ca, cb, slA, slB; vector<vector<int>> wa_of, wb_of;
  vector<vector<int>> G; int cubeDepth=0; FILE* cubeOut=nullptr; long long ncubes=0; bool countAll=false; long long nodes=0, leaves=0; bool found=false;
  vector<int> sol; set<vector<u32>> copies; Code Bc;
  void init(const Code& A, const Code& B, int d){
    Bc=B;
    for(u32 x: words(A)) if(__builtin_popcount(x)<=N-d) wa.push_back(x);
    for(u32 x: words(B)) if(__builtin_popcount(x)<=N-d) wb.push_back(x);
    ca=cols(A); cb=cols(B);
    for(u32 x:wa) slA.push_back(__builtin_popcount(x)-K); for(u32 x:wb) slB.push_back(__builtin_popcount(x)-K);
    wa_of.assign(N,{}); wb_of.assign(N,{});
    for(size_t i=0;i<wa.size();i++) for(int p=0;p<N;p++) if(wa[i]>>p&1) wa_of[p].push_back(i);
    for(size_t i=0;i<wb.size();i++) for(int c=0;c<N;c++) if(wb[i]>>c&1) wb_of[c].push_back(i);
  }
  // pos[c] = position of column c or -1 ; usedP mask of positions
  bool rec(vector<Bas>& BA, vector<Bas>& BB, vector<int>& pos, u32 usedP, u32 usedC, const vector<int>& H){
    nodes++;
    u32 full=(N==32)?~0u:((1u<<N)-1);
    if(usedC==full){ leaves++; found=true; sol=pos;
      if(countAll){ // record the copy pi(B)
        vector<u32> r; for(u32 row:Bc.rows){u32 x=0; for(int c=0;c<N;c++) if(row>>c&1) x|=1u<<pos[c]; r.push_back(x);}
        // rref
        int rr=0; for(int cc=0;cc<N&&rr<K;cc++){int p=-1; for(int i=rr;i<K;i++) if(r[i]>>cc&1){p=i;break;} if(p<0)continue; swap(r[rr],r[p]); for(int i=0;i<K;i++) if(i!=rr&&(r[i]>>cc&1)) r[i]^=r[rr]; rr++;}
        copies.insert(r); }
      return !countAll; }
    u32 freeP=full&~usedP, freeC=full&~usedC;
    // allowed[c] = positions allowed for column c
    vector<u32> allowed(N, freeP);
    for(size_t i=0;i<wa.size();i++){ // A-word u: free positions of u must get B-columns outside span if tight
      u32 fp=wa[i]&freeP; if(!fp) continue;
      int need=K-BA[i].rk; int nfree=__builtin_popcount(fp);
      if(nfree<need) return false;
      u32 bad=0, good=0; for(u32 cc=freeC;cc;cc&=cc-1){int c=__builtin_ctz(cc); if(inSpan(BA[i],cb[c])) bad|=1u<<c; else good|=1u<<c;}
      if(need>0 && __builtin_popcount(good)<1) return false;
      if(BA[i].cnt-BA[i].rk==slA[i]) for(u32 cc=bad;cc;cc&=cc-1) allowed[__builtin_ctz(cc)]&=~fp;
    }
    for(size_t i=0;i<wb.size();i++){
      u32 fc=wb[i]&freeC; if(!fc) continue;
      int need=K-BB[i].rk; int nfree=__builtin_popcount(fc);
      if(nfree<need) return false;
      if(BB[i].cnt-BB[i].rk==slB[i]){ u32 bad=0; for(u32 pp=freeP;pp;pp&=pp-1){int p=__builtin_ctz(pp); if(inSpan(BB[i],ca[p])) bad|=1u<<p;}
        for(u32 cc=fc;cc;cc&=cc-1) allowed[__builtin_ctz(cc)]&=~bad; }
    }
    if(cubeDepth>0 && __builtin_popcount(usedC)==cubeDepth){ // emit cube = current partial map, do not descend
      ncubes++; for(int c=0;c<N;c++) if(pos[c]>=0) fprintf(cubeOut,"%d:%d ",c,pos[c]); fprintf(cubeOut,"\n"); return false; }
    int bc=-1, bn=99; u32 posUnion=0;
    for(u32 cc=freeC;cc;cc&=cc-1){int c=__builtin_ctz(cc); int n=__builtin_popcount(allowed[c]); if(n==0) return false; posUnion|=allowed[c]; if(n<bn){bn=n;bc=c;}}
    if(__builtin_popcount(posUnion)<__builtin_popcount(freeC)) return false; // Hall (whole set)
    // symmetry reduction on candidate positions
    u32 dom=allowed[bc], keep=dom;
    if(H.size()>1){ keep=0; u32 seen=0; for(u32 pp=dom;pp;pp&=pp-1){int q=__builtin_ctz(pp); if(seen>>q&1) continue; keep|=1u<<q; for(int h:H) seen|=1u<<G[h][q]; } }
    for(u32 pp=keep;pp;pp&=pp-1){ int q=__builtin_ctz(pp);
      vector<Bas> NA=BA, NB=BB; bool ok=true;
      for(int i:wa_of[q]){ ins(NA[i],cb[bc]); if(NA[i].cnt-NA[i].rk>slA[i]) {ok=false;break;} }
      if(ok) for(int i:wb_of[bc]){ ins(NB[i],ca[q]); if(NB[i].cnt-NB[i].rk>slB[i]) {ok=false;break;} }
      if(!ok) continue;
      vector<int> H2; if(H.size()>1) for(int h:H) if(G[h][q]==q) H2.push_back(h);
      pos[bc]=q; bool stop=rec(NA,NB,pos,usedP|1u<<q,usedC|1u<<bc,H2); pos[bc]=-1; if(stop) return true;
    }
    return false;
  }
  void run(){ vector<Bas> BA(wa.size()), BB(wb.size()); for(auto&b:BA) memset(&b,0,sizeof b); for(auto&b:BB) memset(&b,0,sizeof b);
    vector<int> pos(N,-1), H; for(size_t i=0;i<G.size();i++) H.push_back(i); if(H.empty()) H.push_back(-1);
    if(G.empty()) H.clear();
    if(getenv("BRANCH")){ // branch pi(s)=p (env BRANCH="s:p"); remaining lossless symmetry = Stab_Aut(A)(p) on the left
      int bs,bp; sscanf(getenv("BRANCH"),"%d:%d",&bs,&bp);
      for(int i:wa_of[bp]){ ins(BA[i],cb[bs]); if(BA[i].cnt-BA[i].rk>slA[i]) return; }
      for(int i:wb_of[bs]){ ins(BB[i],ca[bp]); if(BB[i].cnt-BB[i].rk>slB[i]) return; }
      vector<int> H2; for(int h:H) if(G[h][bp]==bp) H2.push_back(h);
      pos[bs]=bp; rec(BA,BB,pos,1u<<bp,1u<<bs,H2); return; }
    rec(BA,BB,pos,0,0,H); }
};

int main(int argc,char**argv){
  string mode=argv[1]; int a=atoi(argv[2]), b=atoi(argv[3]);
  string cf=argc>4?argv[4]:"../../../../data/f2_8/all_21_8_8_codes.txt";
  string af=argc>5?argv[5]:"../../../../data/f2_8/aut_groups.txt";
  ifstream in(cf); int m; in>>m; if(m<0){ m=-m; in>>N>>K; af="none"; }
  vector<Code> cs(m); for(auto&c:cs){ c.rows.resize(K); for(auto&r:c.rows) in>>r; }
  vector<vector<int>> GA;
  if(af!="none"){ ifstream ia(af); int idx,sz; while(ia>>idx>>sz){ for(int s=0;s<sz;s++){ vector<int> p(N); for(auto&x:p) ia>>x; if(idx==a) GA.push_back(p);} } }
  // verify automorphisms of A
  { auto W=words(cs[a]); set<u32> Sw(W.begin(),W.end()); for(auto&p:GA){ vector<int> q=p; sort(q.begin(),q.end()); for(int i=0;i<N;i++) if(q[i]!=i){puts("BAD PERM");return 2;}
      for(u32 r:cs[a].rows){u32 x=0; for(int j=0;j<N;j++) if(r>>j&1) x|=1u<<p[j]; if(!Sw.count(x)){puts("BAD AUT");return 2;}} } }
  int d=99; for(u32 x:words(cs[a])) d=min(d,__builtin_popcount(x)); for(u32 x:words(cs[b])) d=min(d,__builtin_popcount(x));
  S s; s.init(cs[a],cs[b],d); s.G=GA; s.countAll=(mode=="count");
  if(mode=="cubes"){ s.cubeDepth=atoi(getenv("CUBEDEPTH")); s.cubeOut=fopen(getenv("CUBEFILE"),"w"); }
  auto t0=chrono::steady_clock::now(); s.run(); double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  if(s.found && !s.countAll){ // independent brute-force recheck of the witness
    vector<u32> r; for(u32 row:cs[b].rows){u32 x=0; for(int c=0;c<N;c++) if(row>>c&1) x|=1u<<s.sol[c]; r.push_back(x);} Code Bp{r};
    K=cs[b].rows.size(); auto WA=words(cs[a]), WB=words(Bp); bool ok=true; for(u32 u:WA) for(u32 v:WB) if(!(u&v)) ok=false;
    printf("witness recheck MI=%d\n",ok); }
  if(s.cubeOut){ fclose(s.cubeOut); printf("CUBES emitted=%lld depth=%d\n", s.ncubes, s.cubeDepth); }
  printf("SEARCH %s A=%d B=%d |Aut(A)|=%zu result=%s nodes=%lld leaves=%lld copies=%zu time=%.2f\n",mode.c_str(),a,b,GA.size(),s.found?"SAT":"UNSAT",s.nodes,s.leaves,s.copies.size(),dt);
}
