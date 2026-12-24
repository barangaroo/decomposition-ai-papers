// Independent auditor's solver for mutually-intersecting (MI) code pairs/triples.
// Written from scratch (no code shared with the search's verifiers).
//
// Definitions: codes A,B in F_2^n of dim k. A bijection sigma: positions(A) -> columns(B)
// is "MI" if no nonzero u in A and nonzero v in B have disjoint supports after relabelling,
// i.e. for every nonzero u in A the B-columns at sigma(supp u) have rank k (equivalently,
// for every nonzero v in B the A-columns at sigma^{-1}(supp v) have rank k).
// Necessary partial condition used for pruning (sound): for each word u with support S and
// assigned subset T, nullity of the assigned columns <= |S| - k  (nullity never decreases).
//
// Modes:
//   pair  fileA idxA fileB idxB [autfile]    -> SAT/UNSAT for the pair (optional Aut(B) symmetry
//                                              breaking with *verified* automorphisms of B)
//   enum  file idx                            -> enumerate all sigma for (C,C) with no symmetry,
//                                              collect distinct copies, then test all triples
//   ctrl  n k rowsA... | rowsB... | rowsC...  -> positive control (see main)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <set>
#include <map>
#include <string>
#include <fstream>
#include <functional>
#include <chrono>
#include <algorithm>
using namespace std;
typedef uint32_t u32;

struct Code { int n, k; vector<u32> rows; };

static int popc(u32 x){ return __builtin_popcount(x); }

vector<u32> words(const Code& C){
    vector<u32> w; int k=C.k;
    for(u32 m=1;m<(1u<<k);m++){ u32 x=0; for(int i=0;i<k;i++) if(m>>i&1) x^=C.rows[i]; w.push_back(x);} return w;
}
int rankRows(vector<u32> r){ int rk=0; for(size_t i=0;i<r.size();i++){ if(!r[i]) continue; u32 piv=r[i]&-r[i]; rk++; for(size_t j=i+1;j<r.size();j++) if(r[j]&piv) r[j]^=r[i]; } return rk; }
vector<u32> rref(vector<u32> r, int n){
    int k=r.size(), row=0;
    for(int c=0;c<n && row<k;c++){ int p=-1; for(int i=row;i<k;i++) if(r[i]>>c&1){p=i;break;} if(p<0) continue; swap(r[row],r[p]); for(int i=0;i<k;i++) if(i!=row && (r[i]>>c&1)) r[i]^=r[row]; row++; }
    return r;
}
vector<int> colsOf(const Code& C){ vector<int> c(C.n,0); for(int p=0;p<C.n;p++){ int v=0; for(int i=0;i<C.k;i++) if(C.rows[i]>>p&1) v|=1<<i; c[p]=v;} return c; }

struct Basis { uint8_t b[8]; uint8_t cnt, null_; };
// insert vector v (k bits); returns true if dependent
static inline bool insertB(Basis& B, int v){
    for(int i=7;i>=0;i--) if(v>>i&1){ if(B.b[i]) v^=B.b[i]; else { B.b[i]=v; B.cnt++; return false; } }
    B.cnt++; B.null_++; return true;
}
static inline bool depB(const Basis& B, int v){
    for(int i=7;i>=0;i--) if(v>>i&1){ if(B.b[i]) v^=B.b[i]; else return false; }
    return true;
}

struct Solver {
    int n,k; vector<u32> wa, wb; vector<int> colA, colB; vector<int> slackA, slackB;
    vector<vector<int>> aw_of_p, bw_of_c; // word indices containing position
    vector<vector<int>> G; // verified automorphisms of B (perm on columns), may be empty
    bool countAll=false; bool slow=false; long long sols=0, nodes=0; bool found=false;
    std::function<void(const vector<int>&)> onSol;
    void init(const Code& A, const Code& B){
        n=A.n; k=A.k; wa=words(A); wb=words(B); colA=colsOf(A); colB=colsOf(B);
        for(u32 x:wa) slackA.push_back(popc(x)-k); for(u32 x:wb) slackB.push_back(popc(x)-k);
        aw_of_p.assign(n,{}); bw_of_c.assign(n,{});
        for(size_t i=0;i<wa.size();i++) for(int p=0;p<n;p++) if(wa[i]>>p&1) aw_of_p[p].push_back(i);
        for(size_t i=0;i<wb.size();i++) for(int c=0;c<n;c++) if(wb[i]>>c&1) bw_of_c[c].push_back(i);
    }
    bool feasible(const vector<Basis>& BA, const vector<Basis>& BB, int p, int c){
        for(int i:aw_of_p[p]) if(depB(BA[i],colB[c]) && BA[i].null_+1>slackA[i]) return false;
        for(int i:bw_of_c[c]) if(depB(BB[i],colA[p]) && BB[i].null_+1>slackB[i]) return false;
        return true;
    }
    // returns true to stop
    bool rec(vector<Basis>& BA, vector<Basis>& BB, vector<int>& sig, u32 usedC, int depth, const vector<int>& Hidx){
        nodes++;
        if(depth==n){ sols++; found=true; if(onSol) onSol(sig); return !countAll; }
        // MRV
        int bestp=-1, bestcnt=99; u32 bestdom=0;
        u32 assignedP=0; for(int q=0;q<n;q++) if(sig[q]>=0) assignedP|=1u<<q;
        u32 freeC=((1u<<n)-1)&~usedC, freeP=((1u<<n)-1)&~assignedP;
        u32 FA[32]={0}; u32 FBp[32]={0}; // FA[p]: forbidden columns for p; FBp[p]: forbidden columns for p from B-side
        if(!slow){
          for(size_t i=0;i<wa.size();i++){ if(BA[i].null_!=slackA[i]) continue; u32 un=wa[i]&freeP; if(!un) continue;
            u32 M=0; for(u32 cc=freeC;cc;cc&=cc-1){ int c=__builtin_ctz(cc); if(depB(BA[i],colB[c])) M|=1u<<c; }
            if(!M) continue; for(u32 pp=un;pp;pp&=pp-1) FA[__builtin_ctz(pp)]|=M; }
          for(size_t i=0;i<wb.size();i++){ if(BB[i].null_!=slackB[i]) continue; u32 uc=wb[i]&freeC; if(!uc) continue;
            u32 P=0; for(u32 pp=freeP;pp;pp&=pp-1){ int q=__builtin_ctz(pp); if(depB(BB[i],colA[q])) P|=1u<<q; }
            if(!P) continue; for(u32 qq=P;qq;qq&=qq-1) FBp[__builtin_ctz(qq)]|=uc; }
        }
        for(int p=0;p<n;p++) if(sig[p]<0){
            u32 dom=0; int cnt=0;
            if(!slow){ dom=freeC&~FA[p]&~FBp[p]; cnt=popc(dom); }
            else for(int c=0;c<n;c++) if(!(usedC>>c&1) && feasible(BA,BB,p,c)){ dom|=1u<<c; cnt++; }
            if(cnt==0) return false;
            if(cnt<bestcnt){bestcnt=cnt;bestp=p;bestdom=dom;}
        }
        int p=bestp;
        // symmetry: H = elements of G fixing all used columns pointwise (Hidx precomputed)
        u32 dom=bestdom;
        if(!Hidx.empty() && Hidx.size()>1){
            u32 keep=0, seen=0;
            for(int c=0;c<n;c++) if(dom>>c&1 && !(seen>>c&1)){
                keep|=1u<<c; for(int h:Hidx){ seen|=1u<<G[h][c]; }
            }
            dom=keep;
        }
        for(int c=0;c<n;c++) if(dom>>c&1){
            vector<Basis> NA=BA, NB=BB;
            for(int i:aw_of_p[p]) insertB(NA[i],colB[c]);
            for(int i:bw_of_c[c]) insertB(NB[i],colA[p]);
            sig[p]=c;
            vector<int> H2;
            if(Hidx.size()>1) for(int h:Hidx) if(G[h][c]==c) H2.push_back(h);
            bool stop=rec(NA,NB,sig,usedC|1u<<c,depth+1,H2);
            sig[p]=-1;
            if(stop) return true;
        }
        return false;
    }
    void run(){
        vector<Basis> BA(wa.size()), BB(wb.size()); for(auto&b:BA) memset(&b,0,sizeof b); for(auto&b:BB) memset(&b,0,sizeof b);
        vector<int> sig(n,-1); vector<int> H; for(size_t i=0;i<G.size();i++) H.push_back(i);
        if(GA.empty()){ rec(BA,BB,sig,0,0,H); return; }
        // double-sided root break: fix column 0; its preimage ranges over Aut(A)-orbit reps of positions;
        // then continue with Stab_{Aut(B)}(column 0).
        vector<int> rep(n,1); for(int p=0;p<n;p++) if(rep[p]) for(auto& g:GA) if(g[p]!=p) rep[g[p]]=0;
        // (rep[p]=1 iff p is the first element of its orbit encountered; orbits computed from full group list)
        vector<int> H0; for(int h:H) if(G[h][0]==0) H0.push_back(h);
        for(int p0=0;p0<n;p0++) if(rep[p0]){
            vector<Basis> NA=BA, NB=BB;
            for(int i:aw_of_p[p0]) insertB(NA[i],colB[0]);
            for(int i:bw_of_c[0]) insertB(NB[i],colA[p0]);
            bool ok=true; for(size_t i=0;i<wa.size();i++) if(NA[i].null_>slackA[i]) ok=false; for(size_t i=0;i<wb.size();i++) if(NB[i].null_>slackB[i]) ok=false;
            if(!ok) continue;
            sig[p0]=0; if(rec(NA,NB,sig,1u,1,H0) ) return; sig[p0]=-1;
        }
    }
    vector<vector<int>> GA;
};

vector<Code> readCodes(const string& f, int n){
    ifstream in(f); int m; in>>m; int k=8; if(m<0){ m=-m; in>>n>>k; } vector<Code> cs(m);
    for(int i=0;i<m;i++){ cs[i].n=n; cs[i].k=k; cs[i].rows.resize(k); for(int j=0;j<k;j++) in>>cs[i].rows[j]; }
    return cs;
}
// read Aut groups file: blocks "idx size" followed by size permutations
map<int,vector<vector<int>>> readAut(const string& f, int n){
    map<int,vector<vector<int>>> M; ifstream in(f); int idx,sz;
    while(in>>idx>>sz){ auto& v=M[idx]; for(int s=0;s<sz;s++){ vector<int> p(n); for(int j=0;j<n;j++) in>>p[j]; v.push_back(p);} }
    return M;
}
bool isAut(const Code& C, const vector<int>& perm){
    vector<u32> w=words(C); set<u32> S(w.begin(),w.end());
    for(u32 r:C.rows){ u32 x=0; for(int j=0;j<C.n;j++) if(r>>j&1) x|=1u<<perm[j]; if(!S.count(x)) return false; }
    return true;
}
bool MI(const vector<u32>& X, const Code& Y){ // X: nonzero words; Y code
    vector<int> cy=colsOf(Y);
    for(u32 x:X){ Basis b; memset(&b,0,sizeof b); int rk=0; for(int p=0;p<Y.n;p++) if(x>>p&1){ if(!insertB(b,cy[p])) rk++; } if(rk<Y.k) return false; }
    return true;
}

int main(int argc, char** argv){
    string mode=argv[1];
    if(mode=="params"){ // print weight distribution, dual B1..B4 for each code
        auto cs=readCodes(argv[2],21);
        for(size_t i=0;i<cs.size();i++){
            auto w=words(cs[i]); map<int,int> A; for(u32 x:w) A[popc(x)]++;
            int rk=rankRows(cs[i].rows);
            // dual: brute force all 2^21 vectors orthogonal to rows
            int Bc[6]={0};
            for(u32 y=1;y<(1u<<21);y++){ int pw=popc(y); if(pw>4) continue; bool ok=true; for(u32 r:cs[i].rows) if(popc(r&y)&1){ok=false;break;} if(ok) Bc[pw]++; }
            printf("code %zu rank %d dist:",i,rk); for(auto&kv:A) printf(" %d:%d",kv.first,kv.second); printf(" | B1..B4 %d %d %d %d\n",Bc[1],Bc[2],Bc[3],Bc[4]);
        }
        return 0;
    }
    if(mode=="pair"){
        auto cs=readCodes(argv[2],21); int a=atoi(argv[3]), b=atoi(argv[4]);
        Solver S; S.init(cs[a],cs[b]); if(getenv("SLOW")) S.slow=true;
        if(argc>5){ auto M=readAut(argv[5],21); auto& g=M[b]; int bad=0; for(auto& p:g) if(!isAut(cs[b],p)) bad++; if(bad){ printf("BAD AUT %d\n",bad); return 2;} S.G=g; }
        if(argc>5 && getenv("DOUBLE")){ auto M=readAut(argv[5],21); auto& g=M[a]; int bad=0; for(auto& p:g) if(!isAut(cs[a],p)) bad++; if(bad){ printf("BAD AUT A %d\n",bad); return 2;} S.GA=g; }
        auto t0=chrono::steady_clock::now(); S.run(); double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        printf("pair %d %d |GA|=%zu |G|=%zu result %s nodes %lld time %.2f\n",a,b,S.GA.size(),S.G.size(),S.found?"SAT":"UNSAT",S.nodes,dt);
        return 0;
    }
    if(mode=="enum"){ // full enumeration (no symmetry) of self-pair, then triple test
        auto cs=readCodes(argv[2],21); int a=atoi(argv[3]); int b=argc>4?atoi(argv[4]):a;
        Code A=cs[a], B=cs[b]; int n=A.n;
        Solver S; S.init(A,B); S.countAll=true;
        // optional: left Aut(B) symmetry breaking. Lossless for the SET of distinct copies, because
        // h o sigma (h in Aut(B)) transports B onto the identical code.
        if(getenv("AUTF")){ auto M=readAut(getenv("AUTF"),21); auto& g=M[b]; int bad=0; for(auto& p:g) if(!isAut(B,p)) bad++; if(bad){ printf("BAD AUT\n"); return 2;} S.G=g; printf("using |Aut(B)|=%zu (all verified automorphisms)\n",g.size()); }
        set<vector<u32>> copies;
        S.onSol=[&](const vector<int>& sig){ // transport B to A-positions: coord p gets B-coord sig[p]
            vector<u32> r; for(u32 row:B.rows){ u32 x=0; for(int p=0;p<n;p++) if(row>>sig[p]&1) x|=1u<<p; r.push_back(x);} copies.insert(rref(r,n)); };
        auto t0=chrono::steady_clock::now(); S.run(); double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        printf("enum %d %d: bijections %lld distinct copies %zu nodes %lld time %.2f\n",a,b,S.sols,copies.size(),S.nodes,dt);
        // sanity: every copy MI with A
        vector<u32> wA=words(A); int badmi=0; for(auto& c:copies){ Code C{n,A.k,c}; if(!MI(wA,C)) badmi++; }
        printf("copies not MI with A: %d\n",badmi);
        // triple test: all unordered pairs (incl. equal) of copies
        vector<Code> V; for(auto&c:copies) V.push_back(Code{n,A.k,c});
        vector<vector<u32>> W; for(auto&c:V) W.push_back(words(c));
        long long tri=0; long long pairs=0;
        #pragma omp parallel for
        for(size_t i=0;i<V.size();i++) for(size_t j=i;j<V.size();j++){ pairs++; if(MI(W[i],V[j])) tri++; }
        printf("triple pairs tested %lld, MI (C2,C3) pairs found %lld\n",pairs,tri);
        return 0;
    }
    return 1;
}
