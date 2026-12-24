// Find all coordinate permutations s with s(X) = Y (X,Y binary codes of length n, dim k), or just count
// automorphisms when X = Y.  Auditor-written.  Search: assign s(0), s(1), ... in order; prune with the
// minimum-weight words: for every min-weight word w of X, s(w ∩ assigned) must equal w' ∩ image for some
// min-weight word w' of Y (necessary, since s maps min-weight words to min-weight words).
// Every complete s is verified exactly: s(row) in Y for all rows of X, and dim equal.
// Input file: "n k" then k rows of X then k rows of Y (bit masks).  Output: count, and all perms to a file.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <unordered_set>
#include <algorithm>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> X,Y,WX,WY; unordered_set<u32> SY; vector<int> sg; long long cnt=0; FILE* out;
vector<u32> words(const vector<u32>& R){ vector<u32> w; for(u32 m=1;m<(1u<<R.size());m++){u32 x=0; for(size_t i=0;i<R.size();i++) if(m>>i&1) x^=R[i]; w.push_back(x);} return w; }
u32 app(u32 x){ u32 y=0; for(int j=0;j<n;j++) if(x>>j&1) y|=1u<<sg[j]; return y; }
void rec(int t, u32 used){
  if(t==n){ for(u32 r:X) if(!SY.count(app(r))) return; cnt++; if(out){ for(int j=0;j<n;j++) fprintf(out,"%d ",sg[j]); fprintf(out,"\n"); } return; }
  for(int c=0;c<n;c++) if(!(used>>c&1)){
    sg[t]=c; u32 dom=(t+1==32)?~0u:((1u<<(t+1))-1), img=used|1u<<c; bool ok=true;
    unordered_set<u32> S; for(u32 w:WY) S.insert(w&img);
    for(u32 w:WX){ u32 a=w&dom; if(!a) continue; u32 b=0; for(int j=0;j<=t;j++) if(a>>j&1) b|=1u<<sg[j]; if(!S.count(b)){ok=false;break;} }
    if(ok) rec(t+1,img);
  }
}
int main(int argc,char**argv){
  FILE* f=fopen(argv[1],"r"); fscanf(f,"%d %d",&n,&k); X.resize(k); Y.resize(k); for(auto&x:X) fscanf(f,"%u",&x); for(auto&y:Y) fscanf(f,"%u",&y);
  out=argc>2?fopen(argv[2],"w"):nullptr;
  auto wx=words(X), wy=words(Y); int d=99; for(u32 w:wx) d=min(d,__builtin_popcount(w));
  for(u32 w:wx) if(__builtin_popcount(w)==d) WX.push_back(w); for(u32 w:wy){ SY.insert(w); if(__builtin_popcount(w)==d) WY.push_back(w);}
  printf("n=%d k=%d d=%d |W_d(X)|=%zu |W_d(Y)|=%zu\n",n,k,d,WX.size(),WY.size());
  if(WX.size()!=WY.size()){ printf("ISO count=0 (different A_d)\n"); return 0; }
  sg.assign(n,-1); rec(0,0); printf("ISO count=%lld\n",cnt); if(out) fclose(out);
}
