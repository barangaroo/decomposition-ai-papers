// Referee clique enumerator for Cayley XOR step graphons on F_2^k (N = 2^k <= 1024).
// Independent of the attacker's V1/V2.
// Input (stdin): N, f0flag (1 if f(0) != 0), then N lines "supp inc" (supp: label in support;
//   inc: packed exponent increment, 6-bit fields, one field per fractional class; full-value labels inc=0),
//   then R (number of x2 representatives) followed by R labels.
// For each representative x2 (a neighbour of 0), enumerates every clique S = {0, x2, y3 < ... < ym}
// (m = 2..7, all vertices distinct, all pairwise XOR labels in the support) and for each
// composition a: S -> Z>=1 with sum 7 accumulates multinomial(7; a) into a hash keyed by
// (m, packed exponent vector sum_{u<v} a_u a_v inc[u^v] + sum_u C(a_u,2) inc[0]).
// If f0flag == 0 only m = 7 is accumulated (repeated vertices have weight 0).
// Output: "rep m key count" lines.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXN 1024
#define W 16
typedef uint64_t u64;
static int N, NW, f0flag;
static int supp[MAXN];
static u64 inc[MAXN];
static u64 adj[MAXN][W];

// hash map
#define HBITS 24
#define HSIZE (1u<<HBITS)
static u64 *hkey; static u64 *hval; static size_t hcount;
static void hadd(u64 key, u64 v){
  u64 h = key * 0x9E3779B97F4A7C15ULL; size_t i = h >> (64-HBITS);
  for(;;){
    if(hval[i]==0){ hkey[i]=key; hval[i]=v; hcount++; if(hcount > HSIZE*0.7){fprintf(stderr,"hash full\n");exit(1);} return; }
    if(hkey[i]==key){ hval[i]+=v; return; }
    i=(i+1)&(HSIZE-1);
  }
}
// compositions of 7 into m parts, with multinomial
static int ncomp[8]; static int comp[8][64][7]; static u64 cmult[8][64];
static u64 fact(int k){u64 r=1; for(int i=2;i<=k;i++) r*=i; return r;}
static void gencomp(int m, int pos, int left, int *cur){
  if(pos==m-1){ cur[pos]=left; int c=ncomp[m]++; u64 mu=fact(7);
    for(int i=0;i<m;i++){comp[m][c][i]=cur[i]; mu/=fact(cur[i]);} cmult[m][c]=mu; return; }
  for(int a=1;a<=left-(m-1-pos);a++){cur[pos]=a; gencomp(m,pos+1,left-a,cur);}
}
static int verts[8];
static u64 P[8][MAXN]; // P[d][y] = sum over chosen vertices of inc[y ^ v]
#define KEYM(m,key) (((u64)(m)<<60) | (key))

static void record_small(int m){ // clique verts[0..m-1], m<7
  for(int c=0;c<ncomp[m];c++){
    u64 key=0;
    for(int i=0;i<m;i++){ int ai=comp[m][c][i];
      key += (u64)(ai*(ai-1)/2) * inc[0];
      for(int j=i+1;j<m;j++) key += (u64)(ai*comp[m][c][j]) * inc[verts[i]^verts[j]];
    }
    hadd(KEYM(m,key), cmult[m][c]);
  }
}
// depth d = number of chosen vertices (>=2); cand = candidates > last chosen; acc = sum inc over clique edges
static void rec(int d, const u64 *cand, u64 acc){
  if(f0flag) record_small(d);
  if(d==6){ // leaf: each candidate completes a 7-clique
    for(int w=0;w<NW;w++){ u64 b=cand[w]; while(b){ int y=w*64+__builtin_ctzll(b); b&=b-1;
      hadd(KEYM(7, acc + P[5][y]), 5040); } }  /* 7! orderings of a 7-set */
    return;
  }
  u64 nc[W];
  for(int w=0;w<NW;w++){ u64 b=cand[w]; while(b){ int y=w*64+__builtin_ctzll(b); b&=b-1;
      verts[d]=y; u64 nacc = acc + P[d-1][y];
      // new candidates: cand ∩ adj[y] ∩ {> y}
      int any=0;
      for(int k=0;k<NW;k++){ u64 x = cand[k] & adj[y][k];
        if(k < w) x=0; else if(k==w) x &= (y%64==63)?0:(~0ULL<<((y%64)+1));
        nc[k]=x; any|= (x!=0); }
      if(d+1<7){
        // update P[d] for candidates
        for(int k=0;k<NW;k++){ u64 bb=nc[k]; while(bb){ int z=k*64+__builtin_ctzll(bb); bb&=bb-1; P[d][z]=P[d-1][z]+inc[z^y]; } }
      }
      if(any || f0flag) { if(!any){ if(f0flag){ verts[d]=y; record_small(d+1);} } else rec(d+1, nc, nacc); }
  } }
}
int main(void){
  if(scanf("%d %d",&N,&f0flag)!=2) return 1; NW=(N+63)/64;
  for(int i=0;i<N;i++){ unsigned long long v; if(scanf("%d %llu",&supp[i],&v)!=2) return 1; inc[i]=v; }
  for(int i=0;i<N;i++) for(int j=0;j<N;j++) if(i!=j && supp[i^j]) adj[i][j/64] |= 1ULL<<(j%64);
  int cur[7]; for(int m=1;m<=7;m++) gencomp(m,0,7,cur);
  hkey=calloc(HSIZE,8); hval=calloc(HSIZE,8);
  int R; if(scanf("%d",&R)!=1) return 1;
  for(int r=0;r<R;r++){
    int x2; if(scanf("%d",&x2)!=1) return 1;
    if(!supp[x2]||x2==0){fprintf(stderr,"bad rep\n"); return 1;}
    memset(hval,0,(size_t)HSIZE*8); hcount=0;
    verts[0]=0; verts[1]=x2;
    u64 cand[W]; int any=0;
    for(int k=0;k<NW;k++){ cand[k]=adj[0][k]&adj[x2][k]; any|=cand[k]!=0; }
    // y3.. must be distinct from 0,x2 (adj excludes self; 0 not adj to 0, x2 not adj to x2)
    for(int y=0;y<N;y++) P[1][y]=inc[y]+inc[y^x2];
    u64 acc = inc[x2];
    // rec(d=2) handles recording the 2-clique and deeper ones; ordering y3<y4<... enforced by "> y" rule;
    // the first level has no lower limit, so we pass cand as is (rec uses k<w masking relative to chosen y).
    rec(2, cand, acc);
    for(size_t i=0;i<HSIZE;i++) if(hval[i]) printf("%d %d %llu %llu\n", x2, (int)(hkey[i]>>60), (unsigned long long)(hkey[i]&((1ULL<<60)-1)), (unsigned long long)hval[i]);
    fflush(stdout);
    fprintf(stderr,"rep %d done (%d/%d), keys %zu\n", x2, r+1, R, hcount);
  }
  return 0;
}
