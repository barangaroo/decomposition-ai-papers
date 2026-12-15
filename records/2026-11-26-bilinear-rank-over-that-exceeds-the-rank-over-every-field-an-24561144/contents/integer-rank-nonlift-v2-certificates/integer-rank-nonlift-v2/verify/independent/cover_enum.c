/* Independent enumerator (written for this audit).
   Enumerate all unordered sets of K linearly independent rank-1 matrices
   a b^T in M_{n x n}(F_2) whose span contains a given subspace W
   (given by generator bitmasks). Equivalent: K independent rank-1 with
   dim(image in M/W) == K - dim W. Prints each set as indices of rank-1 list.
   usage: cover_enum n K w1 w2 ...  (masks, bit i*n+j = entry (i,j)) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n,K,dW; static unsigned R1[256]; static int nr=0;
static unsigned Wb[16]; static int nW=0; /* echelon basis of W, keyed by top bit */
static unsigned Wpiv[32];
static unsigned redW(unsigned m){ for(int b=31;b>=0;b--) if((m>>b)&1 && Wpiv[b]) m^=Wpiv[b]; return m; }
static long long count=0; static int pick[16]; static unsigned img[256];
static int insert(unsigned *piv, unsigned v){ for(int b=31;b>=0;b--){ if(!((v>>b)&1)) continue; if(piv[b]) v^=piv[b]; else { piv[b]=v; return b; } } return -1; }
static void dfs(int start,int depth,unsigned *pN,unsigned *pP,int dP){
  if(depth==K){ if(dP==K-dW){ count++; for(int i=0;i<K;i++) printf("%d ",pick[i]); printf("\n"); } return; }
  for(int j=start;j<nr;j++){
    if(nr-j < K-depth) break;
    unsigned N2[32],P2[32]; memcpy(N2,pN,sizeof N2); int bn=insert(N2,R1[j]); if(bn<0) continue;
    memcpy(P2,pP,sizeof P2); int bp=insert(P2,img[j]); int nd=dP+(bp>=0);
    if(nd>K-dW) continue;
    pick[depth]=j; dfs(j+1,depth+1,N2,P2,nd);
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); K=atoi(argv[2]);
  memset(Wpiv,0,sizeof Wpiv); dW=0;
  for(int i=3;i<argc;i++){ unsigned m=strtoul(argv[i],0,10); if(insert(Wpiv,m)>=0) dW++; }
  for(unsigned a=1;a<(1u<<n);a++) for(unsigned b=1;b<(1u<<n);b++){
    unsigned m=0; for(int i=0;i<n;i++) if((a>>i)&1) for(int j=0;j<n;j++) if((b>>j)&1) m|=1u<<(i*n+j);
    R1[nr++]=m; }
  for(int i=0;i<nr;i++) img[i]=redW(R1[i]);
  fprintf(stderr,"n=%d K=%d dimW=%d rank1=%d\n",n,K,dW,nr);
  unsigned pN[32]={0},pP[32]={0}; dfs(0,0,pN,pP,0);
  fprintf(stderr,"COUNT %lld\n",count); return 0; }
