/* Clean-room exhaustive check of the batch-erasure frontier d(k) = max{0, floor(k/2)-2, k-16}.
   For H subset of F_2^5 (batch labels), breaking number d(H) = (k - max_{a!=0} |W(a)|)/2,
   W(a) = sum_{h in H} (-1)^{a.h}  (d = min weight of nonconstant affine cuts on H; 0 if H not spanning).
   Translation invariance: WLOG 0 in H. Enumerate all 2^31 subsets containing 0 by Gray code.
   Also checks the claimed 32-element ordering attains the optimum at every prefix. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int sgn[32][32];
int main(void){
  for(int a=0;a<32;a++)for(int x=0;x<32;x++)sgn[a][x]=(__builtin_popcount(a&x)&1)?-1:1;
  int W[32]; int best[33]; long long cnt[33];
  for(int k=0;k<=32;k++){best[k]=-1;cnt[k]=0;}
  for(int a=0;a<32;a++)W[a]=sgn[a][0];   /* H={0} */
  int k=1; uint32_t g=0;
  for(uint64_t i=0;;i++){
    int m=0; for(int a=1;a<32;a++){int v=W[a]<0?-W[a]:W[a]; if(v>m)m=v;}
    int d=(k-m)/2; if(d>best[k]){best[k]=d;cnt[k]=0;} if(d==best[k])cnt[k]++;
    if(i==(1ULL<<31)-1)break;
    int bit=__builtin_ctzll(i+1); /* toggle element bit+1 (elements 1..31) */
    int x=bit+1; uint32_t mask=1u<<bit;
    if(g&mask){g&=~mask;k--;for(int a=0;a<32;a++)W[a]-=sgn[a][x];}
    else{g|=mask;k++;for(int a=0;a<32;a++)W[a]+=sgn[a][x];}
  }
  int ok=1;
  printf("k,max_breaking_number,claimed,num_sets_containing0_attaining\n");
  for(int kk=1;kk<=32;kk++){int c=kk/2-2; if(kk-16>c)c=kk-16; if(c<0)c=0;
    printf("%d,%d,%d,%lld\n",kk,best[kk],c,cnt[kk]); if(best[kk]!=c)ok=0;}
  int ord[32]={0,1,2,4,8,16,12,31,29,7,20,6,11,21,24,22,23,13,30,26,17,15,3,14,28,27,25,9,5,10,19,18};
  int seen[32]={0}; for(int i=0;i<32;i++){if(seen[ord[i]])ok=0; seen[ord[i]]=1;}
  int Wp[32]={0}; int pok=1;
  for(int i=0;i<32;i++){for(int a=0;a<32;a++)Wp[a]+=sgn[a][ord[i]];
    int kk=i+1,m=0; for(int a=1;a<32;a++){int v=Wp[a]<0?-Wp[a]:Wp[a]; if(v>m)m=v;}
    if((kk-m)/2!=best[kk])pok=0;}
  printf("frontier matches claim: %s; claimed ordering is a permutation attaining optimum at all 32 prefixes: %s\n",ok?"yes":"NO",pok?"yes":"NO");
  return 0;
}
