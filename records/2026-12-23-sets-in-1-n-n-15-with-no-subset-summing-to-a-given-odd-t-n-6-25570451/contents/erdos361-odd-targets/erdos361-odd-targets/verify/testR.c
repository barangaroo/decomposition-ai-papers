/* Exhaustive test of Lemma R: t odd, A ⊆ [1,M] with max A = M, 2M+1 <= t,
   |A| = k >= max(ceil((t+5)/4), floor(M/2)+1). Is t always a subset sum?
   Prints every counterexample (A avoiding t). DFS over sets in decreasing order with
   subset-sum bitsets (t <= 4M so 128-bit-ish; we use arrays). */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#define MAXT 256
typedef struct { uint64_t w[4]; } bs;
static int M,t,k; static int chosen[64]; static long found, nodes;
static inline int has(const bs*b,int i){return (b->w[i>>6]>>(i&63))&1;}
static void shl_or(bs*out,const bs*in,int s){ /* out = in | (in<<s), truncated to MAXT */
  bs r=*in; int q=s>>6,o=s&63;
  for(int i=3;i>=0;i--){ uint64_t v=0; int j=i-q;
    if(j>=0){ v=in->w[j]<<o; if(o&&j-1>=0) v|=in->w[j-1]>>(64-o);} r.w[i]|=v; }
  *out=r; }
static void dfs(int next,int cnt,bs S){ /* choose remaining elements from [1,next] */
  nodes++;
  if(has(&S,t)) return;
  if(cnt==k){ found++; if(found<=5){printf("  M=%d t=%d k=%d A={",M,t,k); for(int i=0;i<cnt;i++)printf("%d%s",chosen[i],i+1<cnt?",":""); printf("}\n");} return; }
  if(next < k-cnt) return;
  for(int x=next;x>=k-cnt;x--){ bs S2; shl_or(&S2,&S,x); chosen[cnt]=x; dfs(x-1,cnt+1,S2); if(found>5) return; }
}
int main(int argc,char**argv){ int M0=atoi(argv[1]),M1=atoi(argv[2]);
  for(M=M0;M<=M1;M++){ long inst=0, allnodes=0;
    for(t=2*M+1;t<=4*M && t<MAXT;t+=2){
      int k1=(t+5+3)/4, k2=M/2+1; k = k1>k2?k1:k2; if(k>M) continue;
      found=0; nodes=0; bs S; memset(&S,0,sizeof S); S.w[0]=1; shl_or(&S,&S,M); chosen[0]=M;
      dfs(M-1,1,S); inst++; allnodes+=nodes;
      if(found) printf("M=%d t=%d k=%d: %ld counterexamples\n",M,t,k,found);
    } printf("M=%d instances=%ld nodes=%ld\n",M,inst,allnodes); fprintf(stderr,"M=%d done\n",M); }
  return 0; }
