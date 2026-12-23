// Independent check of Theorem O: for odd N and odd t with 6 <= t-N <= (N-1)/2,
// no A subset [1,N] with |A| = (N+1)/2 avoids t as a subset sum.
// Plain DFS over increasing elements with a subset-sum bitset; a branch is cut as soon as t is a sum.
// Also reports the number of avoiding sets for u = t-N in {2,4} (expected > 0) as a control.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define W 4
static int N,K,t; static long long found;
static void rec(int next,int k,const uint64_t*S){
  if(k==K){found++;return;}
  for(int x=next;x<=N-(K-k-1);x++){
    uint64_t T[W]; memcpy(T,S,sizeof T);
    int ws=x>>6,b=x&63;
    for(int i=W-1;i>=0;i--){uint64_t v=0;int j=i-ws; if(j>=0){v=S[j]<<b; if(b&&j>0) v|=S[j-1]>>(64-b);} T[i]|=v;}
    if((T[t>>6]>>(t&63))&1) continue;
    rec(x+1,k+1,T);
  }
}
int main(int argc,char**argv){ int N0=atoi(argv[1]),N1=atoi(argv[2]); long long bad=0;
  for(N=N0;N<=N1;N+=2){ K=(N+1)/2;
    int umax=argc>3?atoi(argv[3]):(N-1)/2; for(int u=2;u<=umax;u+=2){ t=N+u; if(t>=64*W) return 2; uint64_t S[W]={1,0,0,0}; found=0; rec(1,0,S);
      printf("N=%d t=%d u=%d avoiding_sets=%lld%s\n",N,t,u,found,(u>=6&&found)?"  COUNTEREXAMPLE":""); if(u>=6&&found) bad++; }
    fflush(stdout);}
  printf("failures=%lld\n",bad); return bad?1:0; }
