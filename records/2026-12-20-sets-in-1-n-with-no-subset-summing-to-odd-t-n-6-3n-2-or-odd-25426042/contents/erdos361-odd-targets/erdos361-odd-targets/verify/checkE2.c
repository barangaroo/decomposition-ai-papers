/* Independent brute force for Theorem E2: N even, t odd, N < t <= 2N-1.
   Enumerate ALL subsets A of [1,N] with |A| = N/2+1 (Gosper's hack over bitmasks), compute subset sums
   by a 64-bit-word bitset, count sets with t not a subset sum. No pruning, no structure used. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc,char**argv){ int N0=atoi(argv[1]),N1=atoi(argv[2]);
  for(int N=N0;N<=N1;N+=2){ int k=N/2+1; long bad[64]={0}; long sets=0;
    uint64_t v=(1ULL<<k)-1, lim=1ULL<<N;
    while(v<lim){ uint64_t S[8]={1,0,0,0,0,0,0,0}; /* sums up to 511 */
      for(int x=1;x<=N;x++) if(v>>(x-1)&1){ int q=x>>6,o=x&63;
        for(int i=7;i>=0;i--){ uint64_t w=0; int j=i-q; if(j>=0){ w=S[j]<<o; if(o&&j>=1) w|=S[j-1]>>(64-o);} S[i]|=w; } }
      sets++;
      for(int t=N+1;t<=2*N-1;t+=2) if(!((S[t>>6]>>(t&63))&1)) bad[(t-N)]++;
      uint64_t c=v&-v, r=v+c; v=(((r^v)>>2)/c)|r; }
    printf("N=%d sets=%ld:",N,sets); int any=0;
    for(int t=N+1;t<=2*N-1;t+=2) if(bad[t-N]){ printf(" t=%d:%ld",t,bad[t-N]); any=1;}
    printf(any?"\n":" none avoid any odd t in (N,2N-1]\n"); fflush(stdout); }
  return 0; }
