// Main-case enumerator for odd cutoff N, odd target t = N+u (u even).
// Main case: A has exactly one element of each group:
//   {u/2}, {N}, {x,u-x} (1<=x<u/2), {y,t-y} (u<y<t/2; the pair {u,N} is fixed to N).
// Count all such A with t not in Sigma(A).  Unit propagation: e is forbidden iff t-e in Sigma(current).
// usage: mainenum N u [print]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 8   /* supports t < 512 */
typedef struct { uint64_t w[W]; } bs;
static int TR=0; static int N,u,t,nw,G; static int ga[512],gb[512]; static long long sols,nodes; static int printmax; static int chosen[512];
static inline int get(const bs*b,int i){return (b->w[i>>6]>>(i&63))&1;}
static inline void addel(bs*b,int e){ // b |= b<<e, truncated to [0,t]
  int ws=e>>6, bsft=e&63; for(int i=nw-1;i>=0;i--){ uint64_t v=0; int j=i-ws; if(j>=0){ v=b->w[j]<<bsft; if(bsft&&j-1>=0) v|=b->w[j-1]>>(64-bsft);} b->w[i]|=v; }
  int top=t+1; if(top<nw*64){ int k=top>>6; b->w[k]&=(top&63)?((1ULL<<(top&63))-1):0; for(int i=k+1;i<nw;i++) b->w[i]=0; } }
static void rec(bs S,int*state){ // state[g]: 0 undecided, 1 chose a, 2 chose b
  nodes++;
  // propagate
  int changed=1;
  int st[512]; memcpy(st,state,sizeof(int)*G);
  while(changed){ changed=0;
    for(int g=0;g<G;g++) if(!st[g]){ int fa=get(&S,t-ga[g]), fb=(gb[g]<0)?1:get(&S,t-gb[g]);
      if(fa&&fb){ if(TR) printf("  dead: %d and %d both forbidden\n",ga[g],gb[g]); return;} if(fa){st[g]=2;addel(&S,gb[g]);changed=1; if(TR) printf("  force %d (since t-%d=%d in S)\n",gb[g],ga[g],t-ga[g]);} else if(fb){st[g]=1;addel(&S,ga[g]);changed=1; if(TR) printf("  force %d (since t-%d=%d in S)\n",ga[g],gb[g],t-gb[g]);} }
    if(get(&S,t)) return; }
  int g0=-1; for(int g=0;g<G;g++) if(!st[g]){g0=g;break;}
  if(g0<0){ sols++; if(sols<=printmax){ printf("SOL N=%d t=%d u=%d A=",N,t,u); for(int y=1;y<=N;y++){int in=0; for(int g=0;g<G;g++){ if(st[g]==1&&ga[g]==y) in=1; if(st[g]==2&&gb[g]==y) in=1;} if(in) printf("%d ",y);} printf("\n"); } return; }
  for(int c=1;c<=2;c++){ bs S2=S; st[g0]=c; if(TR) printf("branch: choose %d\n",c==1?ga[g0]:gb[g0]); addel(&S2,c==1?ga[g0]:gb[g0]); if(!get(&S2,t)) rec(S2,st); }
  st[g0]=0;
}
int main(int argc,char**argv){ N=atoi(argv[1]); u=atoi(argv[2]); printmax=argc>3?atoi(argv[3]):0; TR=argc>4?atoi(argv[4]):0; t=N+u; nw=(t+64)/64; if(nw>W){fprintf(stderr,"t too big\n");return 1;}
  G=0; // forced groups: single elements with gb=-1
  ga[G]=N; gb[G]=-1; G++; if(u>=2){ga[G]=u/2; gb[G]=-1; G++;}
  // order: large pairs first (they constrain more)
  for(int y=(t-1)/2; y>u; y--){ ga[G]=t-y; gb[G]=y; G++; }
  for(int x=1;x<u/2;x++){ ga[G]=u-x; gb[G]=x; G++; }
  bs S; memset(&S,0,sizeof S); S.w[0]=1; int state[512]={0};
  rec(S,state); printf("N=%d u=%d t=%d sols=%lld nodes=%lld\n",N,u,t,sols,nodes); return 0; }
