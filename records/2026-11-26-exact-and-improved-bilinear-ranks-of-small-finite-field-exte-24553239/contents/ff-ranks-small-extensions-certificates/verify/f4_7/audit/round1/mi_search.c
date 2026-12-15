// Independent auditor 2-mode mutually-intersecting (MI) search over all of S_15.
// Criterion (rank form, derived independently): (Ma, sigma(Mb)) is MI iff for every
// support A of a weight-7 codeword of Ma, the columns tau(A) of Mb (tau = sigma^{-1})
// have rank 7, and for every support A of a weight-8 codeword of Ma they have rank 7.
// Pruning: partial images tau(A ∩ assigned) of a weight-7 support A must be
// linearly independent (rank == size), and weight-8 supports must keep rank >= size-1.
// No symmetry breaking: every tau is enumerated explicitly (15 top-level jobs).
// Convention: sigma(M) has new_col[sigma(j)] = old_col[j].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>

#define N 15
static int MUL[4][4];
static int G[4][7][N];
static uint16_t *S7[4], *S8[4]; static int n7[4], n8[4];
static uint8_t RK[4][1<<N];

static int rank_cols(int c, uint16_t mask){
  int M[7][N]; int cols[N], nc=0;
  for(int j=0;j<N;j++) if(mask>>j&1) cols[nc++]=j;
  for(int i=0;i<7;i++) for(int t=0;t<nc;t++) M[i][t]=G[c][i][cols[t]];
  int r=0; int INV[4]={0,1,3,2};
  for(int t=0;t<nc && r<7;t++){
    int p=-1; for(int i=r;i<7;i++) if(M[i][t]){p=i;break;}
    if(p<0) continue;
    for(int s=0;s<nc;s++){int x=M[r][s];M[r][s]=M[p][s];M[p][s]=x;}
    int iv=INV[M[r][t]]; for(int s=0;s<nc;s++) M[r][s]=MUL[iv][M[r][s]];
    for(int i=0;i<7;i++) if(i!=r && M[i][t]){int f=M[i][t]; for(int s=0;s<nc;s++) M[i][s]^=MUL[f][M[r][s]];}
    r++;
  }
  return r;
}

static void build(int c){
  // enumerate codewords
  static uint32_t cw[16384]; cw[0]=0; int sz=1;
  uint32_t rows[7];
  for(int i=0;i<7;i++){ uint32_t r=0; for(int j=0;j<N;j++) r|=(uint32_t)G[c][i][j]<<(2*j); rows[i]=r; }
  for(int i=0;i<7;i++){ for(int a=1;a<4;a++){ uint32_t ra=0; for(int j=0;j<N;j++) ra|=(uint32_t)MUL[a][(rows[i]>>(2*j))&3]<<(2*j);
      for(int m=0;m<sz;m++) cw[a*sz+m]=cw[m]^ra; } sz*=4; }
  static uint8_t seen[1<<N]; memset(seen,0,sizeof seen);
  S7[c]=malloc(2*4096); S8[c]=malloc(2*4096); n7[c]=n8[c]=0;
  int minw=99;
  for(int m=1;m<16384;m++){ uint16_t s=0; for(int j=0;j<N;j++) if((cw[m]>>(2*j))&3) s|=1<<j;
    int w=__builtin_popcount(s); if(w<minw)minw=w;
    if(seen[s]) continue; seen[s]=1;
    if(w==7) S7[c][n7[c]++]=s; else if(w==8) S8[c][n8[c]++]=s; }
  for(int m=0;m<(1<<N);m++) RK[c][m]=(uint8_t)rank_cols(c,(uint16_t)m);
  printf("class %d: d=%d |S7|=%d |S8|=%d\n",c,minw,n7[c],n8[c]);
}

typedef struct { int a,b; int first; long long count; long long nodes; int *sols; long long nsol, cap; } Job;
static int order_[N];
// per-position list of sets containing it
static void search(Job *J){
  int a=J->a,b=J->b;
  int nsets=n7[a]+n8[a];
  uint16_t *sets=malloc(2*nsets); int *sz=malloc(sizeof(int)*nsets);
  for(int i=0;i<n7[a];i++){sets[i]=S7[a][i];sz[i]=7;}
  for(int i=0;i<n8[a];i++){sets[n7[a]+i]=S8[a][i];sz[n7[a]+i]=8;}
  // containing lists
  int *cont[N]; int ncont[N];
  for(int p=0;p<N;p++){ cont[p]=malloc(sizeof(int)*nsets); ncont[p]=0; for(int i=0;i<nsets;i++) if(sets[i]>>p&1) cont[p][ncont[p]++]=i; }
  uint16_t *img=calloc(nsets,2); int *cnt=calloc(nsets,sizeof(int));
  int tau[N]; uint16_t used=0;
  // iterative DFS over positions order_[0..14]
  int lvl=0; int choice[N+1];
  int p0=order_[0];
  tau[p0]=J->first; used=1<<J->first;
  for(int t=0;t<ncont[p0];t++){int i=cont[p0][t]; img[i]|=1<<J->first; cnt[i]++;}
  lvl=1; choice[1]=-1;
  while(lvl>=1){
    int p=order_[lvl];
    // undo previous choice at this level
    if(choice[lvl]>=0){ int v=choice[lvl]; used&=~(1<<v); for(int t=0;t<ncont[p];t++){int i=cont[p][t]; img[i]&=~(1<<v); cnt[i]--;} }
    int v=choice[lvl]+1; int found=0;
    for(;v<N;v++){
      if(used>>v&1) continue;
      J->nodes++;
      int ok=1;
      for(int t=0;t<ncont[p];t++){int i=cont[p][t]; uint16_t m=img[i]|(1<<v); int k=cnt[i]+1; int r=RK[b][m];
        if(sz[i]==7){ if(r<k){ok=0;break;} }
        else { if(r<k-1 || (k==8 && r<7)){ok=0;break;} }
      }
      if(ok){found=1;break;}
    }
    if(!found){ choice[lvl]=-1; lvl--; continue; }
    choice[lvl]=v; used|=1<<v; tau[p]=v; for(int t=0;t<ncont[p];t++){int i=cont[p][t]; img[i]|=1<<v; cnt[i]++;}
    if(lvl==N-1){
      // full check (redundant)
      int ok=1; for(int i=0;i<nsets;i++){ int r=RK[b][img[i]]; if(r<7){ok=0;break;} }
      if(ok){ J->count++;
        if(J->nsol>=J->cap){J->cap=J->cap?2*J->cap:1024; J->sols=realloc(J->sols,sizeof(int)*N*J->cap);}
        // store sigma = tau^{-1}
        for(int j=0;j<N;j++) J->sols[J->nsol*N+tau[j]]=j; J->nsol++; }
      // undo and continue at same level
      continue;
    }
    lvl++; choice[lvl]=-1;
  }
  free(img);free(cnt);free(sets);free(sz); for(int p=0;p<N;p++) free(cont[p]);
}

static Job jobs[10*N]; static int njobs, next_job; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
static void *worker(void*arg){ (void)arg; for(;;){ pthread_mutex_lock(&mu); int j=next_job++; pthread_mutex_unlock(&mu); if(j>=njobs) return NULL; search(&jobs[j]); fprintf(stderr,"job a=%d b=%d first=%d count=%lld nodes=%lld\n",jobs[j].a,jobs[j].b,jobs[j].first,jobs[j].count,jobs[j].nodes); } }

int main(int argc,char**argv){
  int lg[4]={-1,0,1,2}; int ex[3]={1,2,3};
  for(int a=0;a<4;a++)for(int b=0;b<4;b++) MUL[a][b]=(a&&b)?ex[(lg[a]+lg[b])%3]:0;
  FILE*f=fopen(argv[1],"r"); for(int c=0;c<4;c++)for(int i=0;i<7;i++)for(int j=0;j<N;j++) if(fscanf(f,"%d",&G[c][i][j])!=1) return 1; fclose(f);
  for(int c=0;c<4;c++) build(c);
  for(int p=0;p<N;p++) order_[p]=p;
  int pairs[10][2]; int np=0; for(int a=0;a<4;a++) for(int b=a;b<4;b++){pairs[np][0]=a;pairs[np][1]=b;np++;}
  for(int q=0;q<np;q++) for(int v=0;v<N;v++){ if(argc>3){ char key[3]={(char)('0'+pairs[q][0]),(char)('0'+pairs[q][1]),0}; if(!strstr(argv[3],key)) continue; } Job*J=&jobs[njobs++]; memset(J,0,sizeof *J); J->a=pairs[q][0]; J->b=pairs[q][1]; J->first=v; }
  pthread_t th[3]; for(int t=0;t<3;t++) pthread_create(&th[t],0,worker,0); for(int t=0;t<3;t++) pthread_join(th[t],0);
  for(int q=0;q<np;q++){ if(argc>3){ char key[3]={(char)('0'+pairs[q][0]),(char)('0'+pairs[q][1]),0}; if(!strstr(argv[3],key)) continue; } long long cnt=0,nodes=0; for(int j=0;j<njobs;j++) if(jobs[j].a==pairs[q][0]&&jobs[j].b==pairs[q][1]){cnt+=jobs[j].count;nodes+=jobs[j].nodes;}
    printf("pair (M%d, M%d): MI sigmas in S15 = %lld (nodes %lld)\n",pairs[q][0],pairs[q][1],cnt,nodes);
    if(pairs[q][0]==pairs[q][1] && cnt>0){ char fn[256]; snprintf(fn,sizeof fn,"%s_X%d.txt",argv[2],pairs[q][0]); FILE*o=fopen(fn,"w");
      for(int j=0;j<njobs;j++) if(jobs[j].a==pairs[q][0]&&jobs[j].b==pairs[q][1]) for(long long s=0;s<jobs[j].nsol;s++){ for(int k=0;k<N;k++) fprintf(o,"%d ",jobs[j].sols[s*N+k]); fprintf(o,"\n"); }
      fclose(o); }
  }
  return 0;
}
