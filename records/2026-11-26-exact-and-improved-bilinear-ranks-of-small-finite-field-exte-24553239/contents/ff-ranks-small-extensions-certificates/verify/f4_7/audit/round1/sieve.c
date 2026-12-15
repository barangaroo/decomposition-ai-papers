// Independent auditor sieve: given C1=<G1>, C2=<G2>, base C3~=<G3> (k x n over F4),
// enumerate all diagonal scalings D3 in (F4^*)^n with D3[0]=1 and decide whether
// (C1, C2, D3*C3~) can be a rank-n decomposition of a k-dim division algebra
// (i.e. u.v not in (D3 C3~)^perp for all nonzero u in C1, v in C2).
// Sieve (sound): if supp(u.v) = T with nullity_{C3~}(T) = 1 (unique projective dual word h on T,
// with full support T), then D3 is killed whenever D3|_T is proportional to h/(u.v) on T.
// Only T with |T| in [wmin,wmax] are used. Survivors are then checked exactly by
// det(G1 diag(w) G2^T) != 0 for all nonzero w in D3*C3~.
// Input file: n k wmin wmax, then G1, G2, G3 rows; optional trailing line "truth d0..d{n-1}".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int MUL[4][4], INV[4]={0,1,3,2};
static int n,k,wmin,wmax; static int G1[8][16],G2[8][16],G3[8][16];
static int rank_mat(int M[][16], int rows, int cols){
  int A[16][16]; for(int i=0;i<rows;i++)for(int j=0;j<cols;j++)A[i][j]=M[i][j];
  int r=0; for(int c=0;c<cols&&r<rows;c++){int p=-1;for(int i=r;i<rows;i++)if(A[i][c]){p=i;break;} if(p<0)continue;
    for(int j=0;j<cols;j++){int t=A[r][j];A[r][j]=A[p][j];A[p][j]=t;} int iv=INV[A[r][c]]; for(int j=0;j<cols;j++)A[r][j]=MUL[iv][A[r][j]];
    for(int i=0;i<rows;i++) if(i!=r&&A[i][c]){int f=A[i][c];for(int j=0;j<cols;j++)A[i][j]^=MUL[f][A[r][j]];} r++;}
  return r;
}
static int det_nonzero(int M[][16], int kk){ return rank_mat(M,kk,kk)==kk; }
static int enum_words(int G[][16], int out[][16], int projective){ // returns count
  int cnt=0; int tot=1; for(int i=0;i<k;i++) tot*=4;
  for(int m=1;m<tot;m++){ int a[8]; int mm=m; for(int i=0;i<k;i++){a[i]=mm&3;mm>>=2;}
    int first=-1; for(int i=0;i<k;i++) if(a[i]){first=i;break;}
    (void)first; int w[16]={0}; for(int i=0;i<k;i++) if(a[i]) for(int j=0;j<n;j++) w[j]^=MUL[a[i]][G[i][j]];
    if(projective){ int f=-1; for(int j=0;j<n;j++) if(w[j]){f=j;break;} if(w[f]!=1) continue; }
    memcpy(out[cnt++],w,sizeof w); }
  return cnt;
}
int cmpu(const void*x,const void*y){uint64_t a=*(const uint64_t*)x,b=*(const uint64_t*)y;return a<b?-1:a>b;}
int main(int argc,char**argv){
  int lg[4]={-1,0,1,2}, ex[3]={1,2,3};
  for(int a=0;a<4;a++)for(int b=0;b<4;b++) MUL[a][b]=(a&&b)?ex[(lg[a]+lg[b])%3]:0;
  FILE*f=fopen(argv[1],"r"); if(fscanf(f,"%d %d %d %d",&n,&k,&wmin,&wmax)!=4) return 1;
  for(int t=0;t<3;t++){ int (*G)[16]= t==0?G1: t==1?G2:G3; for(int i=0;i<k;i++)for(int j=0;j<n;j++) if(fscanf(f,"%d",&G[i][j])!=1) return 1; }
  int truth[16]; int has_truth=0; char kw[16]; if(fscanf(f,"%15s",kw)==1 && !strcmp(kw,"truth")){ has_truth=1; for(int j=0;j<n;j++) if(fscanf(f,"%d",&truth[j])!=1) return 1; }
  fclose(f);
  // nullity table and unique dual word per support T (for |T| in [wmin,wmax])
  int NT=1<<n; int8_t *nul=malloc(NT); int8_t (*h)[16]=calloc(NT,16);
  for(int T=0;T<NT;T++){ nul[T]=-1; int s=__builtin_popcount(T); if(s<wmin||s>wmax) continue;
    int M[16][16]; int cols[16],nc=0; for(int j=0;j<n;j++) if(T>>j&1) cols[nc++]=j;
    for(int i=0;i<k;i++) for(int c=0;c<nc;c++) M[i][c]=G3[i][cols[c]];
    int r=rank_mat(M,k,nc); nul[T]=(int8_t)(nc-r);
    if(nc-r==1){ // find the dual word by brute force over 4^nc with first coord 1 (nc<=wmax<=9)
      int tot=1; for(int c=1;c<nc;c++) tot*=4; int found=0;
      for(int m=0;m<tot;m++){ int x[16]; x[0]=1; int mm=m; for(int c=1;c<nc;c++){x[c]=mm&3;mm>>=2;}
        int ok=1; for(int i=0;i<k&&ok;i++){int s2=0; for(int c=0;c<nc;c++) s2^=MUL[G3[i][cols[c]]][x[c]]; if(s2) ok=0;}
        if(ok){ int full=1; for(int c=0;c<nc;c++) if(!x[c]) full=0; if(full){ for(int c=0;c<nc;c++) h[T][cols[c]]=(int8_t)x[c]; found=1; } else nul[T]=-2; break; } }
      if(!found && nul[T]==1) nul[T]=-2; }
  }
  static int U[16384][16], V[16384][16];
  int nu=enum_words(G1,U,1), nv=enum_words(G2,V,1);
  int *um=malloc(sizeof(int)*nu), *vm=malloc(sizeof(int)*nv);
  for(int i=0;i<nu;i++){int m=0;for(int j=0;j<n;j++) if(U[i][j]) m|=1<<j; um[i]=m;}
  for(int i=0;i<nv;i++){int m=0;for(int j=0;j<n;j++) if(V[i][j]) m|=1<<j; vm[i]=m;}
  long long ND=1; for(int j=1;j<n;j++) ND*=3;
  uint8_t *killed=calloc(ND,1); long long ncol=0;
  int DIG[4]={-1,0,1,2}; int VAL[3]={1,2,3};
  long long P3[17]; P3[0]=1; for(int j=1;j<17;j++) P3[j]=P3[j-1]*3;
  uint64_t *keys=NULL; long long nk=0, cap=0;
  for(int i=0;i<nu;i++) for(int t=0;t<nv;t++){
    int T=um[i]&vm[t]; if(nul[T]!=1) continue; ncol++;
    int r[16]={0}; int first=-1; for(int j=0;j<n;j++) if(T>>j&1){ int z=MUL[U[i][j]][V[t][j]]; r[j]=MUL[h[T][j]][INV[z]]; if(first<0) first=j; }
    int nr=INV[r[first]]; uint64_t key=(uint64_t)T; for(int j=0;j<n;j++) if(T>>j&1) key|=(uint64_t)MUL[nr][r[j]]<<(16+2*j);
    if(nk>=cap){cap=cap?2*cap:4096; keys=realloc(keys,8*cap);} keys[nk++]=key;
  }
  int cmpu(const void*x,const void*y);
  qsort(keys,nk,8,cmpu); long long nuq=0; for(long long q=0;q<nk;q++) if(q==0||keys[q]!=keys[q-1]) keys[nuq++]=keys[q];
  for(long long q=0;q<nuq;q++){
    int T=(int)(keys[q]&0xFFFF); int r[16]; for(int j=0;j<n;j++) r[j]=(int)((keys[q]>>(16+2*j))&3);
    int free_[16],nf=0; for(int j=1;j<n;j++) if(!(T>>j&1)) free_[nf++]=j;
    for(int lam=1;lam<4;lam++){
      if((T&1) && MUL[lam][r[0]]!=1) continue;
      long long base=0; for(int j=1;j<n;j++) if(T>>j&1) base+=P3[j-1]*DIG[MUL[lam][r[j]]];
      long long nfc=P3[nf];
      for(long long c=0;c<nfc;c++){ long long idx=base, cc=c; for(int qq=0;qq<nf;qq++){ idx+=P3[free_[qq]-1]*(cc%3); cc/=3; } killed[idx]=1; }
    }
  }
  fprintf(stderr,"distinct constraints=%lld\n",nuq);
  long long surv=0, surv_div=0; int truth_killed=-1;
  if(has_truth){ long long idx=0,p3=1; int s=INV[truth[0]]; for(int j=1;j<n;j++){ idx+=p3*DIG[MUL[s][truth[j]]]; p3*=3; } truth_killed=killed[idx]; }
  static int W[16384][16];
  for(long long d=0; d<ND; d++){ if(killed[d]) continue; surv++;
    int D[16]; D[0]=1; long long dd=d; for(int j=1;j<n;j++){ D[j]=VAL[dd%3]; dd/=3; }
    int G3s[8][16]; for(int i=0;i<k;i++) for(int j=0;j<n;j++) G3s[i][j]=MUL[D[j]][G3[i][j]];
    int nw=enum_words(G3s,W,0); int ok=1;
    for(int q=0;q<nw&&ok;q++){ int M[16][16]; for(int a=0;a<k;a++) for(int b=0;b<k;b++){ int s=0; for(int j=0;j<n;j++) s^=MUL[MUL[G1[a][j]][W[q][j]]][G2[b][j]]; M[a][b]=s; }
      if(!det_nonzero(M,k)) ok=0; }
    if(ok) surv_div++;
  }
  printf("n=%d k=%d |T| in [%d,%d]: collisions=%lld scalings=%lld sieve_survivors=%lld exact_division_survivors=%lld",n,k,wmin,wmax,ncol,ND,surv,surv_div);
  if(has_truth) printf(" truth_D3_killed=%d",truth_killed);
  printf("\n"); return 0;
}
