/* Independent classification of [10,5,>=5]_q linear codes (q = 3 or 4), written from scratch
 * for the audit.  Compile: cc -O2 -DQ=4 classify.c -o classify4
 *
 * Mode "count PART NPARTS": enumerate every 5x5 matrix P (up to column scaling, which acts freely
 *   on nonzero columns) such that [I_5 | P] generates a code with minimum distance >= 5.
 *   Prints the weighted count  N_sys = #{P}  and a sample of matrices with invariants.
 * Mode "aut FILE": read generator matrices (one per line, 50 digits row-major), compute invariants,
 *   the full monomial automorphism group (pi, D), and print it.
 * Field encoding: q=4: 0,1,2=w,3=w^2 (addition = XOR); q=3: integers mod 3.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#ifndef Q
#define Q 4
#endif
#define N 10
#define K 5

static int fadd[Q][Q], fmul[Q][Q], finv[Q];
static void field_init(void){
  for(int a=0;a<Q;a++)for(int b=0;b<Q;b++){
    if(Q==4){ fadd[a][b]=a^b;
      /* w^2=w+1 ; represent a = a0 + a1 w */
      int a0=a&1,a1=a>>1,b0=b&1,b1=b>>1;
      int c0=(a0&b0)^(a1&b1), c1=(a0&b1)^(a1&b0)^(a1&b1);
      fmul[a][b]=c0|(c1<<1);
    } else { fadd[a][b]=(a+b)%Q; fmul[a][b]=(a*b)%Q; }
  }
  for(int a=1;a<Q;a++)for(int b=1;b<Q;b++) if(fmul[a][b]==1) finv[a]=b;
}

/* ---------------- systematic enumeration ---------------- */
typedef struct { int v[5]; } row_t;
static row_t cand[4096]; static int ncand=0;
static int P[5][5];
/* combos: for chosen rows 0..k-1, all coefficient vectors a in F^k: stored parity part + wt(a) */
static int comb[6][1024][5]; static int combw[6][1024];
static long double total_weighted=0; static unsigned long long leaves=0;
static int sample_every=0; static FILE *samplef=NULL; static unsigned long long leafctr=0; static int g_part=0,g_nparts=1;

static int wt5(const int*v){int w=0;for(int i=0;i<5;i++) w+=(v[i]!=0);return w;}

static void rec(int k){
  if(k==5){
    int nz=0; for(int c=0;c<5;c++){int z=1;for(int r=0;r<5;r++) if(P[r][c]) z=0; if(!z) nz++;}
    long double w=1; for(int i=0;i<nz;i++) w*= (Q-1);
    total_weighted+=w; leaves++;
    leafctr++;
    if(samplef && (leafctr % sample_every)==0){
      for(int r=0;r<5;r++){ for(int c=0;c<5;c++) fputc('0'+(r==c),samplef); for(int c=0;c<5;c++) fputc('0'+P[r][c],samplef);} fputc('\n',samplef);
    }
    return;
  }
  int ncomb=1; for(int i=0;i<k;i++) ncomb*=Q;
  for(int ci=0;ci<ncand;ci++){
    if(k==1 && ci%g_nparts!=g_part) continue;
    const int *v=cand[ci].v; int ok=1;
    /* column normalization: if column c is zero in rows <k, entry must be 0 or 1 */
    for(int c=0;c<5 && ok;c++){ int z=1; for(int r=0;r<k;r++) if(P[r][c]) z=0; if(z && v[c]>1) ok=0; }
    if(!ok) continue;
    /* check combos a + 1*v  (projectively all combos involving new row) */
    for(int a=0;a<ncomb && ok;a++){
      int s[5]; for(int c=0;c<5;c++) s[c]=fadd[comb[k][a][c]][v[c]];
      if(wt5(s) < 5-(combw[k][a]+1)) ok=0;
    }
    if(!ok) continue;
    for(int c=0;c<5;c++) P[k][c]=v[c];
    /* build combos for k+1 */
    for(int a=0;a<ncomb;a++) for(int x=0;x<Q;x++){
      int idx=a+x*ncomb;
      for(int c=0;c<5;c++) comb[k+1][idx][c]=fadd[comb[k][a][c]][fmul[x][v[c]]];
      combw[k+1][idx]=combw[k][a]+(x!=0);
    }
    rec(k+1);
  }
}

/* ---------------- code utilities ---------------- */
static int G[5][10];
static int codewords[1024][10]; static int ncw;
static void gen_codewords(int g[5][10]){
  ncw=0; int tot=1; for(int i=0;i<5;i++) tot*=Q;
  for(int m=0;m<tot;m++){int a[5],t=m; for(int i=0;i<5;i++){a[i]=t%Q;t/=Q;}
    for(int j=0;j<10;j++){int s=0; for(int i=0;i<5;i++) s=fadd[s][fmul[a[i]][g[i][j]]]; codewords[ncw][j]=s;}
    ncw++;}
}
static int rank_mat(int m[][10], int rows, int cols){
  int a[16][10]; for(int i=0;i<rows;i++)for(int j=0;j<cols;j++)a[i][j]=m[i][j];
  int r=0; for(int c=0;c<cols && r<rows;c++){int p=-1; for(int i=r;i<rows;i++) if(a[i][c]){p=i;break;} if(p<0) continue;
    for(int j=0;j<cols;j++){int t=a[r][j];a[r][j]=a[p][j];a[p][j]=t;}
    int iv=finv[a[r][c]]; for(int j=0;j<cols;j++) a[r][j]=fmul[iv][a[r][j]];
    for(int i=0;i<rows;i++) if(i!=r && a[i][c]){int f=a[i][c]; for(int j=0;j<cols;j++) a[i][j]=fadd[a[i][j]][fmul[(Q==4?f:(Q-f)%Q)][a[r][j]]];}
    r++;}
  return r;
}
/* invariant string: weight distribution, #S5, sorted point degrees of S5 family, sorted pair-intersection histogram */
static int S5[2000]; static int nS5;
static void invariants(int g[5][10], char *out){
  gen_codewords(g); int A[11]={0}; nS5=0;
  for(int i=0;i<ncw;i++){int w=0,m=0; for(int j=0;j<10;j++) if(codewords[i][j]){w++;m|=1<<j;} A[w]++;
    if(w==5){int f=0; for(int t=0;t<nS5;t++) if(S5[t]==m){f=1;break;} if(!f) S5[nS5++]=m;}}
  int deg[10]={0}; for(int t=0;t<nS5;t++) for(int j=0;j<10;j++) if(S5[t]>>j&1) deg[j]++;
  /* sort deg */
  for(int i=0;i<10;i++)for(int j=i+1;j<10;j++) if(deg[j]<deg[i]){int x=deg[i];deg[i]=deg[j];deg[j]=x;}
  int hist[6]={0}; for(int s=0;s<nS5;s++)for(int t=s+1;t<nS5;t++) hist[__builtin_popcount(S5[s]&S5[t])]++;
  /* per-point profile: for each point, sorted multiset of intersection sizes of blocks through it -> skip; use triple counts */
  char *p=out; p+=sprintf(p,"A=");
  for(int w=0;w<=10;w++) p+=sprintf(p,"%d,",A[w]);
  p+=sprintf(p," S5=%d deg=",nS5); for(int j=0;j<10;j++) p+=sprintf(p,"%d,",deg[j]);
  p+=sprintf(p," ih="); for(int i=0;i<6;i++) p+=sprintf(p,"%d,",hist[i]);
}

/* ---------------- automorphism group ---------------- */
static int H[5][10]; /* parity check */
static void parity_check(int g[5][10]){
  /* RREF of g, then H. Generic: compute nullspace basis */
  int a[5][10]; memcpy(a,g,sizeof a); int piv[5]; int r=0;
  for(int c=0;c<10 && r<5;c++){int p=-1; for(int i=r;i<5;i++) if(a[i][c]){p=i;break;} if(p<0) continue;
    for(int j=0;j<10;j++){int t=a[r][j];a[r][j]=a[p][j];a[p][j]=t;}
    int iv=finv[a[r][c]]; for(int j=0;j<10;j++) a[r][j]=fmul[iv][a[r][j]];
    for(int i=0;i<5;i++) if(i!=r && a[i][c]){int f=a[i][c]; int nf=(Q==4)?f:(Q-f)%Q; for(int j=0;j<10;j++) a[i][j]=fadd[a[i][j]][fmul[nf][a[r][j]]];}
    piv[r++]=c;}
  if(r!=5){fprintf(stderr,"rank<5\n");exit(1);}
  int isp[10]={0}; for(int i=0;i<5;i++) isp[piv[i]]=1;
  int h=0; for(int c=0;c<10;c++) if(!isp[c]){
    for(int j=0;j<10;j++) H[h][j]=0; H[h][c]=1;
    for(int i=0;i<5;i++){int f=a[i][c]; H[h][piv[i]]=(Q==4)?f:(Q-f)%Q;}
    h++; }
}
static int perm[10]; static long long aut_total=0; static int nperm_aut=0; static int autperms[4000][10]; static int autD[4000];
static int s5set[1024];
static long long s5stab=0;
static void check_perm(void){
  s5stab++;
  /* pi(C): new_col[perm[j]] = old_col[j]. need D with (pi(G) D) H^T = 0 */
  int gp[5][10]; for(int i=0;i<5;i++)for(int j=0;j<10;j++) gp[i][perm[j]]=G[i][j];
  /* coefficient tensor: for each (i,l) equation sum_j gp[i][j]*H[l][j]*d_j = 0 */
  int co[25][10]; for(int i=0;i<5;i++)for(int l=0;l<5;l++)for(int j=0;j<10;j++) co[i*5+l][j]=fmul[gp[i][j]][H[l][j]];
  int tot=1; for(int j=0;j<10;j++) tot*= (Q-1);
  int cnt=0;
  for(int m=0;m<tot;m++){int d[10],t=m; for(int j=0;j<10;j++){d[j]=1+t%(Q-1);t/=(Q-1);}
    int ok=1; for(int e=0;e<25&&ok;e++){int s=0; for(int j=0;j<10;j++) s=fadd[s][fmul[co[e][j]][d[j]]]; if(s) ok=0;}
    if(ok) cnt++;}
  if(cnt){ memcpy(autperms[nperm_aut],perm,sizeof perm); autD[nperm_aut]=cnt; nperm_aut++; aut_total+=cnt; }
}
static int used[10];
static void perm_rec(int j){
  if(j==10){ check_perm(); return; }
  for(int v=0;v<10;v++) if(!used[v]){
    perm[j]=v; used[v]=1;
    /* prune: any S5 block entirely within 0..j must map into a block: checked at end only for blocks fully assigned */
    int ok=1;
    for(int t=0;t<nS5 && ok;t++){ int m=S5[t]; if((m>>(j+1))==0 && (m>>j&1)){ int im=0; for(int x=0;x<=j;x++) if(m>>x&1) im|=1<<perm[x]; if(!s5set[im]) ok=0; } }
    if(ok) perm_rec(j+1);
    used[v]=0; }
}

int main(int argc,char**argv){
  field_init();
  if(argc>=2 && !strcmp(argv[1],"count")){
    int part=atoi(argv[2]), nparts=atoi(argv[3]); sample_every=argc>4?atoi(argv[4]):0;
    char fn[256]; if(sample_every){ sprintf(fn,"samples_q%d_part%d.txt",Q,part); samplef=fopen(fn,"w"); }
    int tot=1; for(int i=0;i<5;i++) tot*=Q;
    for(int m=0;m<tot;m++){int v[5],t=m; for(int i=0;i<5;i++){v[i]=t%Q;t/=Q;} if(wt5(v)>=4){memcpy(cand[ncand].v,v,sizeof v);ncand++;}}
    /* split on row 0 candidates */
    combw[0][0]=0; for(int c=0;c<5;c++) comb[0][0][c]=0;
    int saved=ncand; row_t all[4096]; memcpy(all,cand,sizeof(row_t)*ncand);
    g_part=part; g_nparts=nparts;
    for(int ci=0;ci<saved;ci++){
      /* restrict row-0 choice */
      const int *v=all[ci].v; int ok=1; for(int c=0;c<5;c++) if(v[c]>1) ok=0; if(!ok) continue;
      for(int c=0;c<5;c++) P[0][c]=v[c];
      for(int x=0;x<Q;x++){ for(int c=0;c<5;c++) comb[1][x][c]=fmul[x][v[c]]; combw[1][x]=(x!=0);}
      rec(1);
    }
    printf("q=%d part=%d/%d candidates=%d leaves=%llu weighted=%.0Lf\n",Q,part,nparts,ncand,leaves,total_weighted);
    if(samplef) fclose(samplef);
    return 0;
  }
  if(argc>=3 && !strcmp(argv[1],"inv")){
    /* print invariants of each line */
    FILE*f=fopen(argv[2],"r"); char line[256]; char out[512];
    while(fgets(line,sizeof line,f)){ if(strlen(line)<50) continue; for(int i=0;i<5;i++)for(int j=0;j<10;j++) G[i][j]=line[i*10+j]-'0';
      invariants(G,out); printf("%s\n",out);} return 0; }
  if(argc>=3 && !strcmp(argv[1],"aut")){
    FILE*f=fopen(argv[2],"r"); char line[256]; char out[512];
    while(fgets(line,sizeof line,f)){ if(strlen(line)<50) continue; for(int i=0;i<5;i++)for(int j=0;j<10;j++) G[i][j]=line[i*10+j]-'0';
      invariants(G,out); /* also verify dim and d */
      int rk=rank_mat(G,5,10); int d=10; for(int i=1;i<ncw;i++){int w=0; for(int j=0;j<10;j++) w+=codewords[i][j]!=0; if(w<d)d=w;}
      parity_check(G); int dd=10; { int Hc[5][10]; memcpy(Hc,H,sizeof H); gen_codewords(Hc); for(int i=1;i<ncw;i++){int w=0; for(int j=0;j<10;j++) w+=codewords[i][j]!=0; if(w<dd)dd=w;} invariants(G,out);}
      memset(s5set,0,sizeof s5set); for(int t=0;t<nS5;t++) s5set[S5[t]]=1;
      nperm_aut=0; aut_total=0; s5stab=0; memset(used,0,sizeof used); perm_rec(0);
      printf("CODE %.*s\n",50,line);
      printf(" rank=%d d=%d dperp=%d %s\n",rk,d,dd,out);
      printf(" |MAut|=%lld  |A_perm|=%d  |Stab_S10(S5 family)|=%lld\n",aut_total,nperm_aut,s5stab);
      for(int p=0;p<nperm_aut;p++){printf(" PERM"); for(int j=0;j<10;j++) printf(" %d",autperms[p][j]); printf("  nD=%d\n",autD[p]);}
    }
    return 0; }
  fprintf(stderr,"usage\n"); return 1;
}
