/* Independent pair-orbit enumeration + exhaustive C3 search (audit code, written from scratch).
 * cc -O2 -DQ=4 pairs.c -o pairs4
 * usage: pairs4 REPFILE a b part nparts [altpivot]
 *   REPFILE: output of "classify aut" (lines "CODE <50 digits>", " PERM p0..p9 nD=..").
 * For classes a<=b: C1 = M_a, C2 = sigma(M_b) (new_col[sigma(j)] = old_col[j]); enumerate
 * cosets sigma*A_b that are mutually intersecting (MI), merge them into orbits under the left
 * action of A_a (and sigma <-> sigma^{-1} when a == b), and for each orbit representative search
 * exhaustively for a 5-dim C3 with det(G1 diag(w) G2^T) != 0 for all nonzero w in C3.
 * Search: P0 = support of a weight-5 codeword of C1 (or of C2 if altpivot) is an information set
 * of any valid C3, so C3 = rowspace [I | T] on (P0, F0); find all T with (x, xT) in I for all x != 0.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#ifndef Q
#define Q 4
#endif
#if Q==4
#define Q5 1024
#define Q10 1048576
#else
#define Q5 243
#define Q10 59049
#endif

static int fadd[Q][Q], fmul[Q][Q], finv[Q], fneg[Q];
static void field_init(void){
  for(int a=0;a<Q;a++)for(int b=0;b<Q;b++){
    if(Q==4){ fadd[a][b]=a^b; int a0=a&1,a1=a>>1,b0=b&1,b1=b>>1;
      int c0=(a0&b0)^(a1&b1), c1=(a0&b1)^(a1&b0)^(a1&b1); fmul[a][b]=c0|(c1<<1);}
    else { fadd[a][b]=(a+b)%Q; fmul[a][b]=(a*b)%Q; } }
  for(int a=1;a<Q;a++)for(int b=1;b<Q;b++) if(fmul[a][b]==1) finv[a]=b;
  for(int a=0;a<Q;a++)for(int b=0;b<Q;b++) if(fadd[a][b]==0) fneg[a]=b;
}
/* 5-digit vectors */
static uint16_t vadd_t[Q==4?1:Q5][Q==4?1:Q5];
static uint16_t vmul[Q][Q5];
static inline int vadd(int u,int v){
#if Q==4
  return u^v;
#else
  return vadd_t[u][v];
#endif
}
static void vec_init(void){
  for(int c=0;c<Q;c++) for(int v=0;v<Q5;v++){int r=0,p=1,t=v; for(int i=0;i<5;i++){r+=fmul[c][t%Q]*p; t/=Q; p*=Q;} vmul[c][v]=r;}
#if Q!=4
  for(int u=0;u<Q5;u++)for(int v=0;v<Q5;v++){int r=0,p=1,a=u,b=v; for(int i=0;i<5;i++){r+=fadd[a%Q][b%Q]*p;a/=Q;b/=Q;p*=Q;} vadd_t[u][v]=r;}
#endif
}

/* ---------- classes ---------- */
typedef struct { int G[5][10]; int nperm; int perms[800][10]; int S5[64]; int nS5; } cls_t;
static cls_t cls[8]; static int ncls=0;
static void load(const char*fn){
  FILE*f=fopen(fn,"r"); if(!f){perror(fn);exit(1);} char line[512];
  while(fgets(line,sizeof line,f)){
    if(!strncmp(line,"CODE ",5)){ cls_t*c=&cls[ncls++]; c->nperm=0; for(int i=0;i<5;i++)for(int j=0;j<10;j++) c->G[i][j]=line[5+i*10+j]-'0'; }
    else if(!strncmp(line," PERM",5)){ cls_t*c=&cls[ncls-1]; char*p=line+5; for(int j=0;j<10;j++) c->perms[c->nperm][j]=(int)strtol(p,&p,10); c->nperm++; }
  }
  fclose(f);
}
static void codeword(int G[5][10], int m, int *w){ int a[5],t=m; for(int i=0;i<5;i++){a[i]=t%Q;t/=Q;}
  for(int j=0;j<10;j++){int s=0; for(int i=0;i<5;i++) s=fadd[s][fmul[a[i]][G[i][j]]]; w[j]=s;} }
static void compute_S5(cls_t*c){ c->nS5=0; for(int m=1;m<Q5;m++){int w[10]; codeword(c->G,m,w); int wt=0,mk=0; for(int j=0;j<10;j++) if(w[j]){wt++;mk|=1<<j;}
  if(wt==5){int f=0; for(int t=0;t<c->nS5;t++) if(c->S5[t]==mk) f=1; if(!f) c->S5[c->nS5++]=mk;}} }

/* ---------- determinant ---------- */
static int det5(int m[5][5]){
  int a[5][5]; memcpy(a,m,sizeof a); int d=1;
  for(int c=0;c<5;c++){ int p=-1; for(int r=c;r<5;r++) if(a[r][c]){p=r;break;} if(p<0) return 0;
    if(p!=c){ for(int j=0;j<5;j++){int t=a[c][j];a[c][j]=a[p][j];a[p][j]=t;} d=fneg[d]; }
    d=fmul[d][a[c][c]]; int iv=finv[a[c][c]];
    for(int r=c+1;r<5;r++) if(a[r][c]){ int f=fneg[fmul[a[r][c]][iv]]; for(int j=c;j<5;j++) a[r][j]=fadd[a[r][j]][fmul[f][a[c][j]]]; } }
  return d;
}

/* ---------- invertibility table and search ---------- */
static uint8_t Etab[Q10]; static uint64_t invbits[(Q10+63)/64];
static int powQ[11];
static inline int isinv(int x,int y){ int idx=x+Q5*y; return (invbits[idx>>6]>>(idx&63))&1; }

static long long nodes; static long long nsol; static int sols_saved; static int solT[16][5];
static int dom[6][5][Q5]; static int domn[6][5];
static int cx[6][Q5], cy[6][Q5]; /* combos at level */
static int tval[5];
static FILE*solf; static char curlabel[256];
static void search(int lvl, int assigned){
  nodes++;
  if(assigned==31){ nsol++; if(solf){ fprintf(solf,"%s T=",curlabel); for(int i=0;i<5;i++) fprintf(solf,"%d%s",tval[i],i<4?",":"\n"); } return; }
  int ncomb=powQ[lvl];
  /* pick unassigned row with smallest domain */
  int best=-1; for(int j=0;j<5;j++) if(!(assigned>>j&1)){ if(domn[lvl][j]==0) return; if(best<0||domn[lvl][j]<domn[lvl][best]) best=j; }
  int k=best; int ek=powQ[k];
  for(int ii=0;ii<domn[lvl][k];ii++){
    int tk=dom[lvl][k][ii]; tval[k]=tk;
    /* new combos: (cx + c e_k, cy + c tk), c != 0 */
    int nn=0; static int nx[6][Q5],ny[6][Q5];
    for(int i=0;i<ncomb;i++) for(int c=1;c<Q;c++){ nx[lvl][nn]=vadd(cx[lvl][i],vmul[c][ek]); ny[lvl][nn]=vadd(cy[lvl][i],vmul[c][tk]); nn++; }
    int ok=1;
    for(int j=0;j<5 && ok;j++){ if((assigned>>j&1)||j==k) continue; int ej=powQ[j]; int cnt=0;
      for(int s=0;s<domn[lvl][j];s++){ int sv=dom[lvl][j][s]; int good=1;
        for(int i=0;i<nn;i++){ if(!isinv(vadd(nx[lvl][i],ej), vadd(ny[lvl][i],sv))){good=0;break;} }
        if(good) dom[lvl+1][j][cnt++]=sv; }
      domn[lvl+1][j]=cnt; if(!cnt) ok=0; }
    if(!ok) continue;
    /* combos for next level = old combos + new combos */
    for(int i=0;i<ncomb;i++){cx[lvl+1][i]=cx[lvl][i]; cy[lvl+1][i]=cy[lvl][i];}
    for(int i=0;i<nn;i++){cx[lvl+1][ncomb+i]=nx[lvl][i]; cy[lvl+1][ncomb+i]=ny[lvl][i];}
    search(lvl+1, assigned|(1<<k));
  }
}

static long long Iproj; static int selftest_fail=0;
/* G1,G2 given; pivot from codeword support mask p0 (5 coords) */
static long long run_pair(int G1[5][10], int G2[5][10], int p0mask, int dotest){
  int ord[10],n=0; for(int j=0;j<10;j++) if(p0mask>>j&1) ord[n++]=j; for(int j=0;j<10;j++) if(!(p0mask>>j&1)) ord[n++]=j;
  int A[5][10],B[5][10]; for(int i=0;i<5;i++)for(int j=0;j<10;j++){A[i][j]=G1[i][ord[j]];B[i][j]=G2[i][ord[j]];}
  memset(Etab,0,sizeof Etab);
  for(int S=0;S<1024;S++) if(__builtin_popcount(S)==5){ int ma[5][5],mb[5][5],c=0;
    for(int j=0;j<10;j++) if(S>>j&1){ for(int i=0;i<5;i++){ma[i][c]=A[i][j];mb[i][c]=B[i][j];} c++; }
    int idx=0; for(int j=0;j<10;j++) if(S>>j&1) idx+=powQ[j];
    Etab[idx]=fmul[det5(ma)][det5(mb)]; }
  for(int v=0;v<10;v++){ int pv=powQ[v];
    for(int idx=0;idx<Q10;idx++){ if((idx/pv)%Q) continue; int c0=Etab[idx], c1=Etab[idx+pv];
      for(int d=0;d<Q;d++) Etab[idx+d*pv]=fadd[c0][fmul[d][c1]]; } }
  memset(invbits,0,sizeof invbits); long long cnt=0;
  for(int idx=0;idx<Q10;idx++) if(Etab[idx]){ invbits[idx>>6]|=1ULL<<(idx&63); cnt++; }
  Iproj=cnt/(Q-1);
  if(dotest){ /* compare with direct determinant on pseudo-random w */
    uint64_t s=0x9E3779B97F4A7C15ULL^(uint64_t)p0mask;
    for(int t=0;t<dotest;t++){ s^=s<<13; s^=s>>7; s^=s<<17; int idx=(int)(s%Q10); int w[10],tt=idx; for(int j=0;j<10;j++){w[j]=tt%Q;tt/=Q;}
      int M[5][5]; for(int i=0;i<5;i++)for(int l=0;l<5;l++){int z=0; for(int j=0;j<10;j++) z=fadd[z][fmul[fmul[A[i][j]][w[j]]][B[l][j]]]; M[i][l]=z;}
      if(det5(M)!=Etab[idx]) selftest_fail++; } }
  /* domains */
  nodes=0; nsol=0;
  for(int j=0;j<5;j++){ int c=0; for(int t=0;t<Q5;t++) if(isinv(powQ[j],t)) dom[0][j][c++]=t; domn[0][j]=c; }
  cx[0][0]=0; cy[0][0]=0;
  search(0,0);
  return nsol;
}

/* ---------- pair orbits ---------- */
typedef struct { uint64_t key; int rep; } hent;
static uint64_t pack(const int*p){ uint64_t k=0; for(int j=0;j<10;j++) k=k*16+p[j]; return k; }
#define HSZ (1<<22)
static uint64_t hkey[HSZ]; static int hval[HSZ];
static int hget(uint64_t k){ uint64_t h=(k*0x9E3779B97F4A7C15ULL)>>42; while(hval[h]){ if(hkey[h]==k) return hval[h]-1; h=(h+1)&(HSZ-1);} return -1; }
static void hput(uint64_t k,int v){ uint64_t h=(k*0x9E3779B97F4A7C15ULL)>>42; while(hval[h]){ if(hkey[h]==k) return; h=(h+1)&(HSZ-1);} hkey[h]=k; hval[h]=v+1; }
static int *uf; static int find(int x){ while(uf[x]!=x){uf[x]=uf[uf[x]];x=uf[x];} return x; }
static void unite(int a,int b){a=find(a);b=find(b); if(a!=b){ if(a<b) uf[b]=a; else uf[a]=b; }}

static int coset_key_mode; /* 0 = min over tau in A_b of sigma*tau ; 1 = S5-family image (252-bit, hashed to 64) */
static cls_t *CA,*CB; static int s5a_set[1024];
static int idx5[1024];
static uint64_t coset_key(const int*sg){
  if(coset_key_mode==0){ uint64_t best=~0ULL; for(int t=0;t<CB->nperm;t++){ int p[10]; for(int j=0;j<10;j++) p[j]=sg[CB->perms[t][j]]; uint64_t k=pack(p); if(k<best) best=k; } return best; }
  else { uint64_t w[4]={0,0,0,0}; for(int t=0;t<CB->nS5;t++){ int m=CB->S5[t],im=0; for(int j=0;j<10;j++) if(m>>j&1) im|=1<<sg[j]; int id=idx5[im]; w[id>>6]|=1ULL<<(id&63); }
    uint64_t h=1469598103934665603ULL; for(int i=0;i<4;i++){ h^=w[i]; h*=1099511628211ULL; h^=h>>29; } return h; }
}
static int nextperm(int*a,int n){ int i=n-2; while(i>=0&&a[i]>a[i+1]) i--; if(i<0) return 0; int j=n-1; while(a[j]<a[i]) j--; int t=a[i];a[i]=a[j];a[j]=t; for(int l=i+1,r=n-1;l<r;l++,r--){t=a[l];a[l]=a[r];a[r]=t;} return 1; }

int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage\n");return 1;}
  field_init(); vec_init(); powQ[0]=1; for(int i=1;i<=10;i++) powQ[i]=powQ[i-1]*Q;
  { int c=0; for(int m=0;m<1024;m++) if(__builtin_popcount(m)==5) idx5[m]=c++; }
  if(!strcmp(argv[1],"plant")){ /* planted-subspace test of the search routine: random invertibility table of density ~p/100
       plus a planted graph {(x, xT0)}; the search must find T0 (and every reported T must satisfy the table). */
    int trials=atoi(argv[2]), pct=atoi(argv[3]); uint64_t s=0x1234567ULL+trials; int found=0, valid=1; long long totsol=0;
    for(int tr=0;tr<trials;tr++){
      memset(invbits,0,sizeof invbits);
      for(int idx=0;idx<Q10;idx++){ s^=s<<13; s^=s>>7; s^=s<<17; if((int)(s%100)<pct) invbits[idx>>6]|=1ULL<<(idx&63); }
      int T0[5]; for(int i=0;i<5;i++){ s^=s<<13; s^=s>>7; s^=s<<17; T0[i]=(int)(s%Q5);} 
      for(int x=1;x<Q5;x++){ int y=0,t=x; for(int i=0;i<5;i++){ y=vadd(y,vmul[t%Q][T0[i]]); t/=Q; } int idx=x+Q5*y; invbits[idx>>6]|=1ULL<<(idx&63); }
      solf=fopen("plant_sols.tmp","w"); strcpy(curlabel,"plant");
      nodes=0; nsol=0; for(int j=0;j<5;j++){ int c=0; for(int t=0;t<Q5;t++) if(isinv(powQ[j],t)) dom[0][j][c++]=t; domn[0][j]=c; }
      cx[0][0]=0; cy[0][0]=0; search(0,0); fclose(solf); totsol+=nsol;
      FILE*f=fopen("plant_sols.tmp","r"); char line[256]; int hit=0;
      while(fgets(line,sizeof line,f)){ int T[5]; sscanf(line,"plant T=%d,%d,%d,%d,%d",&T[0],&T[1],&T[2],&T[3],&T[4]);
        int eq=1; for(int i=0;i<5;i++) if(T[i]!=T0[i]) eq=0; if(eq) hit=1;
        for(int x=1;x<Q5;x++){ int y=0,t=x; for(int i=0;i<5;i++){ y=vadd(y,vmul[t%Q][T[i]]); t/=Q; } if(!isinv(x,y)) valid=0; } }
      fclose(f); found+=hit; }
    printf("plant test q=%d trials=%d density=%d%%: planted found %d/%d, all reported solutions valid=%d, total solutions=%lld\n",Q,trials,pct,found,trials,valid,totsol);
    return 0; }
  load(argv[1]); int a=atoi(argv[2]), b=atoi(argv[3]), part=atoi(argv[4]), nparts=atoi(argv[5]); int altpivot=argc>6?atoi(argv[6]):0;
  char sfn[256]; sprintf(sfn,"sol_q%d_%d_%d_p%d_alt%d.txt",Q,a,b,part,altpivot); solf=fopen(sfn,"w");
  for(int i=0;i<ncls;i++) compute_S5(&cls[i]);
  CA=&cls[a]; CB=&cls[b]; for(int t=0;t<CA->nS5;t++) s5a_set[CA->S5[t]]=1;
  coset_key_mode = (CB->nperm>64)?1:0;
  /* enumerate MI cosets */
  int *reps=malloc(sizeof(int)*10*1000000); int ncos=0; long long nmi_sigma=0;
  int sg[10]; for(int j=0;j<10;j++) sg[j]=j;
  do{
    int mi=1; for(int t=0;t<CB->nS5;t++){ int m=CB->S5[t],im=0; for(int j=0;j<10;j++) if(m>>j&1) im|=1<<sg[j]; if(s5a_set[im^1023]){mi=0;break;} }
    if(!mi) continue; nmi_sigma++;
    uint64_t k=coset_key(sg); if(hget(k)<0){ hput(k,ncos); memcpy(reps+10*ncos,sg,sizeof sg); ncos++; }
  }while(nextperm(sg,10));
  uf=malloc(sizeof(int)*ncos); for(int i=0;i<ncos;i++) uf[i]=i;
  for(int i=0;i<ncos;i++){ int*s=reps+10*i;
    for(int g=0;g<CA->nperm;g++){ int p[10]; for(int j=0;j<10;j++) p[j]=CA->perms[g][s[j]]; int o=hget(coset_key(p)); if(o<0){fprintf(stderr,"left action left MI set!\n");return 2;} unite(i,o); } }
  int nmon=0; for(int i=0;i<ncos;i++) if(find(i)==i) nmon++;
  if(a==b){ for(int i=0;i<ncos;i++){ int*s=reps+10*i; int p[10]; for(int j=0;j<10;j++) p[s[j]]=j; int o=hget(coset_key(p)); if(o<0){fprintf(stderr,"inverse not MI!\n");return 2;} unite(i,o);} }
  int *osz=calloc(ncos,sizeof(int)); int norb=0; for(int i=0;i<ncos;i++){ osz[find(i)]++; } for(int i=0;i<ncos;i++) if(find(i)==i) norb++;
  printf("q=%d pair(%d,%d) |A_a|=%d |A_b|=%d keymode=%d MI_sigma=%lld MI_cosets=%d (=MI_sigma/|A_b|: %s) mon_orbits=%d orbits_used=%d\n",
     Q,a,b,CA->nperm,CB->nperm,coset_key_mode,nmi_sigma,ncos, (nmi_sigma==(long long)ncos*CB->nperm)?"ok":"MISMATCH",nmon,norb);
  fflush(stdout);
  /* weight-5 codeword support for pivot */
  int p0a=CA->S5[0];
  long long totsol=0, done=0, minI=1LL<<60, maxI=0, sumI=0, totnodes=0; int r=0;
  for(int i=0;i<ncos;i++) if(find(i)==i){ if((r++)%nparts!=part) continue;
    int *s=reps+10*i; int G2[5][10]; for(int ii=0;ii<5;ii++)for(int j=0;j<10;j++) G2[ii][s[j]]=CB->G[ii][j];
    int p0=p0a; if(altpivot){ /* support of a weight-5 codeword of C2 = sigma(S5_b[last]) */ int m=CB->S5[CB->nS5-1],im=0; for(int j=0;j<10;j++) if(m>>j&1) im|=1<<s[j]; p0=im; }
    sprintf(curlabel,"%d %d sigma=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d",a,b,s[0],s[1],s[2],s[3],s[4],s[5],s[6],s[7],s[8],s[9]);
    long long ns=run_pair(CA->G,G2,p0,(done<3)?2000:0);
    totsol+=ns; done++; totnodes+=nodes; if(Iproj<minI)minI=Iproj; if(Iproj>maxI)maxI=Iproj; sumI+=Iproj;
    if(ns) { printf("SOL pair %s orbsize=%d Iproj=%lld nsol=%lld\n",curlabel,osz[i],Iproj,ns); fflush(stdout);}
  }
  printf("DONE q=%d pair(%d,%d) part %d/%d orbits_searched=%lld total_solutions=%lld minI=%lld maxI=%lld sumI=%lld nodes=%lld selftest_fail=%d\n",Q,a,b,part,nparts,done,totsol,minI,maxI,sumI,totnodes,selftest_fail);
  fclose(solf);
  return 0;
}
