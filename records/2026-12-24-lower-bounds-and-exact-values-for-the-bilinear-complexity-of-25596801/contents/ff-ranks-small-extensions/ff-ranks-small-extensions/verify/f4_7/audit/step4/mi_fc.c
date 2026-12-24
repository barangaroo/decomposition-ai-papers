/* Step-4 independent exact search for 2-mode mutually-intersecting (MI) permutations.
 * Setting: codes C_a, C_b of length n, dimension k, minimum distance d = k, n <= 2d+1.
 * LEMMA (see VERDICT.md): C_a and pi(C_b) are NOT MI  <=>  there is a k-set U of C_b-coordinates with
 *     (U in S_d(C_b) and pi(U) in NI(C_a))  or  (U in NI(C_b) and pi(U) in S_d(C_a)),
 * where S_d = supports of minimum-weight words, NI = k-sets whose generator columns are dependent.
 * pi maps C_b-coordinate j to position pi[j] (column j of G_b becomes column pi[j]).
 * Modes:
 *   mi   tables a b nparts part out : enumerate all MI pi with left symmetry breaking by G_a
 *        (G_a = permutation group preserving S_d(C_a) and NI(C_a), computed here by mode aut logic)
 *   aut  tables a out               : enumerate the automorphism group of (S_d, NI) of code a
 *   nosym tables a b nparts part out: same as mi but without any symmetry breaking (for cross-check)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 16
#define MAXC 8
static int NCODE, n, k;
static int nS[MAXC], nNI[MAXC];
static int *Sm[MAXC], *NIm[MAXC];
static unsigned char *fa;          /* codomain flags: bit0 S_a, bit1 NI_a */
static int nrel; static int relmask[8192], reltype[8192], relel[8192][MAXN], relsz[8192];
static int order[MAXN], pos_start[MAXN+1], posof[MAXN];
static int nfc; static int fcpos_start[MAXN+1]; static int fcidx[8192], fclast[8192], fcpart[8192][MAXN], fcpsz[8192]; /* relevant sets grouped by depth at which they complete */
static int pi_[MAXN], used; static int allowed[MAXN+1][MAXN];
static int mode_aut;               /* predicate: aut (type equality) vs MI (forbidden pairs) */
static long long nodes = 0, nsol = 0;
static FILE *fout;
/* symmetry breaking group on codomain */
static int ng; static int (*grp)[MAXN];
static int symbreak;
static int nparts, part; static long long branch_ctr;

static void load(const char *fn){
  FILE *f=fopen(fn,"r"); if(!f){perror(fn);exit(1);}
  if(fscanf(f,"%d %d %d",&NCODE,&n,&k)!=3) exit(2);
  for(int c=0;c<NCODE;c++){
    if(fscanf(f,"%d %d",&nS[c],&nNI[c])!=2) exit(3);
    Sm[c]=malloc(sizeof(int)*nS[c]); NIm[c]=malloc(sizeof(int)*nNI[c]);
    for(int i=0;i<nS[c];i++) if(fscanf(f,"%d",&Sm[c][i])!=1) exit(4);
    for(int i=0;i<nNI[c];i++) if(fscanf(f,"%d",&NIm[c][i])!=1) exit(4);
  }
  fclose(f);
}
static void setup(int a, int b){
  fa=calloc(1<<n,1);
  for(int i=0;i<nS[a];i++) fa[Sm[a][i]]|=1;
  for(int i=0;i<nNI[a];i++) fa[NIm[a][i]]|=2;
  unsigned char *fb=calloc(1<<n,1);
  for(int i=0;i<nS[b];i++) fb[Sm[b][i]]|=1;
  for(int i=0;i<nNI[b];i++) fb[NIm[b][i]]|=2;
  int tmpm[8192], tmpt[8192], nt=0;
  for(int m=0;m<(1<<n);m++) if(fb[m]){ tmpm[nt]=m; tmpt[nt]=fb[m]; nt++; }
  /* greedy order: maximise number of relevant sets completed */
  int asg=0;
  for(int p=0;p<n;p++){
    int best=-1,bc=-1;
    for(int x=0;x<n;x++) if(!(asg>>x&1)){
      int na=asg|1<<x,c=0;
      for(int i=0;i<nt;i++) if((tmpm[i]&na)==tmpm[i]) c++;
      if(c>bc){bc=c;best=x;}
    }
    order[p]=best; asg|=1<<best;
  }
  nrel=0; asg=0;
  for(int p=0;p<n;p++){
    pos_start[p]=nrel; int prev=asg; asg|=1<<order[p];
    for(int i=0;i<nt;i++) if((tmpm[i]&asg)==tmpm[i] && (tmpm[i]&prev)!=tmpm[i]){
      relmask[nrel]=tmpm[i]; reltype[nrel]=tmpt[i]; relsz[nrel]=0;
      for(int j=0;j<n;j++) if(tmpm[i]>>j&1) relel[nrel][relsz[nrel]++]=j;
      nrel++;
    }
  }
  pos_start[n]=nrel;
  for(int p=0;p<n;p++) posof[order[p]]=p;
  /* forward-check lists: set U with last element y (in order) and second-to-last at position p */
  nfc=0;
  for(int p=0;p<n;p++){
    fcpos_start[p]=nfc;
    for(int i=0;i<nrel;i++){
      int lastp=-1,secp=-1;
      for(int t=0;t<relsz[i];t++){int q=posof[relel[i][t]]; if(q>lastp){secp=lastp;lastp=q;} else if(q>secp) secp=q;}
      if(secp==p){ fcidx[nfc]=i; fclast[nfc]=order[lastp]; fcpsz[nfc]=0;
        for(int t=0;t<relsz[i];t++) if(relel[i][t]!=order[lastp]) fcpart[nfc][fcpsz[nfc]++]=relel[i][t];
        nfc++; }
    }
  }
  fcpos_start[n]=nfc;
  free(fb);
}
static inline int ok_at(int p){
  for(int i=pos_start[p];i<pos_start[p+1];i++){
    int img=0; for(int t=0;t<relsz[i];t++) img|=1<<pi_[relel[i][t]];
    int fl=fa[img], ty=reltype[i];
    if(mode_aut){ if(fl!=ty) return 0; }
    else if(((ty&1)&&(fl&2)) || ((ty&2)&&(fl&1))) return 0;
  }
  return 1;
}
/* stab: indices of group elements fixing all values assigned so far */
static void rec(int p, int *stab, int nst);
static void initallowed(void){ for(int j=0;j<n;j++) allowed[0][j]=(1<<n)-1; }
static void rec(int p, int *stab, int nst){
  nodes++;
  if(p==n){
    nsol++;
    for(int j=0;j<n;j++) fprintf(fout,"%d%c",pi_[j],j==n-1?'\n':' ');
    return;
  }
  int x=order[p];
  int nstab[256];
  for(int v=0;v<n;v++){
    if(used>>v&1) continue;
    if(symbreak && nst>1){ /* v must be the minimum of its orbit under current stabilizer */
      int okm=1; for(int s=0;s<nst;s++) if(grp[stab[s]][v]<v){okm=0;break;}
      if(!okm) continue;
    }
    if(p==2){ /* work splitting across processes */
      if((branch_ctr++ % nparts)!=part) continue;
    }
    if(!(allowed[p][x]>>v&1)) continue;
    pi_[x]=v; used|=1<<v;
    /* forward checking */
    int ok=ok_at(p);
    if(ok){
      memcpy(allowed[p+1],allowed[p],sizeof(int)*n);
      for(int f=fcpos_start[p];f<fcpos_start[p+1]&&ok;f++){
        int img=0; for(int t=0;t<fcpsz[f];t++) img|=1<<pi_[fcpart[f][t]];
        int ty=reltype[fcidx[f]], y=fclast[f], al=allowed[p+1][y]&~used;
        for(int w=0;w<n;w++) if(al>>w&1){
          int fl=fa[img|1<<w]; int bad = mode_aut ? (fl!=ty) : (((ty&1)&&(fl&2))||((ty&2)&&(fl&1)));
          if(bad) allowed[p+1][y]&=~(1<<w);
        }
        if(!(allowed[p+1][y]&~used)) ok=0;
      }
    }
    if(ok){
      int nn=0;
      if(symbreak) for(int s=0;s<nst;s++) if(grp[stab[s]][v]==v) nstab[nn++]=stab[s];
      rec(p+1,nstab,nn);
    }
    used&=~(1<<v);
  }
}
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 1;}
  load(argv[2]);
  if(!strcmp(argv[1],"aut")){
    int a=atoi(argv[3]); setup(a,a); mode_aut=1; symbreak=0; nparts=1; part=0;
    fout=fopen(argv[4],"w"); int st[1]={0}; initallowed(); rec(0,st,0); fclose(fout);
    printf("aut code %d: |G|=%lld nodes=%lld\n",a,nsol,nodes); return 0;
  }
  int a=atoi(argv[3]), b=atoi(argv[4]); nparts=atoi(argv[5]); part=atoi(argv[6]);
  setup(a,b); mode_aut=0;
  symbreak=!strcmp(argv[1],"mi");
  int st[256], nst=0;
  if(symbreak){ /* read group of code a from file argv[8] */
    FILE *g=fopen(argv[8],"r"); grp=malloc(sizeof(int[MAXN])*256); ng=0;
    while(ng<256){ int ok=1; for(int j=0;j<n;j++) if(fscanf(g,"%d",&grp[ng][j])!=1){ok=0;break;} if(!ok)break; ng++; }
    fclose(g); for(int i=0;i<ng;i++) st[nst++]=i;
  }
  fout=fopen(argv[7],"w");
  initallowed(); rec(0,st,nst); fclose(fout);
  printf("pair (%d,%d) part %d/%d symbreak=%d |G_a|=%d: found=%lld nodes=%lld nrel=%d\n",a,b,part,nparts,symbreak,ng,nsol,nodes,nrel);
  return 0;
}
