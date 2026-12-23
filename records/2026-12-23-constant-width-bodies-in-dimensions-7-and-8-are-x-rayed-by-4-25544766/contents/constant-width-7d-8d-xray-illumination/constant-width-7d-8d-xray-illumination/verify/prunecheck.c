/* prunecheck.c -- exact audit of program B's pruning rule (used by stress.py).
 * It compiles refbb.c's own box test `killed` (by including the source), applies it to random dyadic
 * boxes, and for every box the test discards checks exact integer points of that box -- all 2^{d-1}
 * vertices and R random interior points -- for being holes:  q <x,z_l>^2 <= p |z_l|^2 |x|^2 for every line.
 * A hole point inside a discarded box means the pruning rule is unsound for that box.  Sound code must
 * report unsound=0; a code mutation that weakens the rule (e.g. dropping the box radius in the linear
 * bound) must be caught.  Exact __int128 arithmetic for the point checks.
 * usage: prunecheck LINES p q SC nboxes seed [levmin levmax]   (no extra vectors, no chamber) */
#define main refbb_main
#include "refbb.c"
#undef main
static unsigned long long rs_;
static unsigned long long rnd(void){ rs_^=rs_<<13; rs_^=rs_>>7; rs_^=rs_<<17; return rs_; }
static int is_hole(const i64 *x){
  i128 n2=0; for(int j=0;j<d;j++) n2+=(i128)x[j]*x[j];
  for(int t=0;t<k;t++){ i128 ip=0; for(int j=0;j<d;j++) ip+=(i128)V[t][j]*x[j];
    if((i128)Q_*ip*ip > (i128)P_*NV[t]*n2) return 0; }
  return 1;
}
int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage\n"); return 2; }
  FILE*F=fopen(argv[1],"r"); if(!F||fscanf(F,"%d %d",&d,&k)!=2) return 2;
  for(int t=0;t<k;t++){ NV[t]=0; for(int j=0;j<d;j++){ if(fscanf(F,"%lld",&V[t][j])!=1) return 2; NV[t]+=(i128)V[t][j]*V[t][j]; } }
  fclose(F); nv=k;
  P_=atoll(argv[2]); Q_=atoll(argv[3]); SC=atoi(argv[4]); long nb=atol(argv[5]); rs_=0x2545F4914F6CDD1DULL^(unsigned long long)atoll(argv[6]);
  int lmin=argc>7?atoi(argv[7]):2, lmax=argc>8?atoi(argv[8]):7;
  sqs=sqrt((double)P_/(double)Q_);
  for(int t=0;t<nv;t++){ double n=sqrt((double)NV[t]); for(int j=0;j<d;j++) U[t][j]=(double)V[t][j]/n; }
  long pruned=0, unsound=0, pts=0;
  for(long it=0; it<nb; it++){
    int f=(int)(rnd()%d); bx b;
    for(int j=0;j<d-1;j++){ int l=lmin+(int)(rnd()%(lmax-lmin+1)); b.lev[j]=l; i64 h=(i64)1<<(SC-l); i64 idx=(i64)(rnd()%((unsigned long long)1<<l)); idx=idx*2+1; b.c[j]=-((i64)1<<SC)+idx*h; }
    double me;
    if(!killed(f,&b,&me)) continue;
    pruned++;
    int bad=0;
    for(long m=0;m<(1L<<(d-1))+32 && !bad;m++){
      i64 y[MD], x[MD];
      for(int j=0;j<d-1;j++){ i64 h=(i64)1<<(SC-b.lev[j]);
        if(m<(1L<<(d-1))) y[j]=b.c[j]+(((m>>j)&1)?h:-h);
        else y[j]=b.c[j]-h+(i64)(rnd()%(unsigned long long)(2*h+1)); }
      coords(f,y,x); pts++;
      if(is_hole(x)) bad=1;
    }
    if(bad) unsound++;
  }
  printf("boxes=%ld pruned=%ld points=%ld unsound=%ld\n", nb, pruned, pts, unsound);
  return 0;
}
