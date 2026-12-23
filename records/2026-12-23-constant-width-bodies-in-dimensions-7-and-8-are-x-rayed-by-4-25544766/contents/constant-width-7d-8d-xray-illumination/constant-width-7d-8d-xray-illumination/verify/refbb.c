/* refbb.c -- exact-integer branch and bound (a separately written program) for
 *   P(s) = sigma~{u in S^{d-1} : max_l |<u,z_l>|/|z_l| <= sqrt(s)},  s = p/q rational.
 * Charts: faces x_f = +1 of the cube, y in [-1,1]^{d-1}, dyadic boxes at scale 2^SC (exact int64).
 * A box is discarded iff an exact integer test shows every x in it has  q<x,v>^2 > p*N(v)*|x|^2
 * for one vector v, where either v = z_l (N = |z_l|^2), or v = W/D a vector of Z = conv(+-z_l/|z_l|)
 * (N = D^2; then |<u,W/D>| <= max_l|<u,z_l>|/|z_l| because Z is symmetric).
 *   test A (linear): <x,v> in [m-r, m+r] over the box, sign-definite, q(|m|-r)^2 > p N max|x|^2.
 *   test B (vertices): <x,v> has one sign on the box and q<x,v>^2 > p N |x|^2 at all 2^{d-1} vertices;
 *     the set {x : <x,v> > sqrt(p/q) sqrt(N) |x|} is a convex cone, so it then contains the box.
 * Every comparison is exact (__int128).  Survivors at half-width <= 2^-HB are charged
 *   vol(box) * (1+min|y|^2)^{-d/2}   (>= the chart integral of the Jacobian (1+|y|^2)^{-d/2});
 * this final sum is in double with an explicit 1e-6 relative inflation (n*eps << 1e-6).
 * Antipodal symmetry: only faces +1 walked, measure doubled.  No code shared with holecheck.c.
 * usage: refbb LINES p q HB SC [WFILE] [CHAMBER a b] */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <pthread.h>
typedef __int128 i128; typedef long long i64;
#define MD 12
static int d,k,nv; static i64 V[200000][MD]; static i128 NV[200000]; static double U[200000][MD]; static double sqs;
static i64 P_,Q_; static int HB,SC; static int ca=0,cb=0;
static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER; static long nextc=0,ncells; static int split=2;
static double tot=0; static long tl=0,tn=0;
typedef struct{ i64 c[MD]; int lev[MD]; } bx; /* coords at scale 2^SC; half-width 2^(SC-lev) */
static int face_of_task(long t){ return (int)(t % d); }
static void coords(int f,const i64*y,i64*x){ int jj=0; for(int j=0;j<d;j++){ if(j==f) x[j]=(i64)1<<SC; else x[j]=y[jj++]; } }
static int chamber_out(int f,const bx*b){
  if(!ca) return 0; i64 lo[MD],hi[MD]; int jj=0;
  for(int j=0;j<d;j++){ if(j==f){lo[j]=hi[j]=(i64)1<<SC;continue;} i64 h=(i64)1<<(SC-b->lev[jj]); lo[j]=b->c[jj]-h; hi[j]=b->c[jj]+h; jj++; }
  int s0[2]={0,ca}, e0[2]={ca,ca+cb};
  for(int q=0;q<2;q++){ for(int j=s0[q];j+1<e0[q];j++) if(hi[j]<lo[j+1]) return 1; if(hi[e0[q]-1]<0) return 1; }
  return 0;
}
static int killed(int f,const bx*b,double*meas){
  if(chamber_out(f,b)) return 1;
  i64 h[MD]; i128 mx2=(i128)1<<(2*SC); i128 mn2=0;
  for(int j=0;j<d-1;j++){ h[j]=(i64)1<<(SC-b->lev[j]); i64 a=llabs(b->c[j])+h[j]; mx2+=(i128)a*a; i64 m=llabs(b->c[j])-h[j]; if(m>0) mn2+=(i128)m*m; }
  int cand[16]; double cv[16]; int sgnc[16]; int nc=0;
  double xc[MD], xn=0; { int jj=0; for(int j=0;j<d;j++){ xc[j]= (j==f)?1.0:ldexp((double)b->c[jj++],-SC); xn+=xc[j]*xc[j]; } xn=sqrt(xn); }
  for(int t=0;t<nv;t++){
    { double ip=0; for(int j=0;j<d;j++) ip+=U[t][j]*xc[j]; if(fabs(ip)/xn < sqs-1e-9) continue; } /* heuristic skip: the centre itself fails the test */
    i128 m=(i128)V[t][f]<<SC, r=0; int jj=0;
    for(int j=0;j<d;j++){ if(j==f) continue; m+=(i128)V[t][j]*b->c[jj]; r+=(i128)(V[t][j]<0?-V[t][j]:V[t][j])*h[jj]; jj++; }
    i128 am=m<0?-m:m;
    if(am>r){ i128 lo=am-r;
      /* q lo^2 > p N mx2 ; lo up to ~2^60 for W vectors: compare via long double first, exact if close */
      if((i128)Q_*lo*lo > (i128)P_*NV[t]*mx2) return 1;   /* exact; ranges checked in main */
      double val=(double)am/sqrt((double)NV[t]);
      int sg=m>0?1:-1; if(nc<16){cand[nc]=t;cv[nc]=val;sgnc[nc]=sg;nc++;} else { int w=0; for(int i=1;i<16;i++) if(cv[i]<cv[w]) w=i; if(val>cv[w]){cand[w]=t;cv[w]=val;sgnc[w]=sg;} }
    }
  }
  for(int i=0;i<nc;i++){ int t=cand[i]; int ok=1;
    for(long msk=0;msk<(1L<<(d-1)) && ok;msk++){
      i64 x[MD]; int jj=0;
      for(int j=0;j<d;j++){ if(j==f){x[j]=(i64)1<<SC;continue;} x[j]=b->c[jj]+(((msk>>jj)&1)?h[jj]:-h[jj]); jj++; }
      i128 ip=0, n2=0; for(int j=0;j<d;j++){ ip+=(i128)V[t][j]*x[j]; n2+=(i128)x[j]*x[j]; }
      if(!(ip>0) && !(ip<0)) { ok=0; break; }
      if((ip>0) != (sgnc[i]>0)) { ok=0; break; }   /* one sign on all vertices (=> on the box) */
      if(!((i128)Q_*ip*ip > (i128)P_*NV[t]*n2)) ok=0;
    }
    if(ok) return 1;
  }
  double vol=1; for(int j=0;j<d-1;j++) vol*=2.0*ldexp(1.0,-b->lev[j]);
  double m2=(double)mn2/ldexp(1.0,2*SC);
  *meas=vol*pow(1+m2,-d/2.0)*(1+1e-9);
  return 0;
}
static void walk(int f,bx*b,double*acc,long*lv,long*nd){
  double me; (*nd)++;
  if(killed(f,b,&me)) return;
  int jm=0; for(int j=1;j<d-1;j++) if(b->lev[j]<b->lev[jm]) jm=j;
  if(b->lev[jm]>=HB){ *acc+=me; (*lv)++; return; }
  bx c=*b; c.lev[jm]=b->lev[jm]+1; i64 hh=(i64)1<<(SC-c.lev[jm]);
  c.c[jm]=b->c[jm]-hh; walk(f,&c,acc,lv,nd); c.c[jm]=b->c[jm]+hh; walk(f,&c,acc,lv,nd);
}
static void*worker(void*a){(void)a; for(;;){ pthread_mutex_lock(&mu); long t=nextc++; pthread_mutex_unlock(&mu); if(t>=ncells) break;
  int f=face_of_task(t); if(ca && f!=0 && f!=ca) continue; long cell=t/d; bx b;
  for(int j=0;j<d-1;j++){ int idx=cell%split; cell/=split; int l=0; while((1<<l)<split) l++; b.lev[j]=l; i64 h=(i64)1<<(SC-l); b.c[j]=-((i64)1<<SC)+(2*idx+1)*h; }
  double acc=0; long lv=0,nd=0; walk(f,&b,&acc,&lv,&nd);
  pthread_mutex_lock(&mu); tot+=acc; tl+=lv; tn+=nd; pthread_mutex_unlock(&mu);} return NULL; }
int main(int argc,char**argv){
  FILE*F=fopen(argv[1],"r"); if(fscanf(F,"%d %d",&d,&k)!=2) return 2;
  for(int t=0;t<k;t++){ NV[t]=0; for(int j=0;j<d;j++){ if(fscanf(F,"%lld",&V[t][j])!=1) return 2; NV[t]+=(i128)V[t][j]*V[t][j]; } }
  fclose(F); nv=k;
  P_=atoll(argv[2]); Q_=atoll(argv[3]); HB=atoi(argv[4]); SC=atoi(argv[5]);
  if(argc>6 && argv[6][0]!='-'){ FILE*G=fopen(argv[6],"r"); int nw; long long D; if(fscanf(G,"%d %lld",&nw,&D)!=2) return 2;
    for(int t=0;t<nw;t++){ for(int j=0;j<d;j++) if(fscanf(G,"%lld",&V[nv][j])!=1) return 2; NV[nv]=(i128)D*D; nv++; } fclose(G); }
  if(argc>8){ ca=atoi(argv[7]); cb=atoi(argv[8]); }
  /* range check: |<x,v>| <= d*max|v|*2^SC, need Q*(that)^2 and P*N*|x|^2_max (<= d*2^(2SC+2)) below 2^126 */
  { long double mxv=0, mxn=0; for(int t=0;t<nv;t++){ for(int j=0;j<d;j++) if(fabsl((long double)V[t][j])>mxv) mxv=fabsl((long double)V[t][j]); if((long double)NV[t]>mxn) mxn=(long double)NV[t]; }
    long double ipm=d*mxv*ldexpl(1,SC), lhs=Q_*ipm*ipm, rhs=P_*mxn*d*ldexpl(1,2*SC+2);
    if(lhs>ldexpl(1,125) || rhs>ldexpl(1,125)){ fprintf(stderr,"range\n"); return 3; } }
  sqs=sqrt((double)P_/(double)Q_);
  for(int t=0;t<nv;t++){ double n=sqrt((double)NV[t]); for(int j=0;j<d;j++) U[t][j]=(double)V[t][j]/n; }
  int nth=atoi(getenv("NTH")?getenv("NTH"):"8");
  split=4; ncells=d; for(int j=0;j<d-1;j++) ncells*=split;
  pthread_t th[64]; for(int i=0;i<nth;i++) pthread_create(&th[i],0,worker,0); for(int i=0;i<nth;i++) pthread_join(th[i],0);
  double area=2*pow(M_PI,d/2.0)/tgamma(d/2.0);
  double mult=2; if(ca){ mult=1; for(int i=1;i<=ca;i++) mult*=2*i; for(int i=1;i<=cb;i++) mult*=2*i; }
  double Pu=mult*tot/area*(1+1e-6);
  printf("d=%d k=%d vectors=%d s=%lld/%lld HB=%d leaves=%ld nodes=%ld P_upper=%.6e\n",d,k,nv,P_,Q_,HB,tl,tn,Pu);
  return 0;
}
