/* Cut-free check of Theorems 1-2 at a given n. Usage: cuts <1=hexagonal,0=square> <n> [kmax].
   For each envelope with minimal width sum p, remove every k-subset of its cells (k = capacity - n)
   and count the connected sets that touch every support line and attain the minimum site perimeter.
   No corner or ideal structure is used. Prints the count (and INCOMPLETE if kmax skipped an envelope). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define G 64
static int hex, n, p;
static int ncell, cx[4096], cy[4096];
static int nb6[6][2]={{1,0},{-1,0},{0,1},{0,-1},{1,-1},{-1,1}};
static int nb4[4][2]={{1,1},{1,-1},{-1,1},{-1,-1}};
static int occ[G][G], mark[G][G], stamp=0;
static int rem[64];
static long long found;
static int target, xs[6]; /* support values */
static int lo0,hi0,lo1,hi1,lo2,hi2;
static int ceil_sqrt(long m){long r=(long)sqrtl((long double)m); while(r*r>m) r--; while(r*r<m) r++; return (int)r;}
static int check(void){
  /* occupied = region minus removed (occ flags already set) */
  int deg=hex?6:4; int (*nb)[2]= hex? nb6: nb4;
  /* supports */
  int m0=1<<30,M0=-(1<<30),m1=1<<30,M1=-(1<<30),m2=1<<30,M2=-(1<<30),cnt=0,start=-1;
  for(int i=0;i<ncell;i++){int x=cx[i],y=cy[i]; if(!occ[x+8][y+8]) continue; cnt++; if(start<0) start=i;
    if(x<m0)m0=x; if(x>M0)M0=x; if(y<m1)m1=y; if(y>M1)M1=y; int t=hex?x+y:0; if(hex){ if(t<m2)m2=t; if(t>M2)M2=t; }}
  if(m0!=lo0||M0!=hi0||m1!=lo1||M1!=hi1) return 0;
  if(hex && (m2!=lo2||M2!=hi2)) return 0;
  /* connectivity */
  static int qx[4096],qy[4096]; stamp++; int h=0,t=0; qx[t]=cx[start]; qy[t]=cy[start]; t++; mark[cx[start]+8][cy[start]+8]=stamp;
  while(h<t){int x=qx[h],y=qy[h]; h++; for(int k=0;k<deg;k++){int X=x+nb[k][0],Y=y+nb[k][1]; if(X<-8||Y<-8||X>=G-8||Y>=G-8) continue; if(occ[X+8][Y+8]&&mark[X+8][Y+8]!=stamp){mark[X+8][Y+8]=stamp; qx[t]=X;qy[t]=Y;t++;}}}
  if(t!=cnt) return 0;
  /* site perimeter */
  stamp++; int per=0;
  for(int i=0;i<ncell;i++){int x=cx[i],y=cy[i]; if(!occ[x+8][y+8]) continue; for(int k=0;k<deg;k++){int X=x+nb[k][0],Y=y+nb[k][1]; if(!occ[X+8][Y+8]&&mark[X+8][Y+8]!=stamp){mark[X+8][Y+8]=stamp; per++;}}}
  return per==target;
}
static void choose(int start,int left){
  if(left==0){ found+=check(); return; }
  for(int i=start;i<=ncell-left;i++){ occ[cx[i]+8][cy[i]+8]=0; choose(i+1,left-1); occ[cx[i]+8][cy[i]+8]=1; }
}
int main(int argc,char**argv){
  hex=atoi(argv[1]); n=atoi(argv[2]); int kmax=argc>3?atoi(argv[3]):99;
  long long total=0; int skipped=0;
  if(hex){ p=ceil_sqrt(12L*n-3); target=p+3;
    for(int A=1;A<p;A++)for(int B=1;A+B<p;B++){int C=p-A-B; int S=A+B-1-C; for(int l=0;l<=S;l++){int r=S-l;
      int sd[6]={l,r,A-1-l,A-1-r,B-1-l,B-1-r}; int ok=1; for(int i=0;i<6;i++) if(sd[i]<0) ok=0; if(!ok) continue;
      int M=A*B-l*(l+1)/2-r*(r+1)/2; int k=M-n; if(k<0) continue; if(k>kmax){skipped++; continue;}
      memset(occ,0,sizeof occ); ncell=0;
      for(int x=0;x<A;x++)for(int y=0;y<B;y++){ if(x+y<l||x+y>A+B-2-r) continue; cx[ncell]=x; cy[ncell]=y; ncell++; occ[x+8][y+8]=1; }
      if(ncell!=M){fprintf(stderr,"capacity mismatch\n"); return 2;}
      lo0=0;hi0=A-1;lo1=0;hi1=B-1;lo2=l;hi2=A+B-2-r;
      found=0; choose(0,k); total+=found; }}
  } else { if(n==1){printf("1\n");return 0;} p=ceil_sqrt(8L*n-4); target=p+2;
    for(int W=2;W<=p-2;W++){int H=p-W; for(int e=0;e<2;e++){
      memset(occ,0,sizeof occ); ncell=0;
      for(int u=0;u<W;u++)for(int v=0;v<H;v++) if(((u+v)&1)==e){cx[ncell]=u;cy[ncell]=v;ncell++;occ[u+8][v+8]=1;}
      int k=ncell-n; if(k<0) continue; if(k>kmax){skipped++; continue;}
      lo0=0;hi0=W-1;lo1=0;hi1=H-1; found=0; choose(0,k); total+=found; }}
  }
  printf("%lld%s\n",total, skipped?" INCOMPLETE":"");
  return 0;
}
