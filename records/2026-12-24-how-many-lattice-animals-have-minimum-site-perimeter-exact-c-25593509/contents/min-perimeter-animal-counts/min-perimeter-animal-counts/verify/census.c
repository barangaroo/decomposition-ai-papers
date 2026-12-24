/* Exhaustive census of fixed lattice animals (Redelmeier enumeration). Usage: census <1=hexagonal,0=square> <N>.
   Prints a 2D histogram "H n site_perimeter bonds count" and totals "T n count". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define NMAX 18
#define WD 48
#define HT 24
static int N, deg, nb[6];
static unsigned char occ[WD*HT], seen[WD*HT];
static int cnt[WD*HT];
static int perim=0, bonds=0;
static uint64_t hist[NMAX+1][4*NMAX+8][3*NMAX+2];
static int allowed(int c){ int y=c/WD, x=c%WD - WD/2; if (y<1||y>=HT-1||x<-(WD/2-2)||x>WD/2-3) return 0; y-=1; return (y>0)||(y==0&&x>=0); }
static void rec(int *unt, int nu, int depth){
  int buf[6*NMAX+8];
  while(nu>0){
    int c=unt[--nu];
    occ[c]=1; if(cnt[c]>0) perim--; bonds+=cnt[c];
    for(int k=0;k<deg;k++){int d=c+nb[k]; if(!occ[d]&&cnt[d]==0) perim++; cnt[d]++;}
    hist[depth+1][perim][bonds]++;
    if(depth+1<N){
      memcpy(buf,unt,nu*sizeof(int)); int m=nu; int added[6],na=0;
      for(int k=0;k<deg;k++){int d=c+nb[k]; if(!seen[d]&&allowed(d)){seen[d]=1;buf[m++]=d;added[na++]=d;}}
      rec(buf,m,depth+1);
      for(int i=0;i<na;i++) seen[added[i]]=0;
    }
    for(int k=0;k<deg;k++){int d=c+nb[k]; cnt[d]--; if(!occ[d]&&cnt[d]==0) perim--;}
    bonds-=cnt[c]; occ[c]=0; if(cnt[c]>0) perim++;
  }
}
int main(int argc,char**argv){
  int hex=atoi(argv[1]); N=atoi(argv[2]);
  if(hex){deg=6; int v[6]={1,-1,WD,-WD,1-WD,WD-1}; memcpy(nb,v,sizeof v);} else {deg=4; int v[4]={1,-1,WD,-WD}; memcpy(nb,v,sizeof v);}
  int origin=1*WD+WD/2; seen[origin]=1; int unt[1]={origin};
  rec(unt,1,0);
  for(int n=1;n<=N;n++){ uint64_t tot=0; for(int a=0;a<4*NMAX+8;a++)for(int b=0;b<3*NMAX+2;b++){ if(hist[n][a][b]){ tot+=hist[n][a][b]; printf("H %d %d %d %llu\n",n,a,b,(unsigned long long)hist[n][a][b]);}} printf("T %d %llu\n",n,(unsigned long long)tot);}
  return 0;
}
