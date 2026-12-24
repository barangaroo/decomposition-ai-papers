// Independent auditor enumeration of normalized systematic generator matrices of
// [15,7,>=7]_4 codes, in the normal form derived from a weight-6 dual codeword
// (T = {0,1,2,3,4,7}) and the unique [9,2,7]_4 shortened code K0 on U.
// Written from scratch (no code shared with the audited search).
// Counts ordered 5-tuples (v0..v4) in (F4^7)^5 such that the resulting code
// has minimum distance >= 7, and buckets them by A7 (number of weight-7 codewords).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int MUL[4][4];
static int f_tab[16384]; // min distance of (0,0,x) to K0, x in F4^7 packed 2 bits/coord
static int popw(uint32_t x){ // number of nonzero F4 coords in packed vector
  uint32_t m = (x | (x>>1)) & 0x55555555u; return __builtin_popcount(m);
}
static uint32_t smul(int c, uint32_t x, int n){ uint32_t r=0; for(int i=0;i<n;i++){int a=(x>>(2*i))&3; r|=(uint32_t)MUL[c][a]<<(2*i);} return r; }

static uint32_t cand[16384]; static int ncand;
// combos: for a set of k vectors, all alpha
static uint32_t cur[5];
static long long nsets=0, nsets_byA7[8000];
static int A7_hist_keys[64];

static uint32_t G[7][15]; // generator for invariant computation
static int compute_A7(void){
  // build rows: rows 0..4: e_i at coord i, col7 =1, coords 8..14 = v_i ; rows 5,6 as K0
  // r5|U = (1,0,1,0,1,1,1,1,1), r6|U=(0,1,0,1,1,1,2,2,3) on U=(5,6,8..14)
  static const int r5[9]={1,0,1,0,1,1,1,1,1}, r6[9]={0,1,0,1,1,1,2,2,3};
  static const int Ucoord[9]={5,6,8,9,10,11,12,13,14};
  uint32_t rows[7]; // packed 15 coords, 2 bits each (30 bits)
  for(int i=0;i<5;i++){ uint32_t r=0; r|=1u<<(2*i); r|=1u<<(2*7);
    for(int j=0;j<7;j++){ int a=(cur[i]>>(2*j))&3; r|=(uint32_t)a<<(2*(8+j)); } rows[i]=r; }
  for(int t=0;t<2;t++){ uint32_t r=0; for(int j=0;j<9;j++){ int a = t? r6[j]:r5[j]; r|=(uint32_t)a<<(2*Ucoord[j]); } rows[5+t]=r; }
  // enumerate all 4^7 codewords incrementally
  static uint32_t cw[16384]; cw[0]=0; int A7=0; int minw=99; int sz=1;
  for(int i=0;i<7;i++){ for(int a=1;a<4;a++){ uint32_t ra=smul(a,rows[i],15); for(int m=0;m<sz;m++){ uint32_t c=cw[m]^ra; cw[a*sz+m]=c; int w=popw(c); if(w<minw)minw=w; if(w==7)A7++; } } sz*=4; }
  if(minw<7){ fprintf(stderr,"BUG minw=%d\n",minw); exit(1);}
  return A7;
}

// check: adding vector x to cur[0..k-1]: all alpha with alpha_k != 0
static int ok_add(int k, uint32_t x){
  int nc = 1; for(int i=0;i<k;i++) nc*=4;
  for(int a=1;a<4;a++){
    uint32_t base = smul(a,x,7);
    for(int m=0;m<nc;m++){
      uint32_t s=base; int wt=1; int sum=a;
      for(int i=0;i<k;i++){ int b=(m>>(2*i))&3; if(b){ s^=smul(b,cur[i],7); wt++; sum^=b; } }
      int wT = wt + (sum!=0);
      if(f_tab[s] < 7 - wT) return 0;
    }
  }
  return 1;
}

static void rec(int k, int start, uint32_t *list, int nl){
  if(k==5){ nsets++; int A7=compute_A7(); nsets_byA7[A7]++; return; }
  uint32_t *nlist = malloc(sizeof(uint32_t)*(nl+1));
  for(int idx=0; idx<nl; idx++){
    uint32_t x=list[idx];
    cur[k]=x;
    // filter remaining candidates compatible with cur[0..k]
    int nn=0;
    if(k<4){
      for(int j=idx+1;j<nl;j++){ if(ok_add(k+1,list[j])) nlist[nn++]=list[j]; }
    }
    rec(k+1, 0, nlist, nn);
  }
  free(nlist);
}

int main(void){
  // F4: 0,1,2=w,3=w^2 ; w*w = w^2 = 3; w*w^2 = 1; w^2*w^2 = w
  int lg[4]={-1,0,1,2}; int ex[3]={1,2,3};
  for(int a=0;a<4;a++)for(int b=0;b<4;b++) MUL[a][b] = (a&&b)? ex[(lg[a]+lg[b])%3] : 0;
  static const int r5[9]={1,0,1,0,1,1,1,1,1}, r6[9]={0,1,0,1,1,1,2,2,3};
  uint32_t K[16]; int nk=0;
  for(int a=0;a<4;a++)for(int b=0;b<4;b++){ uint32_t r=0; for(int j=0;j<9;j++) r|=(uint32_t)(MUL[a][r5[j]]^MUL[b][r6[j]])<<(2*j); K[nk++]=r; }
  // sanity: K0 weights
  int kw[10]={0}; for(int i=0;i<16;i++) kw[popw(K[i])]++;
  printf("K0 weight distribution:"); for(int i=0;i<10;i++) if(kw[i]) printf(" %d:%d",i,kw[i]); printf("\n");
  for(uint32_t x=0;x<16384;x++){ uint32_t y = x<<4; int mn=99; for(int i=0;i<16;i++){ int w=popw(y^K[i]); if(w<mn)mn=w; } f_tab[x]=mn; }
  ncand=0; for(uint32_t x=1;x<16384;x++){ if(ok_add(0,x)) cand[ncand++]=x; }
  printf("single-row candidates (f>=5): %d\n", ncand);
  rec(0,0,cand,ncand);
  printf("unordered 5-sets: %lld ; ordered normalized tuples (x120): %lld\n", nsets, nsets*120);
  for(int i=0;i<8000;i++) if(nsets_byA7[i]) printf("  A7=%d : sets=%lld ordered=%lld\n", i, nsets_byA7[i], nsets_byA7[i]*120);
  return 0;
}
