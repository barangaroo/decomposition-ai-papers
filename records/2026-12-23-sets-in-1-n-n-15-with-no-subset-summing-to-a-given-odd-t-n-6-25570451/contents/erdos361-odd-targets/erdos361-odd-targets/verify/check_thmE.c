// Exhaustive check of Lemma 8 (P1), Lemma 9 (L2) and Theorem 1 (E) of the paper, for cutoffs up to NMAX:
// (E)  N even, 2<=N<=NMAX, every A subset [1,N] with |A| = N/2+1, every odd t with N < t <= 3N/2: t in Sigma(A).
// (P1) every finite A with max N<=NMAX, |A| >= N/2+1, odd t with 1 <= t-N <= N: t is a sum of <=3 distinct elements.
// (L2) every A with max M<=NMAX, odd t>=2M+1, |A|>=M/2+2 and (t==2M+1 or 2|A|>t-M+1): t in Sigma(A).
//      Every t allowed by the hypotheses is tested (t < 2|A|+M-1 <= 3*NMAX), including t above the sum of A.
// Sets enumerated as bitmasks; subset sums by bitset DP (unsigned __int128 over sums < 128 -> use arrays).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NMAX 22
static unsigned char ss[400], s3[400]; // ss: subset sum reachable; s3: reachable with <=3 elements
int main(void){
  long long nE=0,nP=0,nL=0; int bad=0;
  for(unsigned m=1; m < (1u<<NMAX); m++){
    int A[32],k=0,M=0,sig=0; for(int i=0;i<NMAX;i++) if(m>>i&1){A[k++]=i+1; M=i+1; sig+=i+1;}
    memset(ss,0,sizeof ss); ss[0]=1; int cur=0;
    for(int i=0;i<k;i++){ for(int s=cur;s>=0;s--) if(ss[s]) ss[s+A[i]]=1; cur+=A[i]; }
    // <=3 element sums
    memset(s3,0,3*NMAX+1);
    for(int i=0;i<k;i++){ s3[A[i]]=1; for(int j=i+1;j<k;j++){ s3[A[i]+A[j]]=1; for(int l=j+1;l<k;l++) s3[A[i]+A[j]+A[l]]=1; } }
    // P1
    if(2*k >= M+2){ for(int t=M+1;t<=2*M;t++) if(t%2){ nP++; if(!s3[t]){bad++; printf("P1 FAIL M=%d t=%d\n",M,t);} } }
    // L2
    if(2*k >= M+4){ for(int t=2*M+1; t==2*M+1 || 2*k > t-M+1; t+=2){ nL++; if(!ss[t]){bad++; printf("L2 FAIL M=%d t=%d k=%d\n",M,t,k);} } }
    // E: A subset [1,N] for each even N>=M with k == N/2+1
    for(int N=M; N<=NMAX; N++){ if(N%2||k!=N/2+1) continue; for(int t=N+1;2*t<=3*N;t++) if(t%2){ nE++; if(!(t<=sig&&ss[t])){bad++; printf("E FAIL N=%d t=%d\n",N,t);} } }
  }
  printf("NMAX=%d checked: E=%lld P1=%lld L2=%lld failures=%d\n",NMAX,nE,nP,nL,bad); return bad!=0;
}
