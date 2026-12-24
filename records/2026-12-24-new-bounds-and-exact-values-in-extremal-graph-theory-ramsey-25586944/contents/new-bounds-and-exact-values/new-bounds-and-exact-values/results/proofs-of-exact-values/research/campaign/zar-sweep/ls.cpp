// C4-free local search. stdin lines: "m n target secs bitstring-rows..." ; prints improved matrices "m n e rows..."
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int main(int c,char**v){ mt19937_64 g(atoi(v[1])); string line; while(getline(cin,line)){ stringstream ss(line); int m,n,tg; double sec; ss>>m>>n>>tg>>sec; vector<u64>R(m,0),C(n,0); 
 for(int i=0;i<m;i++){string s;ss>>s;for(int j=0;j<n;j++)if(s[j]=='1'){R[i]|=1ull<<j;C[j]|=1ull<<i;}}
 int e=0;for(auto x:R)e+=__builtin_popcountll(x); int best=e; auto BR=R,BC=C; int e0=e; auto T0=chrono::steady_clock::now(); vector<unsigned> tabu(m*n,0); unsigned it=0; long since=0;
 double T=0.25; 
 auto rem=[&](int i,int j){R[i]&=~(1ull<<j);C[j]&=~(1ull<<i);e--;tabu[i*n+j]=it+20+g()%200;};
 while(1){ it++; if((it&0xffff)==0){double el=chrono::duration<double>(chrono::steady_clock::now()-T0).count(); if(el>sec)break; T=0.16+0.12*((it>>16)%64)/64.0;}
  u64 r=g(); int i=(r&0xffffff)%m,j=((r>>24)&0xffffff)%n; if(R[i]>>j&1)continue; 
  // conflicts
  int k=0; int ca[64],cj[64]; u64 q=C[j]; bool over=0; while(q){int a=__builtin_ctzll(q);q&=q-1;u64 w=R[i]&R[a];if(w){ca[k]=a;cj[k]=__builtin_ctzll(w);k++;if(k>4){over=1;break;}}}
  if(over)continue; if(k&&tabu[i*n+j]>it)continue;
  // greedy hitting: conflicts share (i,cj) if same column
  if(k>=2){ // group by column
    int cnt=0; u64 seen=0; for(int x=0;x<k;x++)if(!(seen>>cj[x]&1)){seen|=1ull<<cj[x];cnt++;} 
    if(cnt>1){ double u=(r>>48)/65536.0; if(u>exp(-(cnt-1)/T))continue; }
    u64 s2=seen; while(s2){int cc=__builtin_ctzll(s2);s2&=s2-1;int num=0,la=-1;for(int x=0;x<k;x++)if(cj[x]==cc){num++;la=ca[x];} int z=g()%3; if(num>1||z==0)rem(i,cc);else if(z==1)rem(la,cc);else rem(la,j);} }
  else if(k==1){int z=g()%3; if(z==0)rem(i,cj[0]);else if(z==1)rem(ca[0],cj[0]);else rem(ca[0],j);}
  R[i]|=1ull<<j;C[j]|=1ull<<i;e++; 
  if(e>best){best=e;BR=R;BC=C;since=0; if(best>=tg)break;} else if(++since>20000000){since=0;R=BR;C=BC;e=best;}
 }
 if(best>e0){printf("%d %d %d",m,n,best);for(int i=0;i<m;i++){putchar(' ');for(int j=0;j<n;j++)putchar('0'+(BR[i]>>j&1));}puts("");fflush(stdout);}
 fprintf(stderr,"%d %d %d->%d\n",m,n,e0,best);} }
