// best m x n sub-incidence of PG(2,q): anneal the row subset A, columns = n lines with most points in A; then greedily add C4-free ones.
// usage: sub q lo hi seconds_per_m seed ; prints "m n e" best and writes rows
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int q,p,k; vector<V> A_,M_; 
void field(){ p=q;k=1; for(int r:{2,3,5,7,11}) if(q%r==0){p=r;k=0;int x=q;while(x>1){x/=r;k++;}}
 V irr; if(q==4)irr={1,1,1}; if(q==8)irr={1,1,0,1}; if(q==9)irr={1,0,1}; if(q==16)irr={1,1,0,0,1};
 A_.assign(q,V(q));M_=A_; auto dg=[&](int a){V d(k);for(int i=0;i<k;i++){d[i]=a%p;a/=p;}return d;};
 auto un=[&](V d){int a=0;for(int i=k-1;i>=0;i--)a=a*p+d[i];return a;};
 for(int a=0;a<q;a++)for(int b=0;b<q;b++){V x=dg(a),y=dg(b),s(k);for(int i=0;i<k;i++)s[i]=(x[i]+y[i])%p;A_[a][b]=un(s);
  V z(2*k);for(int i=0;i<k;i++)for(int j=0;j<k;j++)z[i+j]=(z[i+j]+x[i]*y[j])%p; for(int d=2*k-1;d>=k&&k>1;d--)if(z[d]){int c=z[d];for(int i=0;i<=k;i++)z[d-k+i]=((z[d-k+i]-c*irr[i])%p+p)%p;} z.resize(k);M_[a][b]=un(z);} }
int main(int c,char**v){ q=atoi(v[1]);int lo=atoi(v[2]),hi=atoi(v[3]);double sec=atof(v[4]);mt19937_64 g(atoi(v[5]));field();
 vector<array<int,3>> P; P.push_back({0,0,1});for(int a=0;a<q;a++)P.push_back({0,1,a});for(int a=0;a<q;a++)for(int b=0;b<q;b++)P.push_back({1,a,b});
 int N=P.size(); vector<V> L(N); // lines through point
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){int s=0;for(int t=0;t<3;t++)s=A_[s][M_[P[i][t]][P[j][t]]];if(!s)L[i].push_back(j);}
 for(auto&x:L)assert((int)x.size()==q+1);
 for(int m=lo;m<=min(hi,N);m++){ vector<int> best(N+1,-1); vector<V> bA(N+1);
  int nn=N-m+0; int targets=N-m+1; auto T0=chrono::steady_clock::now(); 
  for(int it=0;;it++){ double el=chrono::duration<double>(chrono::steady_clock::now()-T0).count(); if(el>sec)break;
   int n=m+(it% (N-m+1)); V perm(N);iota(perm.begin(),perm.end(),0);shuffle(perm.begin(),perm.end(),g); 
   if(best[n]>0&&g()%2){ // restart from best
     vector<char> in(N);for(int x:bA[n])in[x]=1;perm=bA[n];for(int i=0;i<N;i++)if(!in[i])perm.push_back(i);}
   V d(N);for(int i=0;i<m;i++)for(int l:L[perm[i]])d[l]++;
   auto val=[&](){int h[20]={0};for(int x:d)h[x]++;int r=n,s=0;for(int t=q+1;t>0&&r>0;t--){int y=min(r,h[t]);s+=y*t;r-=y;}return s;};
   int cur=val(); if(m==N||m==0){if(cur>best[n]){best[n]=cur;bA[n]=V(perm.begin(),perm.begin()+m);}continue;}
   int I=3000;for(int i=0;i<I;i++){double T=1.2*(1-i/(double)I)+0.05; int a=g()%m,b=m+g()%(N-m);
     for(int l:L[perm[a]])d[l]--;for(int l:L[perm[b]])d[l]++; int w=val();
     if(w>=cur||exp((w-cur)/T)*1e9>g()%1000000000){cur=w;swap(perm[a],perm[b]);if(cur>best[n]){best[n]=cur;bA[n]=V(perm.begin(),perm.begin()+m);}}
     else{for(int l:L[perm[a]])d[l]++;for(int l:L[perm[b]])d[l]--;}}
  }
  for(int n=m;n<=N;n++){ if(best[n]<0)continue; V d(N);for(int x:bA[n])for(int l:L[x])d[l]++; V o(N);iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return d[a]>d[b];});
   vector<vector<char>> B(m,vector<char>(n)); V pos(N,-1);for(int j=0;j<n;j++)pos[o[j]]=j; int e=0; for(int i=0;i<m;i++)for(int l:L[bA[n][i]])if(pos[l]>=0){B[i][pos[l]]=1;e++;}
   for(int i=0;i<m;i++)for(int j=0;j<n;j++)if(!B[i][j]){bool ok=1;for(int a=0;a<m&&ok;a++)if(a!=i&&B[a][j])for(int b=0;b<n;b++)if(b!=j&&B[i][b]&&B[a][b]){ok=0;break;}if(ok){B[i][j]=1;e++;}}
   printf("%d %d %d",m,n,e);for(int i=0;i<m;i++){putchar(' ');for(int j=0;j<n;j++)putchar('0'+B[i][j]);}puts("");}
  fflush(stdout);} }
