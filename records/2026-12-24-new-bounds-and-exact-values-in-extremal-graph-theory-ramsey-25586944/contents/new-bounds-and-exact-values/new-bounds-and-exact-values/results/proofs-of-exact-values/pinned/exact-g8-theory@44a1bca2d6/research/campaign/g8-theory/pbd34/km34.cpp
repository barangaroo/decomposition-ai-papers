// km34 colfile t : stdin "v ng" and ng permutations (whole group). Exact cover of pair orbits by orbits of triples and quadruples, exactly t triples. CNF on stdout.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI;
int main(int c,char**a){int v,ng,t=atoi(a[2]);scanf("%d %d",&v,&ng);vector<VI> g(ng,VI(v));for(auto&p:g)for(int&x:p)scanf("%d",&x);
 vector<VI> po(v,VI(v,-1));VI sz;for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)if(po[i][j]==-1){int n=sz.size(),k=0;for(auto&p:g){int x=p[i],y=p[j];if(po[x][y]!=n){po[x][y]=po[y][x]=n;k++;}}sz.push_back(k);}
 int R=sz.size(),nv=0;vector<VI> by(R);VI cnt(R,0);FILE*f=fopen(a[1],"w");vector<pair<int,int>> tr;
 auto col=[&](const int*b,int m){int st=0;for(auto&p:g){int d[4];for(int q=0;q<m;q++)d[q]=p[b[q]];sort(d,d+m);int s=0;for(int q=0;q<m&&!s;q++)s=d[q]-b[q];if(s<0)return;if(!s)st++;}
  int L=ng/st,o[6],e=0;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)o[e++]=po[b[i]][b[j]];for(int i=0;i<e;i++)cnt[o[i]]++;bool ok=true;for(int i=0;i<e;i++)if((long)cnt[o[i]]*L!=sz[o[i]])ok=false;for(int i=0;i<e;i++)cnt[o[i]]=0;if(!ok)return;
  if(m==3&&L>t)return;nv++;if(m==3)tr.push_back({nv,L});for(int i=0;i<m;i++)fprintf(f,"%d ",b[i]);fprintf(f,"\n");sort(o,o+e);e=unique(o,o+e)-o;for(int i=0;i<e;i++)by[o[i]].push_back(nv);};
 for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)for(int k=j+1;k<v;k++){int b[4]={i,j,k,0};col(b,3);for(int l=k+1;l<v;l++){b[3]=l;col(b,4);}}
 fclose(f);int top=nv;vector<VI> cl;int bad=0;for(auto&r:by){if(r.empty())bad++;cl.push_back(r);int n=r.size();if(n<=6){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)cl.push_back({-r[i],-r[j]});}
  else{int s=0;for(int i=0;i<n;i++){int u=i<n-1?++top:0;if(u)cl.push_back({-r[i],u});if(i){if(u)cl.push_back({-s,u});cl.push_back({-r[i],-s});}s=u;}}}
 // unary counter: s[j] <=> weighted sum so far >= j, j=1..t+1
 VI s(t+2,0);int T=++top;cl.push_back({T});for(int j=1;j<=t+1;j++)s[j]=-T;s[0]=T;for(auto&q:tr){VI n(t+2);n[0]=T;for(int j=1;j<=t+1;j++){n[j]=++top;int lo=s[max(0,j-q.second)];cl.push_back({-s[j],n[j]});cl.push_back({-q.first,-lo,n[j]});cl.push_back({-n[j],s[j],q.first});cl.push_back({-n[j],lo});}s=n;}
 cl.push_back({s[t]});cl.push_back({-s[t+1]});fprintf(stderr,"%d %d %d\n",R,nv,bad);printf("p cnf %d %zu\n",top,cl.size());for(auto&r:cl){for(int x:r)printf("%d ",x);puts("0");}}
