// km: orbit matrix. stdin: v ng, then ng permutations (all group elements), S=0..7, forbidden pairs given as list. stdout: DIMACS exact cover (sequential AMO) ; file argv[1]: column representatives.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI;
int main(int c,char**a){int v,ng,nf;scanf("%d %d",&v,&ng);vector<VI> g(ng,VI(v));for(auto&p:g)for(int&x:p)scanf("%d",&x);scanf("%d",&nf);
 vector<VI> po(v,VI(v,-1));vector<int> sz;set<pair<int,int>> F;for(int i=0;i<nf;i++){int x,y;scanf("%d %d",&x,&y);F.insert({x,y});}
 for(int i=0;i<v;i++)for(int j=i+1;j<v;j++){if(F.count({i,j}))po[i][j]=po[j][i]=-2;}
 for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)if(po[i][j]==-1){int n=sz.size(),k=0;for(auto&p:g){int x=p[i],y=p[j];if(po[x][y]!=n){po[x][y]=po[y][x]=n;k++;}}sz.push_back(k);}
 int R=sz.size();vector<VI> by(R);FILE*f=fopen(a[1],"w");int nv=0;vector<int> cnt(R,0);
 for(int i=0;i<v;i++)for(int j=i+1;j<v;j++){if(po[i][j]<0)continue;for(int k=j+1;k<v;k++){if(po[i][k]<0||po[j][k]<0)continue;for(int l=k+1;l<v;l++){if(po[i][l]<0||po[j][l]<0||po[k][l]<0)continue;
  int b[4]={i,j,k,l};bool mn=true;int st=0;for(auto&p:g){int d[4]={p[i],p[j],p[k],p[l]};sort(d,d+4);int s=memcmp(d,b,0);for(int q=0;q<4&&!s;q++)s=d[q]-b[q];if(s<0){mn=false;break;}if(s==0)st++;}
  if(!mn)continue;int L=ng/st;int o[6]={po[i][j],po[i][k],po[i][l],po[j][k],po[j][l],po[k][l]};for(int x:o)cnt[x]++;bool ok=true;for(int x:o)if((long)cnt[x]*L!=sz[x])ok=false;for(int x:o)cnt[x]=0;
  if(!ok)continue;nv++;fprintf(f,"%d %d %d %d\n",i,j,k,l);sort(o,o+6);int e=unique(o,o+6)-o;for(int q=0;q<e;q++)by[o[q]].push_back(nv);}}}
 fclose(f);int top=nv;vector<VI> cl;for(auto&r:by){cl.push_back(r);int n=r.size();if(n<=6){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)cl.push_back({-r[i],-r[j]});}
  else{int s=0;for(int i=0;i<n;i++){int t=i<n-1?++top:0;if(t)cl.push_back({-r[i],t});if(i){if(t)cl.push_back({-s,t});cl.push_back({-r[i],-s});}s=t;}}}
 int bad=0;for(auto&r:by)if(r.empty())bad++;fprintf(stderr,"rows %d cols %d empty %d\n",R,nv,bad);printf("p cnf %d %zu\n",top,cl.size());for(auto&r:cl){for(int x:r)printf("%d ",x);puts("0");}}
