// own enumeration of row types, column types, configurations: Lemma 1 for every subset (dense min-plus tables), Lemma 2.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int m,n,e,U[70][70]; const int BIG=1e6;
int need(int r,int c){int a=m-r,b=n-c; return e-((a>0&&b>0)?U[a][b]:0);}
struct T{int R,C; V a; T(int r,int c):R(r),C(c),a((r+1)*(c+1),BIG){} int&at(int r,int c){return a[r*(C+1)+c];} int g(int r,int c)const{return a[r*(C+1)+c];}};
T conv(const T&x,const T&y){T z(x.R+y.R,x.C+y.C);for(int i=0;i<=x.R;i++)for(int j=0;j<=x.C;j++){int p=x.g(i,j);if(p>=BIG)continue;for(int k=0;k<=y.R;k++)for(int l=0;l<=y.C;l++){int q=y.g(k,l);if(q<BIG){int&w=z.at(i+k,j+l);w=min(w,p+q);}}}return z;}
bool ok(const T&x){for(int r=0;r<=x.R&&r<=m;r++)for(int c=0;c<=x.C&&c<=n;c++)if((r||c)&&x.g(r,c)<BIG&&x.g(r,c)<need(r,c))return false;return true;}
struct RT{V k;int d,S;};
// vertex tables: f[0] = subset cost with this vertex not chosen, f[1] = chosen (edge to the parent NOT subtracted; subtracted by the parent if both chosen)
typedef array<T,2> P2;
T joinRow(int d,const vector<P2>&ch,int sel){ // row vertex, children columns
  T t(sel,0); t.at(sel,0)=sel?d:0; for(auto&c:ch){T a=c[0],b=c[1]; int R=max(a.R,b.R),C=max(a.C,b.C);T u(R,C);
    for(int i=0;i<=a.R;i++)for(int j=0;j<=a.C;j++)u.at(i,j)=min(u.at(i,j),a.g(i,j));
    for(int i=0;i<=b.R;i++)for(int j=0;j<=b.C;j++)if(b.g(i,j)<BIG)u.at(i,j)=min(u.at(i,j),b.g(i,j)-sel); t=conv(t,u);} return t;}
T joinCol(int k,const vector<P2>&ch,int sel){T t(0,sel); t.at(0,sel)=sel?k:0; for(auto&c:ch){T a=c[0],b=c[1];int R=max(a.R,b.R),C=max(a.C,b.C);T u(R,C);
    for(int i=0;i<=a.R;i++)for(int j=0;j<=a.C;j++)u.at(i,j)=min(u.at(i,j),a.g(i,j));
    for(int i=0;i<=b.R;i++)for(int j=0;j<=b.C;j++)if(b.g(i,j)<BIG)u.at(i,j)=min(u.at(i,j),b.g(i,j)-sel); t=conv(t,u);} return t;}
P2 leafCol(int k){return P2{joinCol(k,{},0),joinCol(k,{},1)};}
int main(){ cin>>m>>n>>e;for(int a=1;a<=m;a++)for(int b=1;b<=n;b++)cin>>U[a][b];
  int dr=need(1,0),dc=need(0,1);assert(dr>=1&&dc>=1);
  vector<RT> rt; 
  for(int d=dr;d<=n;d++){V c;function<void(int,int)> go=[&](int lo,int S){
     if(1+S+S*(dr-1)*(dc-1)>m)return; if(d+S*(dr-1)>n)return;
     if((int)c.size()==d){vector<P2> ch;for(int k:c)ch.push_back(leafCol(k)); if(ok(joinRow(d,ch,0))&&ok(joinRow(d,ch,1)))rt.push_back({c,d,S});return;}
     for(int k=lo;k<=m;k++){ if(1+S+(k-1)>m)break; c.push_back(k);go(k,S+k-1);c.pop_back();}}; if(1+d*(dc-1)<=m)go(dc,0);}
  for(bool ch=true;ch;){ch=false;map<int,int> ms,md;for(auto&t:rt)for(int k:t.k){if(!ms.count(k)){ms[k]=t.S;md[k]=t.d;}ms[k]=min(ms[k],t.S);md[k]=min(md[k],t.d);}
    vector<RT> q;for(auto&t:rt){int a=1+t.S,b=t.d;for(int k:t.k){a+=(k-1)*(ms[k]-k+1);b+=(k-1)*(md[k]-1);}if(a<=m&&b<=n)q.push_back(t);else ch=true;}rt=q;}
  int N=rt.size();
  for(auto&t:rt){printf("T");for(int k:t.k)printf(" %d",k);puts("");}
  // rows seen from a column of size k
  map<pair<int,int>,P2> below; set<int> K;
  for(int t=0;t<N;t++)for(int k:rt[t].k){K.insert(k);if(below.count({t,k}))continue;V o=rt[t].k;o.erase(find(o.begin(),o.end(),k));vector<P2> ch;for(int q:o)ch.push_back(leafCol(q));below.insert({{t,k},P2{joinRow(rt[t].d,ch,0),joinRow(rt[t].d,ch,1)}});}
  vector<pair<int,V>> ct;
  for(int k:K){V g;function<void(int,int,int,int)> go=[&](int lo,int R,int C,int C4){if(R>m||C+C4>n)return;
     if((int)g.size()==k){vector<P2> ch;for(int t:g)ch.push_back(below.at({t,k}));if(ok(joinCol(k,ch,0))&&ok(joinCol(k,ch,1)))ct.push_back({k,g});return;}
     for(int t=lo;t<N;t++){if(!below.count({t,k}))continue;int w=rt[t].S-(k-1);g.push_back(t);go(t,R+w,C+rt[t].d-1,C4+w*(dr-1));g.pop_back();}};go(0,k,1,0);}
  for(auto&q:ct){printf("Q %d",q.first);for(int t:q.second)printf(" %d",t);puts("");}
  long cand=0;
  for(int t=0;t<N;t++){int d=rt[t].d;map<int,vector<int>> op;map<int,P2> br;map<int,int> w;
    for(size_t q=0;q<ct.size();q++){auto&g=ct[q].second;if(!count(g.begin(),g.end(),t))continue;int k=ct[q].first;V o=g;o.erase(find(o.begin(),o.end(),t));vector<P2> ch;int s=0;for(int u:o){ch.push_back(below.at({u,k}));s+=rt[u].S-(k-1);}
      op[k].push_back(q);br.insert({(int)q,P2{joinCol(k,ch,0),joinCol(k,ch,1)}});w[q]=s;}
    V c;function<void(int)> go=[&](int B){if(B>m)return;int i=c.size();
      if(i==d){cand++;vector<P2> ch;for(int q:c)ch.push_back(br.at(q));if(ok(joinRow(d,ch,0))&&ok(joinRow(d,ch,1))){printf("F %d",t);for(int q:c)printf(" %d",q);puts("");}return;}
      int k=rt[t].k[i];for(int q:op[k])if(!(i&&rt[t].k[i-1]==k&&q<c.back())){c.push_back(q);go(B+w[q]);c.pop_back();}};go(1+rt[t].S);}
  fprintf(stderr,"types %d col types %zu candidates %ld\n",N,ct.size(),cand);puts("END");}
