// Enumerates depth-4 rooted tree types around a row of a girth>=10 (m,n) graph with exactly E edges.
// usage: enum m n E colmin rowmin d0lo d0hi Ufile [print]     Ufile: lines "a b u" (a<=b): proved ex(a,b)<=u, all pairs needed
// Lemma names refer to README.md.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <algorithm>
#include <cstring>
#include <string>
using namespace std;
int m,n,E,cmin,rmin; int U[40][40];
int u(int a,int b){ if(a<0||b<0) return -1000000; int x=U[min(a,b)][max(a,b)]; if(x<0){fprintf(stderr,"missing U %d %d\n",a,b);exit(3);} return x; }
const int INF=1<<20;
struct D{ int s,t; vector<int> v[2]; // v[inc][i*(t+1)+j] = min over S (root in S iff inc) of sum deg(S)-e(S)
  D(int s,int t):s(s),t(t){v[0].assign((s+1)*(t+1),INF);v[1]=v[0];} };
D join(const D&a,const D&b){ // attach b's root as child of a's root
  D r(a.s+b.s,a.t+b.t);
  for(int x=0;x<2;x++)for(int y=0;y<2;y++)
   for(int i=0;i<=a.s;i++)for(int j=0;j<=a.t;j++){int p=a.v[x][i*(a.t+1)+j]; if(p>=INF)continue;
    for(int k=0;k<=b.s;k++)for(int l=0;l<=b.t;l++){int q=b.v[y][k*(b.t+1)+l]; if(q>=INF)continue;
      int&z=r.v[x][(i+k)*(r.t+1)+j+l]; z=min(z,p+q-(x&&y));}}
  return r;}
D single(bool row,int deg){ D r(row?1:0,row?0:1); r.v[0][0]=0; r.v[1][1]=deg; return r;}
bool ok(const D&d){ if(d.s>m||d.t>n) return false;
  for(int i=0;i<=d.s;i++)for(int j=0;j<=d.t;j++){int w=min(d.v[0][i*(d.t+1)+j],d.v[1][i*(d.t+1)+j]);
    if(w<INF && w<E-u(m-i,n-j)) return false;} return true;}
struct Row{int r; vector<int> leaf; int A; D d;};
struct Col{int e; vector<int> rows; int R,C,A; D d;};
vector<Row> Rw; vector<Col> Cl;
long cnt=0; map<pair<int,int>,long> H; bool pr; int cap=12;
bool ball(int R,int C){ return R<=m&&C<=n&&(m-1)+C+u(m-R,n-C)>=E; }   // ball lemma B
void recRow(int r,int k,int mx,vector<int>&l,int A,const D&d){
  if(A+2+(rmin-1)*(cmin-1)>m||!ok(d)) return;  // the root, this row and the D2 rows of >= rmin-1 other columns are not in D4
  if(k==0){Rw.push_back({r,l,A,d});return;}
  for(int c=mx;c>=cmin;c--){l.push_back(c);recRow(r,k-1,c,l,A+c-1,join(d,single(false,c)));l.pop_back();}
}
void recCol(int e,int k,int st,vector<int>&l,int C,int A,const D&d){
  if(!ok(d)) return;
  if(k==0){Cl.push_back({e,l,e-1,C,A,d});return;}
  for(int i=st;i<(int)Rw.size();i++){
    // the root has degree >= rmin, so there are >= rmin-1 further columns, each with >= cmin-1 rows,
    // and the k-1 rows still to come have >= (rmin-1)*(cmin-1) D4 rows below them
    int C2=C+Rw[i].r-1+(k-1)*(rmin-1), A2=A+Rw[i].A+(k-1)*(rmin-1)*(cmin-1), x=(rmin-1)*(cmin-1);
    if(!ball(e+x,C2+rmin+x*(rmin-1))||e+x+A2+x*(rmin-1)*(cmin-1)>m) continue;
    l.push_back(i);recCol(e,k-1,i,l,C+Rw[i].r-1,A+Rw[i].A,join(d,Rw[i].d));l.pop_back();}
}
void recRoot(int d0,int k,int st,vector<int>&l,int R,int C,int A,const D&d){
  if(!ball(R,C)||R+A>m||!ok(d)) return;
  if(k==0){
    // D4: edges meeting the ball = R-1+C+A
    if(R-1+C+A < E-u(m-R,n-C)) return;
    // maximality of root: C(a)<=C for D2 rows, with unknown D4 rows of degree >= rmin
    for(int i:l) for(int a:Cl[i].rows){ int s=Rw[a].r + (d0-1); for(int b:Cl[i].rows) s+=Rw[b].r-1; s-=Rw[a].r-1; s+=Rw[a].A*(rmin-1);
      if(s>C || (s==C && Rw[a].r>d0)) return; }
    cnt++; H[{d0,C}]++;
    if(pr){ printf("%d %d %d |",R,C,A); for(int i:l){printf(" %d",Cl[i].e); for(int a:Cl[i].rows){printf(" ( %d",Rw[a].r);for(int c:Rw[a].leaf)printf(" %d",c);printf(" )");} printf(" ;");} puts(""); }
    return; }
  for(int i=st;i<(int)Cl.size();i++){
    int x=(k-1)*(cmin-1), R2=R+Cl[i].R+x, C2=C+Cl[i].C+x*(rmin-1), A2=A+Cl[i].A+x*(rmin-1)*(cmin-1);
    if(!ball(R2,C2)||R2+A2>m) continue;
    l.push_back(i);recRoot(d0,k-1,i,l,R+Cl[i].R,C+Cl[i].C,A+Cl[i].A,join(d,Cl[i].d));l.pop_back();}
}
int main(int c,char**v){ m=atoi(v[1]);n=atoi(v[2]);E=atoi(v[3]);cmin=atoi(v[4]);rmin=atoi(v[5]);int lo=atoi(v[6]),hi=atoi(v[7]);
  memset(U,-1,sizeof U); FILE*f=fopen(v[8],"r");int a,b,x;while(fscanf(f,"%d %d %d",&a,&b,&x)==3)U[a][b]=x; pr=c>9;
  // monotonicity of U used for pruning partial trees (README, Lemma M), and E > m+n-1
  for(int a=1;a<=m;a++)for(int b=1;b<=n;b++) if(u(a,b)<u(a,b-1)+1||u(a,b)<u(a-1,b)+1){fprintf(stderr,"U not monotone at %d %d\n",a,b);return 4;}
  if(E<=m+n-1) return 5;
  // no vertex has degree > cap (B with the smallest possible ball around such a vertex)
  { int k=cap+1,q=(cmin-1)*(rmin-1); bool r1=ball(1+k*(cmin-1),k+k*q), r2; int R=k+k*q,C=1+k*(rmin-1); r2=R<=m&&C<=n&&(n-1)+R+u(m-R,n-C)>=E;
    if(r1||r2){fprintf(stderr,"warning: degree cap %d not justified\n",cap); if(!getenv("NOCAP")) return 6;} }
  vector<int> l;
  for(int r=rmin;r<=cap;r++) recRow(r,r-1,cap,l,0,single(true,r));
  fprintf(stderr,"rowtypes %zu\n",Rw.size());
  for(int e=cmin;e<=cap;e++) recCol(e,e-1,0,l,0,0,single(false,e));
  fprintf(stderr,"rowtypes %zu coltypes %zu\n",Rw.size(),Cl.size());
  for(int d0=lo;d0<=hi;d0++) recRoot(d0,d0,0,l,1,d0,0,single(true,d0));
  map<int,long>q; for(auto&h:H)q[h.first.first]+=h.second;
  for(auto&k:q){fprintf(stderr," d0=%d: %ld :",k.first,k.second);for(auto&h:H)if(h.first.first==k.first)fprintf(stderr," C%d:%ld",h.first.second,h.second);fputs("\n",stderr);}
  fprintf(stderr,"total %ld\n",cnt);
}
