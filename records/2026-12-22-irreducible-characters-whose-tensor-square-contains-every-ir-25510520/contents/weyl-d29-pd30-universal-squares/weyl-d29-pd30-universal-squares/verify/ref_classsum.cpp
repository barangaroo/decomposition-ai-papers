// Referee's independent exact recomputation (GMP big integers, no modular arithmetic).
// M_j(alpha,beta;gamma,delta) * L = sum_{lam |- n-2j, kap |- 2j} chi^gamma(lam) T(lam,kap) chi^delta(kap),
// T(lam,kap) = sum_{r1 u r4 = lam, r2 u r3 = kap} cs(r1)cs(r2)cs(r3)cs(r4)
//              chi^a(r1 u r2) chi^a(r1 u r3) chi^b(r3 u r4) chi^b(r2 u r4),  L = (a-j)! (j!)^2 (b-j)!
// r1 |- a-j (block 00), r2 |- j (01), r3 |- j (10), r4 |- b-j (11). Derived by the referee from Mackey.
// S_N character tables by forward border-strip (bead) dynamic programming.
#include <gmpxx.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
#include <algorithm>
#include <string>
#include <chrono>
typedef std::vector<int> P;
static void die(const char*m){fprintf(stderr,"FAIL %s\n",m);exit(2);}
static void gen(int n,int mx,P&c,std::vector<P>&o){if(!n){o.push_back(c);return;}for(int f=std::min(n,mx);f>=1;--f){c.push_back(f);gen(n-f,f,c,o);c.pop_back();}}
struct Tab{int n;std::vector<P> parts;std::map<P,int> idx;std::vector<std::vector<int64_t>> X;std::vector<mpz_class> cs;};
static std::map<int,Tab*> cache;
static P mask2part(uint64_t m,int L){P p;int i=0;for(int pos=63;pos>=0;--pos)if(m>>pos&1ULL){int v=pos-(L-1-i);if(v>0)p.push_back(v);++i;}return p;}
static Tab* table(int n){
  if(cache.count(n))return cache[n];
  Tab*T=new Tab;T->n=n;P c;gen(n,n,c,T->parts);int k=T->parts.size();
  for(int i=0;i<k;i++)T->idx[T->parts[i]]=i;
  T->X.assign(k,std::vector<int64_t>(k,0));
  int L=std::max(n,1); if(2*L>64)die("too big");
  uint64_t m0=(L==64)?~0ULL:((1ULL<<L)-1);
  for(int col=0;col<k;col++){
    std::unordered_map<uint64_t,int64_t> cur;cur[m0]=1;
    for(int part:T->parts[col]){
      std::unordered_map<uint64_t,int64_t> nx;
      for(auto&kv:cur){uint64_t m=kv.first;
        for(int x=0;x<64;x++)if(m>>x&1ULL){int y=x+part;if(y>=64)continue;if(m>>y&1ULL)continue;
          uint64_t between=(part>1)?((m>>(x+1))&((1ULL<<(part-1))-1)):0;int s=__builtin_popcountll(between)&1;
          uint64_t nm=m^(1ULL<<x)^(1ULL<<y);nx[nm]+= s?-kv.second:kv.second;}}
      cur.swap(nx);}
    for(auto&kv:cur){if(!kv.second)continue;P p=mask2part(kv.first,L);auto it=T->idx.find(p);if(it==T->idx.end())die("shape");T->X[it->second][col]=kv.second;}
  }
  // class sizes n!/z
  T->cs.resize(k);mpz_class fn=1;for(int i=2;i<=n;i++)fn*=i;
  for(int c2=0;c2<k;c2++){mpz_class z=1;std::map<int,int>mult;for(int v:T->parts[c2]){z*=v;mult[v]++;}for(auto&kv:mult)for(int t=2;t<=kv.second;t++)z*=t;
    if(fn%z!=0)die("z");T->cs[c2]=fn/z;}
  // sanity: column orthogonality sum_i X[i][c]^2 = z_c, first-col degrees squared sum = n!
  for(int c2=0;c2<k;c2++){mpz_class s=0;for(int i=0;i<k;i++)s+=mpz_class((long)T->X[i][c2])*mpz_class((long)T->X[i][c2]);if(s*T->cs[c2]!=fn)die("colnorm");}
  cache[n]=T;return T;}
static P merge(const P&a,const P&b){P r(a);r.insert(r.end(),b.begin(),b.end());std::sort(r.rbegin(),r.rend());return r;}
static int64_t chi(Tab*T,const P&lam,const P&mu){return T->X[T->idx.at(lam)][T->idx.at(mu)];}
int main(int argc,char**argv){
  // usage: ref alpha beta maxj   (partitions as comma lists)  [dumpj]
  auto parse=[](const char*s){P p;std::string t(s);size_t i=0;while(i<t.size()){size_t j=t.find(',',i);if(j==std::string::npos)j=t.size();p.push_back(atoi(t.substr(i,j-i).c_str()));i=j+1;}return p;};
  P al=parse(argv[1]),be=parse(argv[2]);int maxj=atoi(argv[3]);int dumpj=argc>4?atoi(argv[4]):-1;
  int a=0,b=0;for(int v:al)a+=v;for(int v:be)b+=v;int n=a+b;
  Tab*TA=table(a);Tab*TB=table(b);
  long long total=0,zeros=0;mpz_class grand=0;auto t0=std::chrono::steady_clock::now();
  for(int j=0;j<=maxj;j++){
    Tab*T0=table(a-j);Tab*T1=table(j);Tab*T3=table(b-j);Tab*TG=table(n-2*j);Tab*TD=table(2*j);
    int ng=TG->parts.size(),nd=TD->parts.size();
    std::map<std::pair<int,int>,mpz_class> Tm;
    for(size_t r1=0;r1<T0->parts.size();r1++)for(size_t r4=0;r4<T3->parts.size();r4++){
      int lam=TG->idx.at(merge(T0->parts[r1],T3->parts[r4]));
      for(size_t r2=0;r2<T1->parts.size();r2++){
        int64_t x12=chi(TA,al,merge(T0->parts[r1],T1->parts[r2])); if(!x12)continue;
        int64_t y24=chi(TB,be,merge(T1->parts[r2],T3->parts[r4])); if(!y24)continue;
        for(size_t r3=0;r3<T1->parts.size();r3++){
          int64_t x13=chi(TA,al,merge(T0->parts[r1],T1->parts[r3])); if(!x13)continue;
          int64_t y34=chi(TB,be,merge(T1->parts[r3],T3->parts[r4])); if(!y34)continue;
          int kap=TD->idx.at(merge(T1->parts[r2],T1->parts[r3]));
          mpz_class v=T0->cs[r1]*T1->cs[r2]*T1->cs[r3]*T3->cs[r4];
          v*=mpz_class((long)x12);v*=mpz_class((long)x13);v*=mpz_class((long)y24);v*=mpz_class((long)y34);
          Tm[{lam,kap}]+=v;}}}
    // U(lam,delta) = sum_kap T(lam,kap) chi^delta(kap)
    std::map<int,std::vector<mpz_class>> U;
    for(auto&kv:Tm){if(kv.second==0)continue;auto&u=U[kv.first.first];if(u.empty())u.assign(nd,0);
      for(int d=0;d<nd;d++){int64_t x=TD->X[d][kv.first.second];if(x)u[d]+=kv.second*mpz_class((long)x);}}
    mpz_class Lden=1;for(int i=2;i<=a-j;i++)Lden*=i;for(int i=2;i<=b-j;i++)Lden*=i;mpz_class fj=1;for(int i=2;i<=j;i++)fj*=i;Lden*=fj*fj;
    long long zj=0;mpz_class minv=-1,sumj=0;
    std::vector<mpz_class> acc(nd);
    for(int g=0;g<ng;g++){
      for(int d=0;d<nd;d++)acc[d]=0;
      for(auto&kv:U){int64_t x=TG->X[g][kv.first];if(!x)continue;mpz_class xm((long)x);for(int d=0;d<nd;d++)if(kv.second[d]!=0)acc[d]+=xm*kv.second[d];}
      for(int d=0;d<nd;d++){if(acc[d]%Lden!=0)die("divisibility");mpz_class M=acc[d]/Lden;if(M<0)die("negative");
        if(M==0){zj++;fprintf(stdout,"ZERO j=%d gamma_idx=%d delta_idx=%d\n",j,g,d);}
        if(minv<0||M<minv)minv=M;sumj+=M;
        if(j==dumpj||dumpj==-2){printf("VAL %d",j);for(int v:TG->parts[g])printf(" %d",v);printf(" |");for(int v:TD->parts[d])printf(" %d",v);printf(" = %s\n",M.get_str().c_str());}}
    }
    total+=(long long)ng*nd;zeros+=zj;grand+=sumj;
    double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    printf("j=%d targets=%lld zeros=%lld min=%s sum=%s (%.1fs)\n",j,(long long)ng*nd,zj,minv.get_str().c_str(),sumj.get_str().c_str(),sec);fflush(stdout);
  }
  printf("TOTAL targets=%lld zeros=%lld summult=%s\n",total,zeros,grand.get_str().c_str());
  return zeros?1:0;}
