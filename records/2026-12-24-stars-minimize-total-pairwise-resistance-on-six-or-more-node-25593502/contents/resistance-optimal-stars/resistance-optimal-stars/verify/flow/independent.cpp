// Independent all-order checker. No graph database, polynomial package or
// input files. Compile with clang++ -std=c++17 -O3 -pthread.
// Enumerate edges by first appearance of their vertices. Use Gram minors
// and count assignments of distinguishable linear factors to monomials.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using std::array;
using std::vector;
using i64=std::int64_t;
using u32=std::uint32_t;
constexpr int M=8,N=6,DEG=11;
using Order=array<unsigned char,M>;
using Mono=array<int,M>;
void require(bool ok,const char *what){ if(!ok) throw std::runtime_error(what); }
int choose[DEG+1][DEG+1];

struct Check {
    const int n,m,K,D;
    vector<int> a,b;
    int edge[N][N]{};
    vector<int> gram;
    vector<Order> orders;
    vector<int> sub;
    vector<Mono> mon;
    vector<vector<int>> feature;
    vector<int> strict;
    int pure=-1;
    i64 bound=0;
    explicit Check(int n_,int m_):n(n_),m(m_),K(n==4?80:n==5?250:625),D(2*n-1) {
        require(4<=n && n<=N && m>=n && m<=2*n-4,"range");
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
            edge[i][j]=int(a.size());a.push_back(i);b.push_back(j);
        }
        // det of the Gram matrix of selected signed incidence columns
        gram.resize(1u<<a.size());
        for(int mask=0;mask<int(gram.size());mask++) {
            int k=__builtin_popcount(mask);
            if(k!=n-2 && k!=n-1)continue;
            int ids[N],p[N],h=0;
            for(int s=mask;s;s&=s-1){ids[h]=__builtin_ctz(s);p[h]=h;++h;}
            int det=0;
            do {
                int term=1;
                for(int i=0;i<k;i++){
                    int s=ids[i],t=ids[p[i]];
                    term*= (a[s]==a[t])+(b[s]==b[t])-(a[s]==b[t])-(b[s]==a[t]);
                    for(int j=0;j<i;j++)if(p[j]>p[i])term=-term;
                }
                det+=term;
            } while(std::next_permutation(p,p+k));
            if(k==n-1){
                require(det==0 || det==n,"tree minor");
                gram[mask]=-K*(det/n);
            } else {
                require(0<=det && det<=n*n/4,"two-component minor");
                gram[mask]=det;
            }
        }
    }
    // A pair first seen together is named in order of its next appearance.
    // Its higher label is locked until the lower one is encountered again.
    void enumerate(int s,int v,int locked,u32 used,Order &ord) {
        if(v+2*(m-s)<n)return;
        if(s==m) {
            if(v!=n || locked)return;
            u32 reached=1;
            for(int pass=0;pass<n;pass++) for(int j=0;j<m;j++) {
                u32 w=(1u<<a[ord[j]])|(1u<<b[ord[j]]);
                if(w&reached)reached|=w;
            }
            if(reached==(1u<<n)-1)orders.push_back(ord);
            return;
        }
        for(int i=0;i<std::min(n,v+1);i++){
            if(locked&(1<<i)) continue;
            int upper=(i==v?v+2:v+1);
            for(int j=i+1;j<std::min(n,upper);j++){
                if(locked&(1<<j))continue;
                int e=edge[i][j];
                if(used&(1u<<e))continue;
                ord[s]=static_cast<unsigned char>(e);
                int left=locked&~((2<<i)|(2<<j));
                if(i==v)left|=1<<j;
                enumerate(s+1,std::max(v,j+1),left,used|(1u<<e),ord);
            }
        }
    }
    void compositions(int j,int left,Mono &u) {
        if(j==m-1) {
            u[j]=left;
            if(left==D)pure=int(mon.size());
            if(left==D-2 && *std::max_element(u.begin(),u.begin()+j)==2) strict.push_back(int(mon.size()));
            mon.push_back(u);
        } else {
            for(int i=0;i<=left;i++){u[j]=i;compositions(j+1,left-i,u);}
        }
    }
    int ways(int mask,const Mono &u,int f,int g)const{
        // x_0 * x_f x_g * product_{j in mask} x_j^2, with f=g=m
        // meaning no extra pair. Eligible factors may use any later index.
        int eligible=1,count=1;
        for(int j=0;j<m;++j){
            eligible+=2*((mask>>j)&1)+(f==j)+(g==j);
            if(eligible<u[j])return 0;
            count*=choose[eligible][u[j]];
            eligible-=u[j];
        }
        return count;
    }
    void build() {
        Mono u{};compositions(0,D,u);
        require(pure>=0 && int(strict.size())==m-1,"distinguished exponents");
        vector<i64> abs_bound(mon.size());
        for(int mask=0;mask<(1<<m);mask++){
            int k=__builtin_popcount(mask);
            if(k!=n-1 && k!=n-2)continue;
            sub.push_back(mask);
            vector<int> row;
            for(size_t col=0;col<mon.size();col++){
                i64 val=0;
                if(k==n-1)val=ways(mask,mon[col],m,m);
                else for(int i=0;i<m;i++)for(int j=i;j<m;j++)
                    val+=i64(1+(j!=i))*ways(mask,mon[col],i,j);
                require(0<=val && val<INT32_MAX,"feature overflow");
                row.push_back(int(val));
                abs_bound[col]+=(k==n-1?K:n*n/4)*val;
            }
            feature.push_back(std::move(row));
        }
        bound=*std::max_element(abs_bound.begin(),abs_bound.end());
        require(bound>0 && bound<INT64_MAX/2,"accumulation overflow");
    }
    bool winning(const Order &o)const{
        if(n==6 || m!=n)return false;
        int degree[N]{};
        for(int j=0;j<m;j++){degree[a[o[j]]]++;degree[b[o[j]]]++;}
        return std::all_of(degree,degree+n,[](int v){return v==2;});
    }
    template<typename T>
    void verify(size_t start,size_t end)const{
        constexpr int BLOCK=384;
        // Gram coefficients once per order, then integer linear combinations.
        vector<vector<std::pair<int,int>>> coeff(end-start);
        for(size_t i=start;i<end;i++) {
            const auto &o=orders[i];
            for(int j=0;j<int(sub.size());j++){
                int mask=0;
                for(int s=sub[j];s;s&=s-1)mask|=1<<o[__builtin_ctz(s)];
                if(gram[mask])coeff[i-start].emplace_back(j,gram[mask]);
            }
        }
        for(int base=0;base<int(mon.size());base+=BLOCK){
            int stop=std::min(BLOCK,int(mon.size())-base);
            for(size_t i=start;i<end;i++) {
                alignas(64) T z[BLOCK]{};
                for(auto [j,val]:coeff[i-start]){
                    const int *row=feature[j].data()+base;
                    for(int h=0;h<stop;h++)z[h]+=T(val)*row[h];
                }
                require(*std::min_element(z,z+stop)>=0,"negative coefficient");
                if(base<=pure && pure<base+stop)
                    require((z[pure-base]==0)==winning(orders[i]),"pure coefficient");
                if(n<=5 && m==n && winning(orders[i])) for(int j:strict)
                    if(base<=j && j<base+stop)require(z[j-base]>0,"cycle rigidity");
            }
        }
    }
    void run(const std::string &dir,bool resume) {
        auto started=std::chrono::steady_clock::now();
        Order o{};enumerate(0,0,0,0,o);build();
        std::cout<<"begin "<<n<<" "<<m<<" "<<orders.size()<<" "<<mon.size()<<" bound "<<bound<<std::endl;
        std::atomic<size_t> next{0},finished{0};
        vector<std::thread> pool;
        constexpr size_t batch=512;
        for(int worker=0;worker<16;worker++){
            pool.emplace_back([&](){
                for(;;){
                    size_t from=next.fetch_add(batch);
                    if(from>=orders.size())break;
                    size_t to=std::min(from+batch,orders.size());
                    auto name=dir+"/"+std::to_string(n)+"-"+std::to_string(m)+"-"+std::to_string(from);
                    if(resume && std::ifstream(name).good()){
                        size_t value=0;
                        std::ifstream(name)>>value;
                        require(value==to-from,"broken checkpoint");
                    } else {
                        if(bound<=INT32_MAX)verify<int>(from,to);
                        else verify<i64>(from,to);
                        if(!dir.empty()){
                            std::ofstream f(name+".tmp");
                            f<<to-from<<'\n';f.close();
                            require(f.good() && std::rename((name+".tmp").c_str(),name.c_str())==0,"checkpoint");
                        }
                    }
                    finished+=to-from;
                }
            });
        }
        for(auto &t:pool)t.join();
        require(finished==orders.size() && finished>0,"coverage");
        auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
        std::cout<<"done "<<n<<" "<<m<<" "<<finished<<" "<<(resume?"resumed":"fresh")<<" "<<sec<<std::endl;
    }
};
int main(int argc,char**argv) {
    for(int j=0;j<=DEG;++j){
        choose[j][0]=choose[j][j]=1;
        for(int k=1;k<j;k++)choose[j][k]=choose[j-1][k]+choose[j-1][k-1];
    }
    if(argc<3 || argc>5)return 2;
    Check(std::atoi(argv[1]),std::atoi(argv[2])).run(argc>=4?argv[3]:"",argc==5 && std::string(argv[4])=="--resume");
}
