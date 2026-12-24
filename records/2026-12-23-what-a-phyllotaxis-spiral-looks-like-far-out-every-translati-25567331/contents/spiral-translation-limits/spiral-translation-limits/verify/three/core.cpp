// Sufficient recursive covering for two normalized Moebius images of K_3.
// Fixed-point bounds in [0,U]. All multiplication uses signed 64 bits.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <limits>
#include <stdexcept>
#include <thread>
#include <string>
#include <vector>
#include <mutex>
using Int=std::int64_t;
using std::vector;
constexpr Int U=Int(1)<<29;
constexpr int levels=5, threads=16;
constexpr int Low=1,High=3, Den=8; // r in [1/8,3/8]
constexpr int trim=1,trimden=8, ratio=3;
struct I{Int a,b;};
struct Cell{I r,s,q;int flip,depth;};
struct Cut{I x,w;int layer,id;};
struct Band{I left,right;int layer,id;};
constexpr Int down(Int a,Int b){return a/b;}
constexpr Int up(Int a,Int b){return (a+b-1)/b;}
constexpr Int mul(Int a,Int b){return a*b/U;}
constexpr Int sup(Int a,Int b){return up(a*b,U);}
void require(bool b,const char* what){if(!b)throw std::runtime_error(what);}
std::array<vector<Band>,levels+1> words;
I endpoint(bool top,int depth,int code){
    // l=(sqrt(21)-3)/6, M=3l.
    constexpr Int l=141606476;
    require((6*l+3*U)*(6*l+3*U)<21*U*U && (6*l+6+3*U)*(6*l+6+3*U)>21*U*U,"quadratic bracket");
    I x=top?I{3*l,3*l+3}:I{l,l+1};
    for(int k=0;k<depth;k++){
        const Int digit=1+code%3;code/=3;
        x=I{down(U*U,digit*U+x.b),up(U*U,digit*U+x.a)};
    }
    return I{down(U*std::max<Int>(0,x.a-l-1),2*l+2),std::min(U,up(U*(x.b-l),2*l))};
}
void make_words(){
    int count=1;
    words[0].push_back({{0,0},{U,U},0,1});
    for(int d=1;d<=levels;++d){
        count*=3;
        for(int j=0;j<count;++j){
            I a=endpoint(d%2,d,j),b=endpoint(!(d%2),d,j);
            require(a.a<=a.b && a.b<b.a && b.a<=b.b,"endpoints");
            int code=1,place=count/3;
            for(int k=0;k<d;++k){code=4*code+1+(j/place)%3;place/=3;}
            words[d].push_back({a,b,d,code});
        }
    }
}
Int low_image(Int x,Int r){return down(x*(U+r),U+sup(x,r));}
Int high_image(Int x,Int r){return std::min(U,up(x*(U+r),U+mul(x,r)));}
Cut project(const Band& v,I r,bool flip){
    if(v.layer==0)return {{trim*U/trimden,U-trim*U/trimden},{U,U},0,1};
    const Int a=v.left.a,b=v.left.b,c=v.right.a,d=v.right.b;
    const Int L=up((trimden-trim)*high_image(b,r.b)+trim*high_image(d,r.b),trimden);
    const Int R=down(trim*low_image(a,r.a)+(trimden-trim)*low_image(c,r.a),trimden);
    I x=flip?I{U-R,U-L}:I{L,R};
    const Int minw=down((c-b)*(U+r.a),sup(U+sup(r.b,b),U+sup(r.b,c)));
    const Int maxw=up((d-a)*(U+r.b),mul(U+mul(r.a,a),U+mul(r.a,d)));
    return {x,{minw,maxw},v.layer,v.id};
}
struct Stats{
    std::uint64_t visited=0,proofs=0,missing=0,pairtests=0;
    std::array<std::uint64_t,30> hits{};
    std::array<std::uint64_t,levels+1> sizes{};
    Cell first{};
    I gap{};
};
struct Sweep{
    int depth,cap;
    Stats stats;
    std::ofstream trail;
    void record(int code){
        if(trail.is_open()){
            trail.put(static_cast<char>(code&255));
            trail.put(static_cast<char>(code>>8));
        }
    }
    // Subtract the inner sum of already trimmed cylinders from unproved targets.
    void take(const Cut& x,const Cut& y,I q,vector<I>& gaps){
        if( ratio*(U-q.b)*x.w.a<q.b*y.w.b || ratio*q.a*y.w.a<(U-q.a)*x.w.b)return;
        Int lo=up((U-q.a)*x.x.a+q.a*y.x.a, U);
        if(y.x.a>x.x.a)lo=up((U-q.b)*x.x.a+q.b*y.x.a,U);
        Int hi=down((U-q.a)*x.x.b+q.a*y.x.b,U);
        if(y.x.b<x.x.b)hi=down((U-q.b)*x.x.b+q.b*y.x.b,U);
        if(hi<=lo)return;
        ++stats.pairtests;
        bool used=false;
        for(int j=int(gaps.size())-1;j>=0;j--){
            I g=gaps[j];
            if(hi<=g.a || lo>=g.b)continue;
            if(!used){record(x.id);record(y.id);used=true;}
            if(lo<=g.a){
                if(hi>=g.b){gaps[j]=gaps.back();gaps.pop_back();}
                else gaps[j].a=hi;
            }else{
                gaps[j].b=lo;
                if(hi<g.b)gaps.push_back({hi,g.b});
            }
        }
    }
    bool cover(const Cell& box,vector<I>& gaps,int maxlen){
        // Add pairs in order of their maximum word length.
        std::array<Cut,365> X,Y;
        int num=0;
        for(int d=0;d<=maxlen;++d){
            int old=num;
            for(auto v:words[d]){
                X[num]=project(v,box.r,false);
                Y[num]=project(v,box.s,box.flip);
                num++;
            }
            if(!d)continue;
            for(int i=0;i<num;++i){
                int start=i<old?old:0;
                for(int j=start;j<num;++j){
                    take(X[i],Y[j],box.q,gaps);
                    if(gaps.empty()){stats.sizes[d]++;return true;}
                }
            }
        }
        return false;
    }
    static I half(I a,int b){
        Int m=(a.a+a.b)/2;
        return b?I{m,a.b}:I{a.a,m};
    }
    void search(Cell box,vector<I> gaps){
        stats.visited++;
        int k=box.depth;
        int active=std::min(cap,2+k/2);
        if(cover(box,gaps,active)){
            stats.proofs++;stats.hits[k]++;record(0);return;
        }
        if(k==depth){
            if(!stats.missing){stats.first=box;stats.gap=gaps[0];}
            stats.missing++;return;
        }
        record(65535);
        for(int j=0;j<8;++j)
            search({half(box.r,j&1),half(box.s,j&2),half(box.q,j&4),box.flip,k+1},gaps);
    }
};
void edge_test(int cap,int depth,const std::string& dir){
    Sweep s{};
    s.cap=cap;s.depth=depth;
    if(!dir.empty())s.trail.open(dir+"/edge.bin",std::ios::binary);
    Cell box{{129*U/1000,up(131*U,1000)},{129*U/1000,up(131*U,1000)},
              {390*U/1000,up(392*U,1000)},0,2};
    s.search(box,{{7*U/8,up(99*U,100)}});
    if(!dir.empty()){s.trail.close();require(s.trail.good(),"edge trail");}
    auto& st=s.stats;
    std::cout<<"edge "<<st.visited<<" leaves "<<st.proofs<<" missed "<<st.missing<<std::endl;
    require(!st.missing && 8*st.proofs==7*st.visited+1,"edge");
}
int main(int argc,char**argv){
    if(argc<3 || argc>4)return 2;
    int depth=std::atoi(argv[1]),cap=std::atoi(argv[2]);
    require(depth>=2 && depth<=20 && cap>=2 && cap<=levels,"limits");
    make_words();
    auto start=std::chrono::steady_clock::now();
    std::atomic<int> next{0};
    vector<Sweep> jobs(128);
    vector<std::thread> pool;
    for(int t=0;t<threads;t++)pool.emplace_back([&](){
        while(true){
            int task=next++;
            if(task>=128)break;
            auto& s=jobs[task];s.depth=depth;s.cap=cap;
            if(argc>3)s.trail.open(std::string(argv[3])+"/core-"+std::to_string(task)+".bin",std::ios::binary);
            auto quarter=[](Int a,Int b,int j){return I{a+(b-a)*j/4,a+(b-a)*(j+1)/4};};
            s.search({quarter(Low*U/Den,High*U/Den,task%4),quarter(Low*U/Den,High*U/Den,task/4%4),
                      quarter(U/4,U/2,task/16%4),task/64,2},{{trim*U/trimden,U-trim*U/trimden}});
            if(argc>3){
                s.trail.close();require(s.trail.good(),"core trail");
                std::string name=std::string(argv[3])+"/"+std::to_string(task)+".txt";
                std::ofstream f(name+".tmp");
                f<<s.stats.visited<<" "<<s.stats.proofs<<" "<<s.stats.missing<<" "<<s.stats.pairtests<<"\n";
                f.close();
                require(f.good() && std::rename((name+".tmp").c_str(),name.c_str())==0,"checkpoint");
            }
        }
    });
    for(auto& t:pool)t.join();
    Stats a;
    for(auto& s:jobs){
        auto st=s.stats;
        if(!a.missing && st.missing){a.first=st.first;a.gap=st.gap;}
        a.visited+=st.visited;a.proofs+=st.proofs;a.missing+=st.missing;a.pairtests+=st.pairtests;
        for(int j=0;j<=depth;++j)a.hits[j]+=st.hits[j];
        for(int j=0;j<=cap;++j)a.sizes[j]+=st.sizes[j];
    }
    std::cout<<"total "<<a.visited<<" proved "<<a.proofs<<" missed "<<a.missing<<" pairs "<<a.pairtests<<"\n";
    if(a.missing){
        auto f=a.first;
        std::cout<<"first "<<f.flip;
        for(auto i:{f.r,f.s,f.q,a.gap})std::cout<<" ["<<i.a<<","<<i.b<<"]";
        std::cout<<"\n";
    }
    std::cout<<"depth";
    for(int j=2;j<=depth;++j)std::cout<<" "<<a.hits[j];
    std::cout<<" words";
    for(int j=1;j<=cap;++j)std::cout<<" "<<a.sizes[j];
    std::cout<<"\nseconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
    require(a.proofs+a.missing>0 && 8*(a.proofs+a.missing)==7*a.visited+128,"volume");
    require(a.missing==0,"uncovered configurations");
    edge_test(cap,depth,argc>3?argv[3]:"");
    return 0;
}
