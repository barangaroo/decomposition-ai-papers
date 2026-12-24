// Rational enclosure of cylinder endpoints, using 64-bit integers and 128-bit products.
#include <vector>
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <fstream>
#include <atomic>
#include <thread>
#include <string>
#include <iostream>
#include <array>
#include <chrono>
using i64=std::int64_t;
using big=__int128_t;
using std::vector;
constexpr i64 U=1000000000000LL,step=U/1000;
constexpr i64 l=263762615825LL; // floor of (sqrt(21)-3)/6 times U
struct I{i64 a,b;};
void require(bool ok,const char* msg){if(!ok)throw std::logic_error(msg);}
i64 L(i64 a,i64 b,i64 c=U){return i64(big(a)*b/c);}
i64 H(i64 a,i64 b,i64 c=U){return i64((big(a)*b+c-1)/c);}
struct Word{I left,right;int depth,id;};
vector<Word> pool;
void make(int cap){
    require(big(6*l+3*U)*(6*l+3*U)<big(21)*U*U && big(6*l+6+3*U)*(6*l+6+3*U)>big(21)*U*U,"l");
    int count=1;
    for(int d=1;d<=cap;d++){
        count*=3;
        for(int id=0;id<count;id++){
            int v=id;
            I a{l,l+1},b{3*l,3*l+3};
            vector<int> word;
            for(int j=0;j<d;j++){
                int i=v%3+1;v/=3;word.push_back(i);
                I x{L(U,U,i*U+b.b),H(U,U,i*U+b.a)};
                b={L(U,U,i*U+a.b),H(U,U,i*U+a.a)};a=x;
            }
            require(0<=a.a && a.a<=a.b && a.b<b.a && b.a<=b.b && b.b<=U,"endpoints");
            require(2*(b.a-a.b)>=b.b-a.a,"width bracket");
            I c{0,2*U};
            for(auto it=word.rbegin();it!=word.rend();++it)
                c={L(U,U,*it*U+c.b),H(U,U,*it*U+c.a)};
            // Both x and -v/(B+y) have initial denominator slopes in [0,2].
            i64 rmin=L(2*l,c.a,U+H(l+1,c.a));
            i64 rmax=H(2*l+2,c.b,U+L(l,c.b));
            if(8*rmin>=U && 8*rmax<=3*U){
                int code=1;
                for(auto it=word.rbegin();it!=word.rend();++it)code=4*code+*it;
                pool.push_back({a,b,d,code});
            }
        }
    }
    std::sort(pool.begin(),pool.end(),[](auto x,auto y){
        i64 a=x.right.b-x.left.a,b=y.right.b-y.left.a;
        return a==b?x.id<y.id:a>b;
    });
}
struct Stats{
    int cap,maxDepth;
    std::ofstream trail;
    std::int64_t tested=0,accepted=0,rejected=0,calls=0;
    I firstH{},firstGap{};
    std::array<i64,25> depth{},word{};
    void verify(I h,vector<I> gaps,int d){
        ++tested;
        i64 end=(h.b<=step?5*U-step:5*U)+H(h.b,h.b);
        for(int i=int(gaps.size())-1;i>=0;--i) {
            gaps[i].b=std::min(gaps[i].b,end);
            if(gaps[i].b<=gaps[i].a){gaps[i]=gaps.back();gaps.pop_back();}
        }
        if(gaps.empty()){accepted++;depth[d]++;trail<<"L\n";return;}
        const i64 width=h.b-h.a;
        int use=std::min(cap,2+(width*24<=U)+(width*700<=U)+(width*7500<=U)+(width*120000<=U)+(width*2000000<=U));
        for(auto [k,j] : {std::pair<int,int>{3,1},{2,1},{2,0},{1,0},{3,2},{3,0}}){
            const i64 A=j*U, B=(k-j)*U;
            auto large=[](i64 a,i64 b,i64 h){return H(a+h,b-h)+H(h,h);};
            auto small=[](i64 a,i64 b,i64 h){return L(a+h,b-h)+L(h,h);};
            auto miss=[&](i64 a,i64 b,i64 c,i64 d){
                i64 lo=std::min(small(a,b,h.a),small(a,b,h.b));
                i64 hi=std::max(large(c,d,h.a),large(c,d,h.b));
                for(auto z:gaps)if(z.a<hi && z.b>lo)return false;
                return true;
            };
            if(miss(A+l,B+l,A+3*l+3,B+3*l+3))continue;
            for(auto& x:pool){
                if(x.depth>use)continue;
                if(miss(A+x.left.a,B+l,A+x.right.b,B+3*l+3))continue;
                const i64 xl=A+H(7*x.left.b+x.right.b,1,8);
                const i64 xu=A+L(7*x.right.a+x.left.a,1,8);
                const i64 dx=x.right.b-x.left.a, dxlo=x.right.a-x.left.b;
                for(auto& y:pool){
                    const i64 dy=y.right.b-y.left.a, dylo=y.right.a-y.left.b;
                    if(dx>20*dy)break;
                    if(y.depth>use || dy>20*dx)continue;
                    if(miss(A+x.left.a,B+y.left.a,A+x.right.b,B+y.right.b))continue;
                    ++calls;
                    // Width restrictions include a worst-case shift for the full shear interval.
                    i64 lowEligible=H(dx,H(B-h.a+y.left.b,B-h.a+y.right.b),3*dylo)+H(h.b,h.b);
                    i64 highEligible=L(3*dxlo,L(B-h.b+y.left.a,B-h.b+y.right.a),dy)+L(h.a,h.a);
                    if(highEligible<U || lowEligible>6*U || lowEligible>=highEligible)continue;
                    i64 yl=B+H(7*y.left.b+y.right.b,1,8);
                    i64 yu=B+L(7*y.right.a+y.left.a,1,8)-H(dy,dy,8*(B-h.b+y.left.a));
                    i64 lo=std::max({lowEligible,H(xl+h.a,yl-h.a)+H(h.a,h.a),
                                             H(xl+h.b,yl-h.b)+H(h.b,h.b)});
                    i64 hi=std::min({highEligible,L(xu+h.a,yu-h.a)+L(h.a,h.a),
                                               L(xu+h.b,yu-h.b)+L(h.b,h.b)});
                    if(hi<=lo)continue;
                    bool used=false;
                    for(int g=int(gaps.size())-1;g>=0;g--){
                        auto interval=gaps[g];
                        if(hi<=interval.a || lo>=interval.b)continue;
                        if(!used){trail<<k<<' '<<j<<' '<<x.id<<' '<<y.id<<'\n';used=true;}
                        if(lo<=interval.a){
                            if(hi<interval.b)gaps[g].a=hi;
                            else{gaps[g]=gaps.back();gaps.pop_back();}
                        }else{
                            gaps[g].b=lo;
                            if(hi<interval.b)gaps.push_back({hi,interval.b});
                        }
                    }
                    if(gaps.empty()){accepted++;depth[d]++;word[use]++;trail<<"L\n";return;}
                }
            }
        }
        if(d>=maxDepth){
            if(!rejected){firstH=h;firstGap=gaps[0];}
            rejected++;return;
        }
        trail<<"S\n";
        auto mid=(h.a+h.b)/2;
        verify({h.a,mid},gaps,d+1);
        verify({mid,h.b},gaps,d+1);
    }
};
int main(int argc,char** argv){
    if(argc<3)return 2;
    int cap=std::atoi(argv[1]),n=std::atoi(argv[2]);
    require(2<=cap && cap<=7 && 1<=n && n<23,"range");
    auto t0=std::chrono::steady_clock::now();
    make(cap);
    Stats s{};s.cap=cap;s.maxDepth=n;
    vector<std::thread> workers;std::atomic<int> next{0};
    constexpr int shards=128;
    std::array<Stats,shards> group{};
    for(int thread=0;thread<16;thread++){
        workers.emplace_back([&](){
            while(true){
                int id=next++;if(id>=shards)break;
                auto& task=group[id];task.cap=cap;task.maxDepth=n;
                i64 left=id<shards/2?0:step;
                i64 span=id<shards/2?step:U/2-step;
                int part=id%(shards/2);
                I range{left+span*part/(shards/2),left+span*(part+1)/(shards/2)};
                i64 end=(left?5*U:5*U-step)+H(range.b,range.b);
                if(argc>3)task.trail.open(std::string(argv[3])+"/bulk-"+std::to_string(id)+".txt");
                task.verify(range,{{U,end}},0);
                if(argc>3){
                    task.trail.close();require(task.trail.good(),"bulk trail");
                    auto name=std::string(argv[3])+"/"+std::to_string(id)+".txt";
                    std::ofstream f(name+".tmp");
                    f<<range.a<<" "<<range.b<<" "<<task.accepted<<" "<<task.rejected<<" "<<task.calls<<"\n";
                    f.close();
                    require(f.good() && std::rename((name+".tmp").c_str(),name.c_str())==0,"checkpoint");
                }
            }
        });
    }
    for(auto& t:workers)t.join();
    for(auto& g:group){
        if(!s.rejected && g.rejected){s.firstH=g.firstH;s.firstGap=g.firstGap;}
        s.rejected+=g.rejected;s.tested+=g.tested;s.accepted+=g.accepted;s.calls+=g.calls;
        for(int j=0;j<=n;j++)s.depth[j]+=g.depth[j];
    }
    std::cout<<"words "<<pool.size()<<" boxes "<<s.tested<<" resolved "<<s.accepted<<" failed "<<s.rejected<<" trials "<<s.calls<<std::endl;
    if(s.rejected)std::cout<<s.firstH.a<<" "<<s.firstH.b<<" gap "<<s.firstGap.a<<" "<<s.firstGap.b<<std::endl;
    std::cout<<"depth";
    for(int j=0;j<=n;j++)std::cout<<" "<<s.depth[j];
    std::cout<<"\nseconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<std::endl;
    require(s.tested==2*(s.accepted+s.rejected)-shards,"coverage");
    require(!s.rejected,"uncovered shear");
    return 0;
}
