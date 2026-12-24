// Standalone certificate reader. It accepts arbitrary lists of word pairs,
// verifying the sorted interval union at each leaf. No search code included.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
#include <thread>
#include <vector>
using z=std::int64_t;
using wide=__int128_t;
using span=std::pair<z,z>;
using std::vector;
constexpr z Q=z(1)<<46;  // proof precision
constexpr z P=z(1)<<29;  // endpoints used to specify the subdivision
constexpr z scale=Q/P;
z floorq(wide a,z b){return z(a/b);}
z ceilq(wide a,z b){return z((a+b-1)/b);}
void check(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
struct Cylinder{span low,high;};
Cylinder cylinders[512]{};

void precompute(){
    // Bracket 3l^2+3l-1=0.
    z a=0,b=Q;
    while(b-a>1){
        z h=(a+b)/2;
        if(wide(3)*h*(h+Q)<wide(Q)*Q)a=h;else b=h;
    }
    for(int n=1;n<512;++n){
        z A=1,B=0,C=0,D=1;
        int code=n;
        while(code>1 && code%4){
            z k=code%4;
            z E=A+k*C,F=B+k*D;
            A=C;B=D;C=E;D=F;
            code/=4;
        }
        if(code!=1)continue;
        int det=int(A*D-B*C);
        check(det==1 || det==-1,"continuant");
        auto toUnit=[=](int factor){
            auto at=[=](z x,bool upper){
                wide top=wide(Q)*(A*x+B*Q);
                z bot=C*x+D*Q;
                z v=upper?ceilq(top,bot):floorq(top,bot);
                if(upper)return std::min(Q,ceilq(wide(Q)*(v-a),2*a));
                return floorq(wide(Q)*std::max<z>(v-b,0),2*b);
            };
            return span{at(factor*(det>0?a:b),false),at(factor*(det>0?b:a),true)};
        };
        auto l=toUnit(det>0?1:3);
        auto r=toUnit(det>0?3:1);
        check(l.first>=0 && l.first<=l.second && l.second<r.first &&
              r.first<=r.second && r.second<=Q,"invalid interval");
        cylinders[n]={l,r};
    }
}
struct Window{z lo,hi,minsize,maxsize;};
Window image(int code,span R,bool reverse){
    check(1<=code && code<512 && cylinders[code].high.first>0,"invalid digit");
    auto c=cylinders[code];
    if(code==1)return {Q/8,7*Q/8,Q,Q};
    // r is at P resolution, t at Q. Evaluate each endpoint at each r.
    auto apply=[](span u,z r){
        auto f=[=](z t,bool upper){
            // (t/Q)(1+r/P)/(1+(r/P)(t/Q)); use a rounded denominator.
            wide num=wide(t)*(P+r);
            wide part=wide(r)*t;
            return upper?ceilq(num,P+floorq(part,Q)):floorq(num,P+ceilq(part,Q));
        };
        // Splitting a big rational division in P units above is sound but
        // loses precision. Instead evaluate in Q units with a widened r.
        auto g=[=](z t,bool upper){
            z r2=r*scale;
            wide num=wide(t)*(Q+r2);
            wide part=wide(r2)*t;
            return upper?ceilq(num,Q+floorq(part,Q)):floorq(num,Q+ceilq(part,Q));
        };
        span ans{g(u.first,false),g(u.second,true)};
        check(f(u.first,false)<=ans.first && ans.second<=f(u.second,true),"scale");
        return ans;
    };
    auto a=apply(c.low,R.first), b=apply(c.high,R.first);
    auto u=apply(c.low,R.second), v=apply(c.high,R.second);
    // The derivative in t is (1+r)/(1+rt)^2. Its ratio between
    // any two r values is bounded by (1+r_max)/(1+r_min).
    z maxsize=ceilq(wide(std::min(b.second-a.first,v.second-u.first))*(P+R.second),P+R.first);
    z minsize=floorq(wide(std::max(b.first-a.second,v.first-u.second))*(P+R.first),P+R.second);
    z left=ceilq(7*u.second+v.second,8);
    z right=floorq(a.first+7*b.first,8);
    if(reverse)return {Q-right,Q-left,minsize,maxsize};
    return {left,right,minsize,maxsize};
}

struct Reader{
    std::ifstream stream;
    z words=0,leaves=0,branches=0;
    bool flip=false;
    span target;
    vector<span> intervals;
    int letter(){
        int a=stream.get(),b=stream.get();
        check(a>=0 && b>=0,"short proof");
        return a+256*b;
    }
    z visit(span first,span second,span theta,int depth){
        check(depth<=9,"too many levels");
        const auto save=intervals.size();
        int i;
        while((i=letter())!=0 && i!=65535){
            int j=letter();++words;
            check(i>1 || j>1,"identity recursion");
            auto A=image(i,first,false),B=image(j,second,flip);
            check(wide(3)*theta.first*B.minsize>=wide(P-theta.first)*A.maxsize &&
                  wide(3)*(P-theta.second)*A.minsize>=wide(theta.second)*B.maxsize,
                  "ineligible ratio");
            auto combine=[](z x,z y,z q){return wide(P-q)*x+wide(q)*y;};
            z l=ceilq(std::max(combine(A.lo,B.lo,theta.first),combine(A.lo,B.lo,theta.second)),P);
            z h=floorq(std::min(combine(A.hi,B.hi,theta.first),combine(A.hi,B.hi,theta.second)),P);
            check(l<=h,"empty inner interval");
            intervals.emplace_back(l,h);
        }
        z volume=0;
        if(i==0){
            vector<span> v=intervals;
            std::sort(v.begin(),v.end());
            z cursor=target.first;
            for(auto [a,b]:v){
                if(a>cursor)break;
                cursor=std::max(cursor,b);
            }
            check(cursor>=target.second,"gap in the covered target");
            ++leaves;volume=z(1)<<(27-3*depth);
        }else{
            ++branches;
            auto parts=[](span p){
                z m=p.first+(p.second-p.first)/2;
                check(p.first<m && m<p.second,"degenerate split");
                return std::array<span,2>{span{p.first,m},span{m,p.second}};
            };
            for(auto q:parts(theta))
                for(auto s:parts(second))
                    for(auto r:parts(first))
                        volume+=visit(r,s,q,depth+1);
        }
        intervals.resize(save);
        return volume;
    }
    void validate(int k,const std::string& dir){
        check(k>=0 && k<=128,"index");
        bool edge=k==128;
        stream.open(dir+(edge?"/edge.bin":"/core-"+std::to_string(k)+".bin"),std::ios::binary);
        check(stream.is_open(),"missing file");
        span r,s,t;
        if(edge){
            r=s=span{129*P/1000,(131*P+999)/1000};
            t=span{390*P/1000,(392*P+999)/1000};
            target={7*Q/8,(99*Q+99)/100};
        }else{
            auto range=[](int x,int start){
                z a=P*(start+x)/16;
                return span{a,a+P/16};
            };
            r=range(k&3,2);s=range((k>>2)&3,2);t=range((k>>4)&3,4);
            flip=k>=64;
            target={Q/8,7*Q/8};
        }
        check(visit(r,s,t,0)==(z(1)<<27),"volume");
        check(stream.peek()==std::char_traits<char>::eof() && !stream.bad(),"surplus proof data");
    }
};
int main(int argc,char**argv) try{
    if(argc!=2 && argc!=3)return 2;
    precompute();
    if(argc==3){
        Reader r;r.validate(std::stoi(argv[2]),argv[1]);
        std::cout<<r.words<<" "<<r.leaves<<"\n";
        return 0;
    }
    std::array<Reader,129> arr;
    vector<std::thread> team;
    std::atomic<int> job{0};
    std::atomic<bool> failed{false};
    for(int i=0;i<16;++i)team.emplace_back([&](){
        while(!failed){
            int n=job++;if(n>=129)return;
            try{arr[n].validate(n,argv[1]);}
            catch(const std::exception& e){
                if(!failed.exchange(true))std::cerr<<"rejected part "<<n<<" "<<e.what()<<"\n";
                return;
            }
        }
    });
    for(auto& t:team)t.join();
    check(!failed,"invalid coverage");
    z pairs=0,cells=0;
    for(auto& r:arr){
        check(r.words>0 && r.leaves==1+7*r.branches,"invalid tree");
        pairs+=r.words;cells+=r.leaves;
    }
    std::cout<<"checked 129 parts, "<<cells<<" leaves, "<<pairs<<" word pairs\n";
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
