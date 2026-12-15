// Read the entire partition. Evaluate every rectangular corner independently.
// No calls into the search program. Written for C++17 with signed 128-bit integers.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
namespace {
using I=__int128;
using Counts=std::array<std::uint64_t,2>;
constexpr long long unit=65536, denom=458752;
constexpr I D=denom, H=unit;
void check(bool truth){if(!truth)throw std::runtime_error("invalid path data or nonpositive corner");}
I sqr(I v){return v*v;}
I root(I rad){
    I lo=0,hi=H*D+1;
    check(0<=rad&&rad<hi*hi);
    while(lo+1<hi){
        I mid=(lo+hi)/2;
        if(mid*mid<=rad)lo=mid;else hi=mid;
    }
    check(lo*lo<=rad&&hi*hi>rad);return lo;
}
using Range=std::array<int,2>;
using Region=std::vector<Range>;
struct Reader{
    int length;
    std::ifstream in;
    Counts tally{};
    Reader(int d,const std::string& name):length(d),in(name){check(in.good());}
    // Each row uses one point on the path. Middle columns correspond to low demands.
    void witness(std::istringstream& line,const Region& r){
        int m=length-1;
        auto take=[&](int cap=1){
            long long a;check(bool(line>>a)&&a>=0&&a<=unit*cap);
            return I(a);
        };
        I h[11][9]{},edge[10]{},lin=0,diag=0;
        for(int k=1;k<=m;k++)for(int i=0;i<m;i++){
            h[k][i]=take(64);
            lin+=h[k][i];if(k==i+1)diag+=h[k][i];
        }
        for(int k=0;k<length;k++)for(int i=0;i<m;i++)edge[k]+=sqr(h[k][i]-h[k+1][i]);
        I b[2],available[2]{},mass[2]{},work[2]{};
        for(int s=0;s<=1;s++){
            b[s]=take();
            I t0=take(),used=0;
            for(int j=0;j<m;j++){
                I t=take();mass[s]+=t;work[s]+=t*h[s==0?1:m][j];used+=t*t;
            }
            available[s]=H*H-used;
            check(t0*t0<=available[s]);
        }
        std::string extra;check(!(line>>extra));
        ++tally[0];
        // Common scale is three times (unit * denom)^2. Retain the whole
        // endpoint norm allowance in the arithmetic-geometric mean step.
        for(I z:r[0]){
            I Z=z*D,rad=2*Z-z*z, floor_root[2]{};
            I base=3*(2*H*(diag*D*D-lin*Z)-m*H*H*(3*D*D-4*Z+z*z));
            for(int s=0;s<2;s++)floor_root[s]=root(available[s]*rad);
            for(int choice=0;choice<(1<<length);choice++){
                I Q[10],W[10],score=base;
                for(int k=0;k<length;k++){
                    Q[k]=r[k+1][(choice>>k)&1]; W[k]=Q[k]*Q[k];
                    score+=3*(2*Q[k]*D*H*H-W[k]*edge[k]);
                }
                I extra_side[2]{};
                for(int s=0;s<2;s++){
                    int k=s==0?0:length-1;
                    I w=W[k],other=W[k==0?1:k-1];
                    score+=3*(-H*H*w+2*b[s]*H*(w-Z)-b[s]*b[s]*(w+other));
                    extra_side[s]=-H*H*(D*D+w)+2*H*Q[k]*floor_root[s]
                                  +2*w*work[s]-2*H*Z*mass[s];
                }
                // Terminal reciprocal degrees 0 or 1/3, independently.
                for(int u=0;u<=1;u++)for(int v=0;v<=1;v++){
                    check(score+u*extra_side[0]+v*extra_side[1]>0);
                    ++tally[1];
                }
            }
        }
    }
    void examine(Region box){
        std::string txt;check(bool(std::getline(in,txt))&&txt.size()<=1500);
        std::istringstream item(txt);
        std::string tag;check(bool(item>>tag));
        if(tag=="C"){witness(item,box);return;}
        int cut=-1;
        for(int j=0;j<=length;j++)if(std::to_string(j)==tag)cut=j;
        std::string extra;check(cut!=-1&&!(item>>extra));
        const int left=box[cut][0],right=box[cut][1];
        check(right-left>=2);
        // Bisect the full interval. Its midpoint belongs to both halves.
        int mid=left+(right-left)/2;
        box[cut][1]=mid;examine(box);box[cut]={mid,right};examine(box);
    }
    Counts verify(int part){
        int high=(denom-1)/std::max(length+1,7)+1;
        Region box(length+1,Range{int(denom/2),int(denom)});
        box[0]={high*part/4,high*(part+1)/4};
        examine(box);check(in.peek()==std::char_traits<char>::eof());
        check(tally[1]==tally[0]*(8u<<length));return tally;
    }
};
}
int main(int argc,char** argv){
    try{
        check(argc==2||argc==4);
        if(argc==4){
            int length=std::stoi(argv[2]),part=std::stoi(argv[3]);
            check(length>=2&&length<=10&&part>=0&&part<4);
            Reader(length,argv[1]).verify(part);
            return 0;
        }
        std::array<Counts,36> results{};
        std::atomic<int> current{0},errors{0};
        std::vector<std::thread> jobs;
        for(int i=0;i<16;i++)jobs.emplace_back([&](){
            for(;;){
                int j=current++;
                if(j>=36)return;
                try{
                    int d=j/4+2,s=j%4;
                    std::string f=std::string(argv[1])+"/"+std::to_string(d)+"-"+std::to_string(s)+".txt";
                    results[j]=Reader(d,f).verify(s);
                }catch(const std::exception&){++errors;}
            }
        });
        for(auto& thread:jobs)thread.join();
        check(!errors);
        Counts all{};
        for(auto& c:results){check(c[0]>0);all[0]+=c[0];all[1]+=c[1];}
        check(all[0]==13477&&all[1]==17250496);
        std::cout<<"explicit vertices: tables "<<results.size()<<" leaves "<<all[0]<<" vertices "<<all[1]<<"\n";
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
