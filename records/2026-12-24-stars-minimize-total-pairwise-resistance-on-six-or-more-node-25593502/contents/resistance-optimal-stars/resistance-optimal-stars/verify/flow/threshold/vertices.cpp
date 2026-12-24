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
    I lo=0,hi=100*H*D+1;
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
    void witness(std::istringstream& line,const Region& r, bool small){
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
        // Terms share denominator 3*44*100^2*unit^2*denom^2.
        // Use the entire remaining norm in the square-root term.
        const I L=100, a=small?92:100, u=small?86:100;
        const I unit2=H*H, d2=D*D, mult=44*L*L;
        for(I z:r[0]){
            I Z=z*D,rad=L*z*(2*a*D-L*z), floor_root[2]{};
            I target=L*(D-z)*(D-z)+2*u*(D-z)*D;
            I base=3*(2*H*mult*(diag*d2-lin*Z)-m*unit2*44*L*target);
            for(int s=0;s<2;s++)floor_root[s]=root(available[s]*rad);
            for(int choice=0;choice<(1<<length);choice++){
                I Q[10],W[10],score=base;
                for(int k=0;k<length;k++){
                    Q[k]=r[k+1][(choice>>k)&1]; W[k]=Q[k]*Q[k];
                    I paid=88*Q[k]*D+W[k]-d2;
                    score+=3*(paid*u*L*unit2-mult*W[k]*edge[k]);
                }
                I extra_side[2]{};
                for(int s=0;s<2;s++){
                    int k=s==0?0:length-1;
                    I w=W[k],other=W[k==0?1:k-1];
                    score+=3*44*(-unit2*a*a*w+2*b[s]*H*L*(a*w-L*Z)-L*L*b[s]*b[s]*(w+other));
                    I terminal=2*a*D*(D-2*z)-target+L*z*z;
                    extra_side[s]=44*(unit2*(L*terminal-a*a*w)+2*a*H*Q[k]*floor_root[s]
                                  +2*a*L*(w*work[s]-H*Z*mass[s]));
                }
                // Terminal reciprocal degrees 0 or 1/3, independently.
                for(int u=0;u<=1;u++)for(int v=0;v<=1;v++){
                    check(score+u*extra_side[0]+v*extra_side[1]>0);
                    ++tally[1];
                }
            }
        }
    }
    void examine(Region box,bool small){
        std::string txt;check(bool(std::getline(in,txt))&&txt.size()<=1500);
        std::istringstream item(txt);
        std::string tag;check(bool(item>>tag));
        if(tag=="C"){witness(item,box,small);return;}
        int cut=-1;
        for(int j=0;j<=length;j++)if(std::to_string(j)==tag)cut=j;
        std::string extra;check(cut!=-1&&!(item>>extra));
        const int left=box[cut][0],right=box[cut][1];
        check(right-left>=2);
        // Bisect the full interval. Its midpoint belongs to both halves.
        int mid=left+(right-left)/2;
        box[cut][1]=mid;examine(box,small);box[cut]={mid,right};examine(box,small);
    }
    Counts verify(int part){
        bool small=part>=4;
        check(part>=0&&part<6&&(!small||length+1<=12-part));
        int high=(denom-1)/std::max(length+1,9)+1;
        int lower=small?int(denom*527/1000):int(denom*49/100);
        Region box(length+1,Range{lower,int(denom)});
        if(small){
            int n=12-part;check(denom%n==0);
            box[0]={int(denom/n),int(denom/n)};
        }else box[0]={high*part/4,high*(part+1)/4};
        examine(box,small);check(in.peek()==std::char_traits<char>::eof());
        check(tally[1]==tally[0]*(8u<<length));return tally;
    }
};
}
int main(int argc,char** argv){
    try{
        check(argc==2||argc==4);
        if(argc==4){
            int length=std::stoi(argv[2]),part=std::stoi(argv[3]);
            check(length>=2&&length<=10&&part>=0&&part<6);
            Reader(length,argv[1]).verify(part);
            return 0;
        }
        std::array<Counts,47> results{};
        std::atomic<int> current{0},errors{0};
        std::vector<std::thread> jobs;
        for(int i=0;i<16;i++)jobs.emplace_back([&](){
            for(;;){
                int j=current++;
                if(j>=47)return;
                try{
                    int d=j/4+2,s=j%4;
                    if(j>=36){s=j<42?4:5;d=2+j-(s==4?36:42);}
                    std::string f=std::string(argv[1])+"/"+std::to_string(d)+"-"+std::to_string(s)+".txt";
                    results[j]=Reader(d,f).verify(s);
                }catch(const std::exception&){++errors;}
            }
        });
        for(auto& thread:jobs)thread.join();
        check(!errors);
        Counts all{};
        for(auto& c:results){check(c[0]>0);all[0]+=c[0];all[1]+=c[1];}
        check(all[0]==13801&&all[1]==21717056);
        std::cout<<"explicit vertices: tables "<<results.size()<<" leaves "<<all[0]<<" vertices "<<all[1]<<"\n";
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
