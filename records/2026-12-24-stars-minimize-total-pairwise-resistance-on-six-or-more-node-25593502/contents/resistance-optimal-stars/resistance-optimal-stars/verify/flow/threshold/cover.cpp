// Path certificates down to the six-cycle crossing. Shooting in double,
// all acceptance decisions on scaled integers. C++17, signed __int128.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using I=__int128_t;
constexpr int N=10,H=7*65536,B=65536;
using Row=array<int,N+1>;
using Tab=array<Row,N+1>;
using Real=array<double,N+1>;
using Matrix=array<Real,N+1>;
void need(bool s,const string& msg){if(!s)throw runtime_error(msg);}
template<class T> T sq(T a){return a*a;}
struct Box{
    int l;
    bool small;
    Row lo{},hi{};
    Box(int L,int slab):l(L),small(slab>=4){
        lo.fill(H*(small?527:490)/1000); hi.fill(H);
        if(small){
            lo[0]=hi[0]=H/(slab==4?8:7);
            return;
        }
        int top=(H+max(9,L+1)-1)/max(9,L+1);
        lo[0]=slab*top/4;hi[0]=(slab+1)*top/4;
    }
};
struct Data{
    Tab v{}; // rows 1..l-1, columns 1..l-1
    array<Row,2> t{};
    int beta[2]{};
};
// Optimize trial data at one parameter value. No later checking needs this routine.
Data propose(const Box& b,int method){
    Data c;
    int l=b.l,m=l-1;
    double z=(b.lo[0]+b.hi[0])/(2.*H);
    Real q{},w{};
    for(int i=1;i<=l;i++){
        q[i]=(b.lo[i]+b.hi[i])/(2.*H);
        w[i]=sq(q[i]);
    }
    double scale=b.small?.92:1, cost=b.small?.86:1;
    double a=sqrt(2*scale*z-z*z);
    Matrix u{};
    for(int i=1;i<l;i++)u[i][i]=1/(w[i]+w[i+1]);
    for(int sweep=0;sweep<=18;++sweep){
        for(int side=0;side<2;side++){
            int i=side?l:0, p=side?m:1, e=side?l:1;
            Real t{};
            t[0]=a*q[e];
            double norm=sq(t[0]);
            for(int j=1;j<=m;j++){
                t[j]=max(0.,w[e]*u[p][j]-z);
                norm+=sq(t[j]);
            }
            norm=sqrt(norm);
            double y=1./3;
            if(method>0){
                double theta=.5*(1-2*(scale-1)*(1-2*z)+2*(cost-1)*(1-z)+scale*scale*w[e])-scale*norm;
                y=clamp((.5+theta*(method==1?3:10))/3.,0.,1./3);
            }
            for(int j=0;j<=m;j++){
                u[i][j]=scale*y*t[j]/norm;
                c.t[side][j]=int(t[j]*(B-1)/norm);
            }
            c.beta[side]=int(round(B*(scale*w[e]-z)/(w[p]+w[p+1])));
        }
        if(sweep==18)break;
        for(int uindex=1;uindex<=m;uindex++){
            int i=sweep%2?l-uindex:uindex;
            for(int j=1;j<=m;j++){
                double val=((i==j)-z+w[i]*u[i-1][j]+w[i+1]*u[i+1][j])/(w[i]+w[i+1]);
                u[i][j]=max(0.,val);
            }
        }
    }
    for(int i=1;i<l;i++)for(int j=1;j<l;j++)c.v[i][j]=int(round(u[i][j]*B));
    return c;
}
I margin(const Box& b,const Data& c){
    // Write the expression in the note as a constant plus independent
    // linear and quadratic terms in each q. The common scale is 3 H^2 B^2 times 44*100^2.
    int l=b.l,m=l-1;
    I b2=I(B)*B,h2=I(H)*H,trace=0,sum=0;
    const I S=100,scale=b.small?92:100,cost=b.small?86:100;
    const I factor=44*S*S;
    array<I,N+1> quad{},lin{};
    for(int i=1;i<=l;i++){
        for(int j=1;j<=m;j++){
            need(c.v[i][j]>=0 && c.v[i][j]<=64*B,"entry");
            trace+=(i==j)*c.v[i][j];
            sum+=c.v[i][j];
            quad[i]-=3*factor*sq(I(c.v[i][j])-c.v[i-1][j]);
        }
        lin[i]=6*44*cost*S*b2*H;
        quad[i]+=3*b2*cost*S;
    }
    for(int side=0;side<2;side++){
        int e=side?l:1, f=side?l-1:2;
        I t=c.beta[side];
        need(t>=0&&t<=B,"beta");
        quad[e]-=3*44*sq(scale*B-S*t);
        quad[f]-=3*factor*sq(t);
        I norm=0;
        for(int j=0;j<=m;j++){
            need(c.t[side][j]>=0&&c.t[side][j]<=B,"tau");
            norm+=sq(I(c.t[side][j]));
        }
        need(norm<=b2,"norm");
    }
    I best=I(1)<<122;
    for(int Z:{b.lo[0],b.hi[0]}){
        I z=Z,rad=S*(2*scale*z*H-S*z*z);
        I h=(long long)sqrt((double)rad);
        while(h*h>rad)--h;
        while(sq(h+1)<=rad)++h;
        need(h>=0&&h*h<=rad&&sq(h+1)>rad,"root");
        for(int mask=0;mask<4;mask++){
            auto a=quad,t=lin;
            I val=factor*(6*B*(trace*h2-sum*z*H)-3*m*b2*(3*h2-4*z*H+z*z));
            val-=3*l*b2*h2*cost*S+6*m*b2*44*S*(cost-S)*(h2-z*H);
            for(int s=0;s<2;s++){
                val-=6*factor*I(c.beta[s])*B*z*H;
                if(!(mask&(1<<s)))continue;
                int e=s?l:1,p=s?m:1;
                val-=factor*b2*h2;
                val+=2*44*S*b2*((scale-S)*(h2-2*z*H)-(cost-S)*(h2-z*H));
                a[e]-=44*scale*scale*b2;
                t[e]+=2*44*scale*I(c.t[s][0])*B*h;
                for(int j=1;j<=m;j++){
                    a[e]+=2*44*scale*S*I(c.t[s][j])*c.v[p][j];
                    val-=2*44*scale*S*I(c.t[s][j])*B*z*H;
                }
            }
            for(int i=1;i<=l;i++){
                I x=b.lo[i], y=b.hi[i];
                need(t[i]>=0,"linear");
                val+=min(x*(t[i]+a[i]*x),y*(t[i]+a[i]*y));
            }
            best=min(best,val);
        }
    }
    return best;
}
struct Task{
    ofstream out;
    long long leaves=0,nodes=0,miss=0;
    int depth=0;
    double gap=1e6;
    string example;
    void solve(const Box& b, int level){
        ++nodes;
        need(nodes<8000000,"node count");
        int l=b.l;
        depth=max(depth,level);
        Data c=propose(b,0);
        I s=margin(b,c);
        if(s<=0&&level>2){
            Data c1=propose(b,1);
            I s1=margin(b,c1);
            if(s1>s){c=c1;s=s1;}
        }
        if(s>0){
            ++leaves;
            gap=min(gap,double(s)/(3.*B*B*H*H*44.*10000));
            out<<"C";
            for(int i=1;i<l;i++)for(int j=1;j<l;j++)out<<" "<<c.v[i][j];
            for(int t=0;t<2;t++){
                out<<" "<<c.beta[t];
                for(int j=0;j<l;j++)out<<" "<<c.t[t][j];
            }
            out<<"\n";
            return;
        }
        int k=-1;double size=0;
        for(int i=0;i<=l;i++){
            double t=b.hi[i]-b.lo[i];
            if(i==0)t*=8; // z has larger derivative
            if(t>size){size=t;k=i;}
        }
        if(k<0||level>=12*(l+1)||b.hi[k]-b.lo[k]<2){
            if(!miss++){
                for(int i=0;i<=l;i++)example+=" "+to_string(double(b.lo[i])/H);
            }
            out<<"!\n";return;
        }
        int mid=(b.lo[k]+b.hi[k])/2;
        Box left=b,right=b;
        left.hi[k]=right.lo[k]=mid;
        out<<k<<"\n";
        solve(left,level+1);
        if(miss>=3)return;
        solve(right,level+1);
    }
};
int main(int argc,char** argv){
    need(argc==4,"pass output directory and min, max lengths");
    string dir=argv[1];
    int lo=stoi(argv[2]),hi=stoi(argv[3]);
    need(2<=lo&&lo<=hi&&hi<=10,"bounds");
    vector<array<int,2>> jobs;
    for(int l=lo;l<=hi;l++)for(int slab=0;slab<4+(l<=7)+(l<=6);slab++)jobs.push_back({l,slab});
    vector<string> stats(jobs.size());
    atomic<int> next{0},failed{0};
    auto t0=chrono::steady_clock::now();
    vector<thread> workers;
    for(int i=0;i<16;i++)workers.emplace_back([&](){
        for(;;){
            int id=next++;
            if(id>=(int)stats.size())return;
            int l=jobs[id][0],slab=jobs[id][1];
            string name=to_string(l)+"-"+to_string(slab);
            string dest=dir+"/"+name+".txt";
            Task t;
            t.out.open(dest+".tmp");
            t.solve(Box(l,slab),0);
            t.out.close();need(t.out.good(),"output");
            need(!rename((dest+".tmp").c_str(),dest.c_str()),"move");
            if(t.miss)++failed;
            stats[id]=name+" nodes "+to_string(t.nodes)+" depth "+to_string(t.depth)+" leaves "+to_string(t.leaves)+" miss "+to_string(t.miss)+" margin "+to_string(t.gap)+t.example;
        }
    });
    for(auto& t:workers)t.join();
    for(auto& s:stats)cout<<s<<"\n";
    cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<" failed "<<failed<<"\n";
    return failed?1:0;
}
