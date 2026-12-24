// Chamber comparison B. Reconstruct vertices from plane triples and test
// every permutation satisfying the required labels, even those which
// rearrangement would discard. No reliance on the label reversal routine.
#include "../lib/ridges.cpp"
struct PointB {
    L lo[5], hi[5], hint[4];
};
extern "C" int cross_b(int mode,const L *counts,const L *rows,L *data){
    if(mode<0 || mode>2)return -11;
    std::vector<PointB> rank[4];
    int groups=(mode==0?4:(mode==1?1:3)), total=0;
    for(int i=0;i<groups;i++){
        std::vector<Point> points;
        if(counts[i]<1||counts[i]>248)return -12;
        int n=clip(int(counts[i]),rows,points);
        if(n<=0)return n;
        rows+=5*counts[i];
        total+=n;
        for(auto &p:points){
            PointB v{};
            I v0=3*p.p[0]+2*p.p[1]+p.p[2];
            for(int k=0;k<5;k++){
                I z=64*(k==4?4*p.p[3]:v0);
                if(k<3)v0-=4*p.p[k];
                L a=down(z,p.d), b=-down(-z,p.d);
                if(a<-(3LL<<27) || b>(3LL<<27) || b<a || b>a+1)return -8;
                v.lo[k]=a; v.hi[k]=b;
                if(k<4)v.hint[k]=down(64*p.p[k],p.d);
            }
            rank[i].push_back(v);
        }
    }
    L worst=-1;
    for(int i=0;i<groups;i++)for(int j=i;j<groups;j++){
        int perm[5]={0,1,2,3,4};
        int seen=0;
        do{
            if((mode==1||mode==2)&&perm[0]!=0)continue;
            int first=mode==2?1:0;
            if(perm[first+i]!=first+j)continue;
            seen++;
            for(const auto &a:rank[i])for(const auto &b:rank[j]){
                L d2=0;
                for(int k=0;k<5;k++){
                    int h=perm[k];
                    L diff=std::max(a.hi[k]-b.lo[h],b.hi[h]-a.lo[k]);
                    d2+=diff*diff;
                }
                if(d2>worst){
                    worst=d2;
                    data[0]=d2;data[1]=i;data[6]=j;
                    for(int k=0;k<4;k++){
                        data[k+2]=a.hint[k];
                        data[k+7]=b.hint[k];
                    }
                }
            }
        }while(std::next_permutation(perm,perm+4));
        if(seen!=(mode==2?2:6))return -13;
    }
    return total;
}
