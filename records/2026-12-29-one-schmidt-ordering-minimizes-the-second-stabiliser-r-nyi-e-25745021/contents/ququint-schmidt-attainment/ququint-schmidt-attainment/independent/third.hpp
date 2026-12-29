#pragma once
#include "algebra.hpp"

// Independent expansion of the matrix-of-minors multiplier. No shear
// reduction. The polynomial calculation keeps all powers of w.
using Triple = array<int,3>;
struct Index {
    int u,v;
    Triple sites;
};

vector<Index> matrix_indices() {
    vector<Index> out;
    for(int p=0;p<25;p++) for(int u=0;u<25;u++) {
        int v=plus5(p,negative(u));
        if(!symp(u,v) || v<u) continue;
        for(int i=0;i<5;i++) for(int j=i+1;j<5;j++) for(int k=j+1;k<5;k++)
            if((i+j+k)%5==x(p)) out.push_back({u,v,{i,j,k}});
    }
    assert(out.size()==480);
    return out;
}
vector<C> third(istream& in,long long& divisor) {
    auto a=matrix_indices();
    const int size=480;
    in>>divisor;
    assert(divisor>0 && divisor<1000000000LL);
    vector<vector<C>> p(size,vector<C>(size));
    for(int k=0;k<4;k++) for(auto& row:p) for(C& entry:row) {
        long long u; in>>u;
        assert(-divisor<=u && u<=divisor);
        entry.a[k]=u;
    }
    assert(in.good());
    C trace;
    for(int i=0;i<size;i++) {
        trace+=p[i][i];
        for(int j=i;j<size;j++) {
            assert((p[i][j]-p[j][i].conjugate()).zero());
            C z;
            for(int k=0;k<size;k++) z+=p[i][k]*p[j][k].conjugate();
            assert((z-divisor*p[i][j]).zero());
        }
    }
    assert((trace-C(360*divisor)).zero());
    vector<C> ans(orbits.size());
    for(int i=0;i<size;i++) for(int j=0;j<size;j++) {
        const auto& u=a[i];
        const auto& v=a[j];
        Key fixed=digit[0]+digit[negative(u.u)]+digit[negative(u.v)]+digit[v.u]+digit[v.v];
        int want=mod(y(u.u)+y(u.v)-y(v.u)-y(v.v));
        auto row=u.sites;
        auto col=v.sites;
        do {
            int sign=1;
            Triple shift{},phase{};
            for(int k=0;k<3;k++) {
                shift[k]=mod(row[k]-col[k]);
                phase[k]=mod(3*(row[k]+col[k]));
                for(int l=0;l<k;l++) if(col[l]>col[k]) sign=-sign;
            }
            for(int t=0;t<5;t++) for(int s=0;s<5;s++) {
                int r=mod(want-t-s);
                Key key=fixed+digit[label(shift[0],t)]+digit[label(shift[1],s)]+digit[label(shift[2],r)];
                int exponent=(phase[0]*t+phase[1]*s+phase[2]*r)%5;
                ans[address.at(key)]+=sign*p[j][i].shifted(exponent);
            }
        } while(next_permutation(col.begin(),col.end()));
    }
    for(auto& z:ans) assert((z-z.conjugate()).zero());
    cout<<"Projection and all 230400 ordered index pairs expanded without shear reduction."<<endl;
    return ans;
}
