#pragma once
#include "algebra.hpp"

Big floor_ratio(Big p,const Big& q) {
    Big u=p/q;
    if(u*q>p) --u;
    return u;
}

// Lower approximation of a real symmetric Gram matrix, including the
// irrational corrections. Each division in a Schur step costs at most
// one unit per entry, covered by a diagonal shift of the remaining order.
void positive(vector<vector<long long>>& a) {
    const int n=int(a.size());
    for(int k=0;k<n;k++) {
        assert(a[k][k]>0);
        int m=n-1-k;
        for(int i=k+1;i<n;i++) {
            for(int j=i;j<n;j++) {
                Z r=Z(a[i][j])-Z(a[k][i])*a[k][j]/a[k][k];
                if(i==j) r-=m;
                assert(-(Z(1)<<61)<r && r<(Z(1)<<61));
                a[i][j]=(long long)r;
            }
        }
    }
}
struct Part {
    Key plain,bar;
    Pair<long long> weight;
};
using Poly = vector<Part>;

// Elementary symmetric multipliers from literal principal determinants.
// In particular, there are no multipliers evaluated by trace recurrences.
Poly multiplier(int which) {
    if(which<2) return {{0,0,{1,0}}};
    int n=(which<4 ? 2 : which-1);
    map<Key,C> expr;
    for(int mask=0;mask<32;mask++) if(__builtin_popcount(mask)==n) {
        vector<int> row;
        for(int i=0;i<5;i++) if(mask&(1<<i)) row.push_back(i);
        vector<int> col=row;
        do {
            int sign=1;
            for(int i=0;i<n;i++) for(int j=0;j<i;j++)
                if(col[j]>col[i]) sign=-sign;
            int cap=1;
            for(int j=0;j<n;j++) cap*=5;
            for(int w=0;w<cap;w++) {
                Key mon=0;
                int exp=0;
                for(int i=0,b=w;i<n;i++,b/=5) {
                    int freq=b%5;
                    mon+=digit[label(row[i]-col[i],freq)];
                    exp+=freq*(col[i]+3*(row[i]-col[i]));
                }
                expr[mon]+=sign*root(exp);
            }
        } while(next_permutation(col.begin(),col.end()));
    }
    Poly result;
    for(auto& [m,v]:expr) if(!v.zero()) {
        assert((v-v.conjugate()).zero());
        auto c=v.twice_real();
        assert(c[0]%2==0 && c[1]%2==0);
        long long f=(n==3 ? 5 : 1);
        result.push_back({m+(n==3 ? digit[0]:0),0,
                          {f*(long long)(c[0]/2),f*(long long)(c[1]/2)}});
    }
    return result;
}

vector<Pair<Big>> squares(istream& in,Big& den) {
    long long scale;
    in>>scale>>den;
    assert(scale>0 && den>0 && den%scale==0);
    const Big unit=Big(1)<<420;
    const Big h=(sqrt(Big(5)*unit*unit)-unit)/2;
    assert(h*(h+unit)<unit*unit && (h+1)*(h+1+unit)>unit*unit);
    const long long precision=1LL<<42;
    vector<Pair<Big>> ans(orbits.size());
    const int dims[]={780,740,85,80,5,10};
    const int degrees[]={4,4,3,3,2,2},charges[]={1,0,1,0,1,1};
    for(int r=0;r<6;r++) {
        int n,k,q,numcorr;
        in>>n>>k>>q>>numcorr;
        assert(n==dims[r] && k==degrees[r] && q==charges[r]);
        Poly factors=multiplier(r);
        vector<Poly> frame(n);
        set<Key> unique;
        for(auto& f:frame) {
            int l;
            in>>l;
            assert(l>0 && l<=100);
            for(int t=0;t<l;t++) {
                int total=0;
                Key a=0,b=0;
                for(int j=0;j<k;j++) {
                    int v;in>>v;
                    assert(v>=0 && v<25);
                    a+=digit[v];b+=digit[negative(v)];
                    total=plus5(total,v);
                }
                assert(total==q);
                long long u,v;in>>u>>v;
                assert(u>=-100 && u<=100 && v>=-100 && v<=100);
                f.push_back({a,b,{u,v}});
            }
            if(r==1) {
                assert(l==1 && f.front().weight.a==1 && f.front().weight.b==0);
                assert(unique.insert(f.front().plain).second);
            }
        }
        if(r==1) for(int a=1;a<=24;a++) for(int b=1;b<=24;b++) if(symp(a,b))
            assert(unique.count(digit[a]+digit[b]+digit[negative(a)]+digit[negative(b)]));
        map<int,Pair<Big>> delta;
        for(int i=0;i<numcorr;i++) {
            int j; Big left,right;
            in>>j>>left>>right;
            assert(j>=0 && j<n*(n+1)/2 && !delta.count(j));
            delta[j]={left,right};
        }
        vector<vector<long long>> lower(n,vector<long long>(n,0));
        int pos=0;
        for(int i=0;i<n;i++) for(int j=i;j<n;j++,pos++) {
            long long num;
            in>>num;
            assert(in.good());
            Pair<Big> b{Big(num)*(den/scale),0};
            if(delta.count(pos)) b+=delta[pos];
            Big entry_den=(i==j ? 1:2)*den;
            // Account for all real approximation errors by subtracting
            // 3n units from the diagonal before Schur elimination.
            Big low=b.a*unit+b.b*(b.b<0 ? Big(h+1):h);
            assert(abs(b.b)*precision<entry_den*unit);
            Big appr=floor_ratio(low*precision,entry_den*unit);
            if(i==j) appr-=3*n+(precision+9999)/10000;
            assert(abs(appr)<(Big(1)<<61));
            lower[i][j]=appr.convert_to<long long>();
            for(auto u:frame[i]) for(auto v:frame[j]) {
                auto w=u.weight*v.weight;
                for(const auto& e:factors) {
                    auto h0=w*e.weight;
                    Pair<Big> term=b*Pair<Big>{h0.a,h0.b};
                    ans[address.at(u.bar+v.plain+e.plain)]+=term;
                    ans[address.at(v.bar+u.plain+e.plain)]+=term;
                }
            }
        }
        positive(lower);
        cout<<"Schur lower bound and expansion checked for size "<<n<<"."<<endl;
    }
    return ans;
}
