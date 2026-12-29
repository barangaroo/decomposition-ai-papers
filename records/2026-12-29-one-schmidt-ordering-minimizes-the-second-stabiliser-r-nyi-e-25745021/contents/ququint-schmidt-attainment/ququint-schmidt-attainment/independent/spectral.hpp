#pragma once
#include "algebra.hpp"

// A homogeneous degree-eight polynomial in the five gaps is determined
// by its values on the 495 weak compositions of eight. On sum(g)=8,
// use the falling-factorial basis in the first four variables.
struct ConeRow {
    Word word;
    vector<pair<Five,int>> terms;
};

array<Five,10> edge_basis() {
    // Solve vertex sums directly, using (13,14,23,24,34) as coordinates.
    array<Five,10> v{};
    for(int k=0;k<5;k++) {
        v[5+k][k]=1;
        v[4][k]=-1;
        v[1][k]=-v[4][k]-v[7][k]-v[8][k];
        v[2][k]=-v[5][k]-v[7][k]-v[9][k];
        v[3][k]=-v[6][k]-v[8][k]-v[9][k];
        v[0][k]=-v[1][k]-v[2][k]-v[3][k];
        assert(v[0][k]+v[4][k]+v[5][k]+v[6][k]==0);
    }
    return v;
}

int dot_int(const Five& a,const Five& b) {
    return inner_product(a.begin(),a.end(),b.begin(),0);
}
Z power_z(Z a,int k) { Z b=1; while(k--) b*=a; return b; }
Five spectrum(const Five& g) {
    Five l=g;
    for(int j=3;j>=0;j--) l[j]+=l[j+1];
    return l;
}
Z diagonal_score(Five a) {
    Z ans=0;
    for(int r=0;r<5;r++) for(int s=0;s<5;s++) {
        Z sum=0;
        for(int i=0;i<5;i++) sum+=Z(a[i])*a[(i+r)%5]*a[(i+s)%5]*a[(i+r+s)%5];
        ans+=sum*sum;
    }
    return ans;
}
Z aligned_value(Five l) {
    return diagonal_score({l[0],l[1],l[3],l[4],l[2]});
}

// Each loss is a polynomial with nonnegative gap coefficients by the
// quadratic-form identity. Its vanishing depends only on the zero pattern.
void check_ties() {
    int n=0;
    for(int mask=0;mask<32;mask++) {
        Five gaps{};
        for(int i=0;i<5;i++) gaps[i]=(mask>>i)&1;
        Five l=spectrum(gaps),a{l[0],l[1],l[3],l[4],l[2]};
        Z best=diagonal_score(a);
        set<Five> images;
        for(int i=0;i<5;i++) for(int j=0;j<5;j++) if(i!=j) {
            Five row{};
            for(int k=0;k<5;k++) row[k]=a[mod(i+(j-i)*k)];
            images.insert(row);
        }
        Five perm{0,1,2,3,4};
        do {
            Five other{};
            for(int i=0;i<5;i++) other[i]=l[perm[i]];
            Z test=diagonal_score(other);
            assert(test<=best && (test==best)==bool(images.count(other)));
            ++n;
        } while(next_permutation(perm.begin(),perm.end()));
    }
    assert(n==3840);
    cout<<"All 3840 permutation and gap-pattern comparisons checked."<<endl;
}

template<class F>
void grid(F f) {
    for(int i=0;i<=8;i++) for(int j=0;i+j<=8;j++) for(int k=0;i+j+k<=8;k++)
        for(int l=0;i+j+k+l<=8;l++) f(Five{i,j,k,l,8-i-j-k-l});
}
void spectral(istream& in) {
    auto n=edge_basis();
    Five pos{0,1,4,2,3};
    Five star{};
    for(int i=0,j=0;i<5;i++) for(int k=i+1;k<5;k++,j++) {
        int d=mod(pos[i]-pos[k]);
        if(j>=5) star[j-5]=(d==2 || d==3) ? 1 : -1;
    }
    for(auto& u:n) assert(abs(dot_int(u,star))==1);
    int count;
    in>>count;
    assert(count==396);
    vector<ConeRow> rows(count);
    set<Word> unique;
    for(auto& row:rows) {
        for(int& j:row.word) { in>>j; assert(j>=0 && j<5); }
        assert(is_sorted(row.word.begin(),row.word.end()) && unique.insert(row.word).second);
        int a,b;
        in>>a>>b;
        for(int i=0;i<a;i++) {
            int ix,weight;
            in>>ix>>weight;
            assert(weight>=0 && ix>=0 && ix<10);
            row.terms.push_back({n[ix],weight});
        }
        for(int i=0;i<b;i++) {
            int weight;
            Five t;
            for(int& j:t) in>>j;
            in>>weight;
            assert(weight>=0 && dot_int(star,t)==0);
            row.terms.push_back({t,-weight});
        }
    }
    vector<Five> probes;
    for(int i=0;i<5;i++) for(int j=i;j<5;j++) {
        Five v{};
        v[i]=v[j]=1;
        probes.push_back(v);
    }
    probes.push_back(star);
    int points=0;
    grid([&](Five g){
        ++points;
        Five l=spectrum(g);
        array<Z,6> e{1};
        Z p4=0;
        for(int x0:l) {
            for(int i=5;i>0;i--) e[i]+=x0*e[i-1];
            p4+=power_z(x0,4);
        }
        for(auto& w:probes) {
            auto form=[&](int r,int s){
                Z ans=0;
                for(int i=0,j=0;i<5;i++) for(int k=i+1;k<5;k++,j++)
                    ans+=dot_int(w,n[j])*(power_z(l[i],r)*power_z(l[k],s)
                                       +power_z(l[i],s)*power_z(l[k],r));
                return ans;
            };
            Z p=orient(e,form(1,1),form(1,2),form(1,3),form(1,4),form(2,4),
                       [](Z a,Z b){return a*b;});
            Z cert=0;
            for(auto& row:rows) {
                Z gap=1;
                for(int j:row.word) gap*=g[j];
                if(!gap) continue;
                for(auto& [h,c]:row.terms) cert+=gap*c*power_z(dot_int(w,h),2);
            }
            assert(cert==18*p);
            if(w==star) assert(p+centered(e,p4)==aligned_value(l));
        }
    });
    assert(points==495 && in.good());
    cout<<"Numerator and all quadratic forms on 495 simplex nodes checked."<<endl;
}

// Reproduce Newton's three cones using polarization instead of expansion.
void maximum() {
    for(int cone=0;cone<3;cone++) {
        int cnt=0;
        grid([&](Five exponents){
            Word j{};
            int next=0;
            for(int k=0;k<5;k++) for(int r=0;r<exponents[k];r++) j[next++]=k;
            Z total=0;
            for(int mask=0;mask<256;mask++) {
                Five g{};
                int sign=1;
                for(int i=0;i<8;i++) if(mask&(1<<i)) { g[j[i]]++; sign=-sign; }
                if(cone==0) g[0]+=g[3]+g[4];
                if(cone==1) { g[4]+=g[0]; g[0]+=g[3]; }
                if(cone==2) g[3]+=g[0];
                auto l=spectrum(g);
                total+=sign*(27*aligned_value(l)-11*power_z(dot_int(l,l),4));
            }
            if(exponents[2]==8) assert(total==0);
            else { assert(total>0); cnt++; }
        });
        assert(cnt==494);
    }
    cout<<"Uniform bound and its only equality ray checked."<<endl;
}
