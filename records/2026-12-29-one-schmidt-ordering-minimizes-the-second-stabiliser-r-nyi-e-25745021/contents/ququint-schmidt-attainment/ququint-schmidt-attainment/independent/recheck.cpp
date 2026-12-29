#include "spectral.hpp"
#include "moment.hpp"
#include "third.hpp"
#include "positive.hpp"

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    spectral(cin);
    check_ties();
    maximum();
    initialize();
    auto lhs=geometric();
    auto moment=original_moment();
    long long d;
    Big g;
    auto projection=third(cin,d);
    auto s=squares(cin,g);
    string end;
    cin>>end;
    assert(end=="END");
    for(size_t i=0;i<orbits.size();i++) {
        auto v=lhs[i]-moment[i];
        assert((v-v.conjugate()).zero());
        auto t=v.twice_real();
        auto p=projection[i].twice_real();
        assert(Big(t[0])*d*g==12000*d*s[i].a+600*g*p[0]);
        assert(Big(t[1])*d*g==12000*d*s[i].b+600*g*p[1]);
    }
    cout<<"PASS. Independent polarization, direct Weyl traces, ordering and all sign checks."<<endl;
}
