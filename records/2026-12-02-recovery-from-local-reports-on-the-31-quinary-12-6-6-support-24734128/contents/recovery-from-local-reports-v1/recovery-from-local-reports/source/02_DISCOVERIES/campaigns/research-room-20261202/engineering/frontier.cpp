// Exact optimum over distinct batch labels. The affine group takes any spanning
// set to one containing the displayed affine basis. Complement handles k>16.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using Mask = std::uint32_t;

int main() {
    Mask basis = 0;
    for (auto x : {0,1,2,4,8,16}) basis |= Mask(1) << x;
    std::array<Mask,31> half{};
    for (unsigned a=1; a<32; ++a)
        for (unsigned x=0; x<32; ++x)
            if (__builtin_parity(a&x)) half[a-1] |= Mask(1)<<x;
    std::vector<unsigned> free;
    for (unsigned x=0; x<32; ++x) if (!(basis & (Mask(1)<<x))) free.push_back(x);
    std::array<Mask,33> witness{};
    std::array<int,33> distance{};
    std::array<unsigned long long,33> tested{};
    for (int k=0;k<6;++k) witness[k]=(Mask(1)<<k)-1;
    for (int k=6;k<=16;++k) {
        auto visit = [&](auto&& next, int start, int left, Mask s) -> void {
            if (left) {
                for (int i=start;i<=static_cast<int>(free.size())-left;++i)
                    next(next,i+1,left-1,s|(Mask(1)<<free[i]));
                return;
            }
            ++tested[k];
            int d=k;
            for (Mask side : half) {
                int n=__builtin_popcount(s & side);
                d=std::min({d,n,k-n});
                if (d<=distance[k]) return;
            }
            distance[k]=d;
            witness[k]=s;
        };
        visit(visit,0,k-6,basis);
    }
    for (int k=17;k<=32;++k) {
        distance[k]=k-16+distance[32-k];
        witness[k]=~witness[32-k];
    }
    std::cout << "batches,minimum_breaking_erasures,shift_mask_hex,normalized_sets_tested\n";
    for (int k=0;k<=32;++k)
        std::cout << k << "," << distance[k] << "," << std::hex << witness[k]
                  << std::dec << "," << tested[k] << "\n";
}
