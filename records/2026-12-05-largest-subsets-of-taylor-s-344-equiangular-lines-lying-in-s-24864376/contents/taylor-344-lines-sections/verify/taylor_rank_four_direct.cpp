// Check every fourth minimum word directly against each admissible triple.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::array<std::uint64_t, 6>;
constexpr Word zero{};
constexpr int limit = 191;

std::pair<Word, int> unite(const Word& left, const Word& right) {
    Word result;
    int size = 0;
    for (int i = 0; i < 6; ++i) {
        result[i] = left[i] | right[i];
        size += __builtin_popcountll(result[i]);
    }
    return {result, size};
}

bool is_independent(std::array<Word, 4> rows) {
    for (int i = 0; i < 4; ++i) {
        int block = 0;
        while (block < 6 && rows[i][block] == 0) ++block;
        if (block == 6) return false;
        const auto low = rows[i][block] & -rows[i][block];
        for (int j = i+1; j < 4; ++j)
            if (rows[j][block] & low)
                for (int k = block; k < 6; ++k) rows[j][k] ^= rows[i][k];
    }
    return true;
}

bool read(std::istream& input, Word& word) {
    if (!(input >> word[0])) return false;
    for (int i = 1; i < 6; ++i) {
        input >> word[i];
        assert(input.good());
    }
    assert(word[5] >> 24 == 0 && unite(word, zero).second == 96);
    return true;
}

int main() {
    Word anchor, word;
    assert(read(std::cin, anchor));
    std::vector<Word> chosen, all;
    while (read(std::cin, word)) {
        if ((word[5] >> 23) & 1 && word != anchor) chosen.push_back(word);
        all.push_back(word);
    }
    assert(chosen.size() == 16463 && all.size() == 58996);
    std::uint64_t triples = 0, span_hits = 0;
    for (int j = 0; j < int(chosen.size()); ++j) {
        const auto& b = chosen[j];
        const auto ab = unite(anchor, b).first;
        for (int i = 0; i < j; ++i) {
            const auto& c = chosen[i];
            const auto [abc, size] = unite(ab, c);
            if (size > limit) continue;
            ++triples;
            assert(size >= 176);
            for (const auto& d : all) {
                int extra = 0;
                for (int k = 0; k < 6; ++k) {
                    extra += __builtin_popcountll(d[k] & ~abc[k]);
                    if (size + extra > limit) break;
                }
                if (size + extra <= limit) {
                    assert(!is_independent({anchor, b, c, d}));
                    ++span_hits;
                }
            }
        }
    }
    assert(triples == 85549);
    assert(span_hits == 346503);
    std::cout << triples << " triples, " << span_hits << " fourth-word matches, all in span\n";
}
