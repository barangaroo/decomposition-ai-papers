// Continue the exact Taylor-code enumeration with four independent minimum words.
#define main taylor_sections_main
#include "taylor_sections.cpp"
#undef main

#include <fstream>
#include <string>

Word combine(Word a, const Word& b) {
    for (int i = 0; i < int(a.size()); ++i) a[i] |= b[i];
    return a;
}

Permutation scale_by(Field multiplier) {
    const int norm = (multiplier * conj(multiplier)).a;
    Permutation map{};
    map[Infinity] = Infinity;
    for (int a = 0; a < Q; ++a)
        for (int b = 0; b < Q; ++b)
            for (int c = 0; c < Q; ++c) {
                Field x{a,b};
                map[point_index(x, c)] = point_index(multiplier * x, mod(norm * c));
            }
    return map;
}

Permutation invert() {
    Permutation map{};
    map[0] = Infinity;
    map[Infinity] = 0;
    for (int a = 0; a < Q; ++a)
        for (int b = 0; b < Q; ++b)
            for (int c = 0; c < Q; ++c) {
                const int i = point_index({a,b}, c);
                if (i == 0) continue;
                const Field y{mod(4*(a*a + b*b)), c};
                Field reciprocal{1,0};
                for (int j = 0; j < 47; ++j) reciprocal = reciprocal * y;
                const auto x = Field{a,b} * reciprocal;
                map[i] = point_index(x, reciprocal.b);
            }
    return map;
}

std::vector<Word> orbit_closure(const std::vector<Word>& seeds,
                                const std::vector<Permutation>& maps,
                                std::vector<Word>* anchors = nullptr) {
    std::unordered_set<Word, WordHash> seen;
    std::vector<Word> words;
    for (const auto& seed : seeds) {
        if (!seen.insert(seed).second) continue;
        if (anchors) anchors->push_back(seed);
        std::size_t start = words.size();
        words.push_back(seed);
        for (std::size_t j = start; j < words.size(); ++j) {
            const auto word = words[j];
            for (const auto& map : maps) {
                auto image = permute(word, map);
                if (seen.insert(image).second) words.push_back(image);
            }
        }
    }
    return words;
}

int modular_rank(const std::vector<int>& indexes, const Matrix& matrix, int p) {
    std::vector<std::vector<int>> rows;
    for (int i : indexes) {
        std::vector<int> row;
        for (int j : indexes) row.push_back((matrix[i][j] + p) % p);
        rows.push_back(row);
    }
    int rank = 0;
    for (int j = 0; j < int(indexes.size()); ++j) {
        auto pivot = std::find_if(rows.begin() + rank, rows.end(), [j](auto& row) {
            return row[j] != 0;
        });
        if (pivot == rows.end()) continue;
        std::iter_swap(rows.begin() + rank, pivot);
        const auto& selected = rows[rank];
        int inverse = 1;
        while ((inverse * selected[j]) % p != 1) ++inverse;
        for (auto row = rows.begin() + rank + 1; row != rows.end(); ++row) {
            int scale = (*row)[j] * inverse % p;
            for (int k = j; k < int(indexes.size()); ++k)
                (*row)[k] = ((*row)[k] + p*p - scale * selected[k]) % p;
        }
        ++rank;
    }
    return rank;
}

void check_section(const char* path, const Matrix& matrix, int size, int expected_rank) {
    std::ifstream input(path);
    assert(input);
    std::vector<int> indexes;
    for (int index; input >> index;) indexes.push_back(index);
    std::sort(indexes.begin(), indexes.end());
    assert(input.eof() && int(indexes.size()) == size);
    assert(indexes.front() >= 0 && indexes.back() < N);
    assert(std::adjacent_find(indexes.begin(), indexes.end()) == indexes.end());
    assert(expected_rank >= 1 && expected_rank <= 42);
    constexpr int primes[] = {53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
                              103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157};
    static_assert(std::size(primes) == 22);
    for (std::size_t i = 0; i < std::size(primes); ++i) {
        const int prime = primes[i];
        assert(prime > 49 && (i == 0 || prime > primes[i - 1]));
        for (int d = 2; d*d <= prime; ++d) assert(prime % d != 0);
        assert(modular_rank(indexes, matrix, prime) == expected_rank);
    }
    // Rank over Q is at least the rank modulo any prime. Conversely, a principal minor of
    // order expected_rank+1 <= 43 of the positive semidefinite matrix with diagonal 7 lies in
    // [0, 7^43] (Hadamard's inequality for positive semidefinite matrices). It is divisible by
    // the 22 distinct primes above, whose product exceeds 49^22 = 7^44, so it is 0. A positive
    // semidefinite matrix of rank > expected_rank would have a positive principal minor of
    // order expected_rank+1.
    std::cout << size << " Taylor lines, exact rank " << expected_rank
              << " by 22 modular ranks and Hadamard\n";
}

int main(int argc, char** argv) {
    const auto matrix = gram();
    if (argc == 5 && std::string_view(argv[1]) == "--check-section") {
        check_section(argv[2], matrix, std::stoi(argv[3]), std::stoi(argv[4]));
        return 0;
    }
    if (argc > 2) return 2;
    const bool search_witness = argc == 2;
    std::ofstream output;
    if (search_witness) {
        output.open(argv[1]);
        assert(output);
    }
    const auto basis = binary_code(matrix);
    std::vector<Word> seeds, anchors;
    enumerate(basis, {3,4,5,6}, &seeds);
    enumerate(basis, {2,4,5,6}, &seeds);
    const Word zero{};
    auto transforms = symmetries();
    transforms.push_back(scale_by({2,1}));
    const auto infinity_words = orbit_closure(seeds, transforms, &anchors);
    assert(infinity_words.size() == 16464);
    transforms.push_back(invert());
    const auto all_words = orbit_closure(anchors, transforms);
    assert(all_words.size() * 96 == infinity_words.size() * N);
    assert(anchors.size() == 1 && all_words.size() == 58996);
    std::cout << "Minimum-word orbits fixing infinity: " << anchors.size()
              << ", full count: " << all_words.size() << std::endl;

    constexpr int max_support = 192;
    const int limit = search_witness ? max_support : 191;
    std::unordered_set<Word, WordHash> supports;
    std::array<std::uint64_t, max_support + 1> rank_four{}, low_ranks{};
    for (const auto& a : anchors) {
        std::vector<Word> others, residuals;
        for (const auto& b : infinity_words)
            if (b != a) {
                others.push_back(b);
                residuals.push_back(outside(b,a));
            }
        // A fourth word must pass the support cap with either pair (a,b) or (a,c).
        // Use the shorter of the two lists before testing the full union.
        std::vector<Word> outside_anchor;
        for (const auto& d : all_words) outside_anchor.push_back(outside(d,a));
        std::vector<std::vector<int>> allowed(others.size());
        for (int i = 0; i < int(others.size()); ++i)
            for (int j = 0; j < int(all_words.size()); ++j)
                if (96 + union_size(residuals[i], outside_anchor[j]) <= limit)
                    allowed[i].push_back(j);

        std::uint64_t candidates = 0;
        for (int i = 0; i < int(others.size()); ++i) {
            const auto b = others[i];
            for (int j = 0; j < i; ++j) {
                const auto c = others[j];
                const auto residual = combine(residuals[i], residuals[j]);
                const int triple_size = 96 + weight(residual);
                if (triple_size > limit) continue;
                assert(triple_size >= 176);
                ++candidates;
                const Word span[] = {zero, a, b, c, a^b, a^c, b^c, a^b^c};
                const auto& first = allowed[i].size() < allowed[j].size() ? allowed[i] : allowed[j];
                for (int k : first) {
                    const int total = 96 + union_size(residual, outside_anchor[k]);
                    if (total > limit) continue;
                    const auto& d = all_words[k];
                    if (std::find(std::begin(span), std::end(span), d) != std::end(span)) continue;
                    const auto support = combine(a, combine(residual, outside_anchor[k]));
                    if (!supports.insert(support).second) continue;
                    ++rank_four[total];
                    if (!search_witness) continue;
                    std::vector<int> section;
                    for (int t = 0; t < N; ++t) if (!test(support, t)) section.push_back(t);
                    const int rank = modular_rank(section, matrix, 101);
                    if (rank <= 39) {
                        ++low_ranks[total];
                        output << total << ' ' << rank;
                        for (int t : section) output << ' ' << t;
                        output << std::endl;
                    }
                }
            }
        }
        assert(candidates == (search_witness ? 182101 : 85549));
        // Without the witness search every fourth word below the cap lies in the span,
        // so no four-dimensional support is recorded.
        if (!search_witness) assert(supports.empty());
        std::cout << "Anchor: " << candidates << " low-support triples, "
                  << supports.size() << " distinct quadruple supports cumulatively" << std::endl;
    }
    assert(std::all_of(rank_four.begin(), rank_four.begin() + 192,
                       [](auto count) { return count == 0; }));
    if (search_witness) assert(rank_four[192] == 156 && low_ranks[192] == 156);
    assert(std::all_of(low_ranks.begin(), low_ranks.begin() + 192,
                       [](auto count) { return count == 0; }));
    for (int i = 190; i <= limit; ++i)
        std::cout << "Support " << i << ": " << rank_four[i] << " candidate sections, "
                  << low_ranks[i] << " with modular rank at most 39" << std::endl;
}
