// Independent exact Gram construction and restricted binary code enumeration.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <unordered_set>
#include <vector>

constexpr int Q = 7;
constexpr int N = Q * Q * Q + 1;
constexpr int Infinity = N - 1;
using Matrix = std::array<std::array<int, N>, N>;
using Word = std::array<std::uint64_t, (N + 63) / 64>;

struct Field {
    int a, b;
};

int mod(int value) { return (value % Q + Q) % Q; }
Field operator+(Field x, Field y) { return {mod(x.a + y.a), mod(x.b + y.b)}; }
Field operator*(Field x, Field y) {
    return {mod(x.a * y.a - x.b * y.b), mod(x.a * y.b + x.b * y.a)};
}
Field conj(Field x) { return {x.a, mod(-x.b)}; }

int character(Field x) {
    Field power{1, 0};
    for (int i = 0; i < 24; ++i) power = power * x;
    assert(power.b == 0 && (power.a == 1 || power.a == 6));
    return power.a == 1 ? 1 : -1;
}

Matrix gram() {
    std::vector<std::array<Field, 3>> points;
    for (int a = 0; a < Q; ++a)
        for (int b = 0; b < Q; ++b)
            for (int c = 0; c < Q; ++c)
                points.push_back({Field{1,0}, Field{a,b}, Field{mod(4*(a*a+b*b)),c}});
    points.push_back({Field{0,0}, Field{0,0}, Field{1,0}});

    Matrix matrix{};
    for (int i = 0; i < N; ++i) {
        matrix[i][i] = 7;
        for (int j = 0; j < i; ++j) {
            auto [s,x,y] = points[i];
            auto [t,u,v] = points[j];
            auto val = conj(s)*v + conj(y)*t + Field{6,0}*conj(x)*u;
            int sign = i == Infinity ? 1 : -1;
            matrix[i][j] = matrix[j][i] = sign * character(val);
        }
    }
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) {
            int product = 0;
            for (int k = 0; k < N; ++k) product += matrix[i][k] * matrix[k][j];
            assert(product == 56 * matrix[i][j]);
        }
    return matrix;
}

bool test(const Word& w, int j) { return (w[j / 64] >> (j % 64)) & 1; }
void set(Word& w, int j) { w[j / 64] |= std::uint64_t{1} << (j % 64); }
Word operator^(Word a, const Word& b) {
    for (int j = 0; j < int(a.size()); ++j) a[j] ^= b[j];
    return a;
}
int weight(const Word& w) {
    int answer = 0;
    for (auto block : w) answer += __builtin_popcountll(block);
    return answer;
}

struct Restriction {
    std::vector<int> positions;
    std::vector<Word> pivots;
    std::vector<Word> kernel;
};

Restriction reduce(std::vector<Word> words, const std::vector<int>& positions) {
    Restriction answer;
    for (int j : positions) {
        auto found = std::find_if(words.begin(), words.end(), [j](auto& v){ return test(v,j); });
        if (found == words.end()) continue;
        Word pivot = *found;
        words.erase(found);
        for (auto& w : words) if (test(w,j)) w = w ^ pivot;
        for (auto& w : answer.pivots) if (test(w,j)) w = w ^ pivot;
        answer.positions.push_back(j);
        answer.pivots.push_back(pivot);
    }
    answer.kernel = std::move(words);
    return answer;
}

std::vector<Word> binary_code(const Matrix& matrix) {
    std::vector<Word> generators(N);
    std::vector<int> positions;
    for (int j = 0; j < N; ++j) {
        positions.push_back(j);
        assert(matrix[Infinity][j] & 1);
        set(generators[Infinity], j);
        for (int i = 0; i < Infinity; ++i) {
            int difference = matrix[i][j] - matrix[Infinity][j];
            assert(difference % 2 == 0);
            if ((difference / 2) % 2) set(generators[i], j);
        }
    }
    auto basis = reduce(generators, positions).pivots;
    assert(basis.size() == 43);
    for (const Word& row : basis)
        for (int start = 0; start < Infinity; start += Q) {
            int parity = 0;
            for (int i = start; i < start + Q; ++i) parity ^= test(row,i);
            assert(parity == test(row,Infinity));
        }
    return basis;
}

void enumerate(const std::vector<Word>& basis, const std::vector<int>& singleton_fibers,
               std::vector<Word>* minimum_words = nullptr) {
    std::vector<int> positions{Infinity};
    for (int a : singleton_fibers)
        for (int c = 0; c < Q; ++c) positions.push_back(a * Q * Q + c);
    auto restriction = reduce(basis, positions);
    std::vector<Word> kernel(1);
    for (auto& row : restriction.kernel) {
        assert(weight(row) > 0);
        int size = kernel.size();
        for (int i = 0; i < size; ++i) kernel.push_back(kernel[i] ^ row);
    }

    int patterns = 1;
    for (int a : singleton_fibers) { (void)a; patterns *= Q; }
    int compatible = 0;
    int minimum = N;
    std::vector<std::uint64_t> histogram(N + 1);
    for (int pattern = 0; pattern < patterns; ++pattern) {
        Word assignment{}, lift{};
        set(assignment, Infinity);
        int base7 = pattern;
        for (int a : singleton_fibers) {
            set(assignment, a * Q * Q + base7 % Q);
            base7 /= Q;
        }
        for (int i = 0; i < int(restriction.positions.size()); ++i)
            if (test(assignment, restriction.positions[i])) lift = lift ^ restriction.pivots[i];
        if (!std::all_of(positions.begin(), positions.end(), [&](int j) {
                return test(lift, j) == test(assignment, j);
            })) continue;
        ++compatible;
        for (const Word& delta : kernel) {
            Word word = lift ^ delta;
            int w = weight(word);
            ++histogram[w];
            minimum = std::min(minimum, w);
            if (minimum_words && w == 96) minimum_words->push_back(word);
        }
    }
    assert(histogram[minimum] > 0);
    if (singleton_fibers.size() == 7) {
        assert(compatible == 5040 && kernel.size() == 64 && minimum == 120);
        assert(histogram[120] == 294);
    }
    if (singleton_fibers.size() == 5) {
        assert(compatible == 16807 && kernel.size() == 4096 && minimum == 96);
        assert(histogram[96] == 840);
    }
    if (singleton_fibers.size() == 4) {
        assert(compatible == 2401 && kernel.size() == 262144 && minimum == 96);
        for (int w = 97; w < 104; ++w) assert(histogram[w] == 0);
        // Counts printed below; checked against the values the Python replay also asserts.
        const bool first_orbit = singleton_fibers == std::vector<int>{3,4,5,6};
        const bool second_orbit = singleton_fibers == std::vector<int>{2,4,5,6};
        assert(first_orbit || second_orbit);
        assert(histogram[96] == (first_orbit ? 1694u : 1806u));
        assert(histogram[104] == (first_orbit ? 1064u : 1050u));
    }
    // Printed only after the asserts above have passed.
    std::cout << "singleton fibers " << singleton_fibers.size() << ", rank "
              << restriction.positions.size() << ", compatible " << compatible
              << ", lifts " << compatible * kernel.size() << ", minimum weight "
              << minimum << " (" << histogram[minimum] << " instances)\n";
    if (singleton_fibers.size() == 4) {
        for (int w = 96; w <= 104; ++w)
            if (histogram[w]) std::cout << "  weight " << w << ": " << histogram[w] << '\n';
    }
}

using Permutation = std::array<int, N>;

int point_index(Field x, int c) { return x.a * Q * Q + x.b * Q + c; }

std::vector<Permutation> symmetries() {
    std::vector<Permutation> maps(4);
    for (auto& map : maps) map[Infinity] = Infinity;
    for (int a = 0; a < Q; ++a)
        for (int b = 0; b < Q; ++b)
            for (int c = 0; c < Q; ++c) {
                Field x{a,b};
                int i = point_index(x,c);
                maps[0][i] = point_index(x, mod(c + 1));
                maps[1][i] = point_index(x + Field{1,0}, mod(c + b));
                maps[2][i] = point_index(x + Field{0,1}, mod(c - a));
                maps[3][i] = point_index(Field{3,0}*x, mod(9*c));
            }
    return maps;
}

struct WordHash {
    std::size_t operator()(const Word& word) const {
        std::size_t value = 0;
        for (auto block : word)
            value ^= block + 0x9e3779b97f4a7c15ULL + (value << 6) + (value >> 2);
        return value;
    }
};

Word permute(const Word& word, const Permutation& permutation) {
    Word result{};
    for (int block = 0; block < int(word.size()); ++block) {
        auto entries = word[block];
        while (entries) {
            int bit = __builtin_ctzll(entries);
            set(result, permutation[64*block + bit]);
            entries &= entries - 1;
        }
    }
    return result;
}

Word outside(const Word& word, const Word& anchor) {
    Word result{};
    for (int i = 0; i < int(word.size()); ++i) result[i] = word[i] & ~anchor[i];
    return result;
}

int union_size(const Word& word, const Word& other) {
    int answer = 0;
    for (int i = 0; i < int(word.size()); ++i)
        answer += __builtin_popcountll(word[i] | other[i]);
    return answer;
}

void rank_three_screen(const std::vector<Word>& seeds, bool count_four) {
    auto maps = symmetries();
    std::unordered_set<Word, WordHash> seen;
    std::vector<Word> anchors, all_words;
    for (const Word& seed : seeds) {
        if (!seen.insert(seed).second) continue;
        anchors.push_back(seed);
        int start = all_words.size();
        all_words.push_back(seed);
        for (int j = start; j < int(all_words.size()); ++j) {
            Word word = all_words[j];
            for (const auto& map : maps) {
                Word image = permute(word, map);
                if (seen.insert(image).second) all_words.push_back(image);
            }
        }
    }
    assert(all_words.size() == 16464 && anchors.size() == 8);
    std::cout << "Weight-96 words with infinity=1: " << all_words.size()
              << ", number of orbits: " << anchors.size() << std::endl;
    int smallest_three = N;
    std::array<std::uint64_t, N+1> triple_sizes{};
    for (const Word& anchor : anchors) {
        std::vector<Word> residual;
        for (const auto& word : all_words)
            if (word != anchor) residual.push_back(outside(word, anchor));
        for (int i = 0; i < int(residual.size()); ++i)
            for (int j = 0; j < i; ++j) {
                int size = 96 + union_size(residual[i], residual[j]);
                smallest_three = std::min(smallest_three, size);
                if (count_four) ++triple_sizes[size];
            }
    }
    assert(smallest_three == 176);
    std::cout << "Smallest union of three distinct weight-96 words with infinity=1: "
              << smallest_three << '\n';
    if (count_four)
        for (int size = smallest_three; size <= 191; ++size)
            if (triple_sizes[size]) std::cout << "Small triple union " << size
                                              << ": " << triple_sizes[size] << '\n';
}

int main(int argc, char** argv) {
    auto basis = binary_code(gram());
    enumerate(basis, {0,1,2,3,4,5,6});
    enumerate(basis, {2,3,4,5,6});
    bool count_four = argc == 2 && std::string_view(argv[1]) == "--rank-four-census";
    bool screen = count_four || (argc == 2 && std::string_view(argv[1]) == "--rank-three");
    std::vector<Word> seeds;
    enumerate(basis, {3,4,5,6}, screen ? &seeds : nullptr);
    enumerate(basis, {2,4,5,6}, screen ? &seeds : nullptr);
    if (screen) rank_three_screen(seeds, count_four);
    return 0;
}
