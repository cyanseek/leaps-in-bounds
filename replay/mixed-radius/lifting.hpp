#pragma once
// Can a mixed cover be a slice of the required full covering?
// Enumerate the supports of the selected prefix symbols and assign the other
// two symbols in each coordinate. No assumption about distances in the prefix.
#include "finite.hpp"
#include <fstream>

using namespace finite_words;

struct Counts {
    Count input = 0, retained = 0, assignments = 0, tuples = 0, nodes = 0;
    void print(const char *name) const {
        std::cout << name << ": expanded " << input << ", retained " << retained
                  << ", radii " << assignments << ", support tuples " << tuples
                  << ", restoration nodes " << nodes << '\n';
    }
};

template<int Rows, int Width, int Prefix, int Base, int Large>
struct Lift {
    static constexpr U all = (1u << Rows) - 1;
    static constexpr U big = (1u << Large) - 1;
    static constexpr int size = power3(Width);
    using Space = Points<(size + 63) / 64>;
    using Profile = std::array<int, Rows>;
    using Layers = std::array<Profile, power3(Prefix)>;

    int words[Rows]{};
    Space ball[Rows][Prefix + Base + 1];
    Profile digit[1u << Rows];
    std::vector<U> viable, first_side[1u << Rows];
    std::array<U, Prefix> selected{};
    Counts counts;

    Lift() {
        for (U x = 0; x <= all; ++x)
            for (int i = 0; i < Rows; ++i) digit[x][i] = x >> i & 1;
    }

    bool suffix_possible() const {
        // This filter is used only after the minimum-class and pair-size
        // lemmas for the corresponding length have been established.
        if constexpr (Width == 6) return true;
        constexpr int minimum = Rows == 11 ? 6 : 8;
        U part[Width][3]{};
        for (int i = 0; i < Rows; ++i) {
            int w = words[i];
            for (int j = 0; j < Width; ++j, w /= 3) part[j][w % 3] |= 1u << i;
        }
        for (int i = 0; i < Width; ++i) for (U a : part[i]) {
            if (std::popcount(a) < 2) return false;
            for (int j = 0; j < i; ++j) for (U b : part[j]) {
                if (!(a & b) && std::popcount(a | b) < minimum) return false;
                if constexpr (Rows == 11) {
                    for (int h = 0; h < j; ++h) for (U c : part[h]) {
                        if (a & b & c) continue;
                        U twice = (a & b) | (a & c) | (b & c);
                        U once = (a | b | c) ^ twice;
                        int d = std::popcount(twice);
                        if (d < 3 && std::popcount(once) < (3-d)*(4-d)) return false;
                        for (int k = 0; k < h; ++k)
                            for (U f : part[k])
                                if (!(f & twice) &&
                                    std::popcount(twice | (f & once)) < 4) return false;
                    }
                }
            }
        }
        return true;
    }

    void prepare() {
        for (int i = 0; i < Rows; ++i) {
            for (Space& mask : ball[i]) mask = {};
            for (int w = 0; w < size; ++w) {
                for (int j = distance(words[i], w); j <= Prefix+Base; ++j)
                    ball[i][j].insert(w);
            }
        }
    }

    bool covers(const Profile& r) const {
        constexpr int chunks = (size + 63) / 64;
        for (int k = 0; k < chunks; ++k) {
            Count bits = 0;
            for (int i = 0; i < Rows; ++i) bits |= ball[i][r[i]].word[k];
            Count required = k+1 == chunks ? (Count{1} << (size % 64))-1 : ~Count{0};
            if (bits != required) return false;
        }
        return true;
    }

    bool change(const Profile& r, U lose, U gain, Profile& out) const {
        for (int i = 0; i < Rows; ++i)
            out[i] = r[i] - digit[lose][i] + digit[gain][i];
        return covers(out);
    }

    // The first n=3^k profiles already pass. Replacing the next selected
    // letter has to work on each of them, giving 3n profiles for the child.
    bool restore(const std::array<U,Prefix>& support, int k, const Layers& r, int n) {
        ++counts.nodes;
        if (k >= Prefix) return true;
        if (n < 1 || n > power3(Prefix-1)) throw std::logic_error("profile count");
        U x = support.at(k);
        Layers out;
        std::copy_n(r.begin(), n, out.begin());
        for (U y : first_side[x]) {
            U z = all ^ (x | y);
            bool good = true;
            for (int i = 0; i < n; ++i)
                if (!change(r[i], x, y, out[n+i]) || !change(r[i], x, z, out[2*n+i])) {
                    good = false;
                    break;
                }
            if (good && restore(support, k+1, out, 3*n)) return true;
        }
        return false;
    }

    static bool before(U x, U y) {
        int a = std::popcount(x & big), b = std::popcount(y & big);
        return a != b ? a > b : x < y;
    }

    void combine(int k, int start, U once, U twice, const Layers& r) {
        if (k == Prefix-1) {
            if (twice || first_side[once].empty() || before(once, selected[k-1])) return;
            selected[k] = once;
            auto order = selected;
            std::sort(order.begin(), order.end(), [&](U x, U y) {
                return first_side[x].size() < first_side[y].size();
            });
            ++counts.tuples;
            require(!restore(order, 0, r, 1), "found a full covering");
            return;
        }
        for (int i = start; i < int(viable.size()); ++i) {
            U x = viable[i];
            // Ordered by nonincreasing number of large rows in the support.
            if (std::popcount(x & big) * (Prefix-k) <
                std::popcount(once & big) + 2*std::popcount(twice & big)) break;
            if (x & ~(once | twice)) continue;
            selected[k] = x;
            combine(k+1, i, (once & ~x) | (twice & x), twice & ~x, r);
        }
    }

    void test_profile(U singles) {
        Layers r;
        for (int i = 0; i < Rows; ++i)
            r[0][i] = Base + 2*digit[big][i] + digit[singles][i];
        if (!covers(r[0])) return;
        ++counts.assignments;
        viable.clear();
        for (U x = 0; x <= all; ++x) {
            first_side[x].clear();
            if (x & ~(singles | big)) continue;
            if constexpr (Width == 5) if (std::popcount(x) < 2) continue;
            U rest = all ^ x;
            // Unordered splits of the complement, including the empty split
            // when no minimum class size is known.
            for (U z = rest;; z = (z-1) & rest) {
                U y = rest ^ z;
                if (y > z) break;
                bool eligible = true;
                if constexpr (Width == 5)
                    eligible = std::popcount(y) >= 2 && std::popcount(z) >= 2;
                Profile scratch;
                if (eligible && change(r[0], x, y, scratch) && change(r[0], x, z, scratch))
                    first_side[x].push_back(y);
                if (!z) break;
            }
            if (!first_side[x].empty()) viable.push_back(x);
        }
        std::sort(viable.begin(), viable.end(), before);
        combine(0, 0, singles, big, r);
    }

    void run() {
        ++counts.input;
        if (!suffix_possible()) return;
        ++counts.retained;
        prepare();
        Profile full;
        for (int i = 0; i < Rows; ++i) full[i] = Base + 1 + (i < Large);
        require(covers(full), "bad positive suffix");
        if constexpr (Width == 6) {
            // This also rules out two radius-3 balls and nine radius-2 balls.
            for (int i = 0; i < Large; ++i) {
                auto v = full;
                --v[i];
                require(!covers(v), "a large center can be demoted");
            }
        }
        // Every subset of the secondary centers may lose one unit.
        for (U s = 0; s <= all; s += 1u << Large) test_profile(s);
    }

    void read(std::istream& in, int used) {
        for (int i = 0; i < used; ++i) {
            require(bool(in >> words[i]), "short suffix record");
            require(0 <= words[i] && words[i] < size, "bad word number");
        }
    }

    void pad(int used) {
        if (used == Rows) return run();
        for (int w = 0; w < size; ++w) {
            words[used] = w;
            pad(used+1);
        }
    }
};
