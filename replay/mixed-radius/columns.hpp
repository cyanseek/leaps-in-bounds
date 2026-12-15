#pragma once
#include "finite.hpp"
#include <numeric>

namespace finite_words {

struct Column {
    std::array<U,3> part{};
    U tied = 0, desc = 0;
    int type() const {
        int a = std::popcount(part[0]), b = std::popcount(part[1]), c = std::popcount(part[2]);
        int lo = std::min({a,b,c}), hi = std::max({a,b,c});
        return 10*lo + (a+b+c-lo-hi);
    }
    bool oriented() const {
        return !desc && std::popcount(part[0]) <= std::popcount(part[1]) &&
               std::popcount(part[1]) <= std::popcount(part[2]);
    }
};

// Restricted-growth strings, in lexicographic order. Row zero is at the
// low bit of a support and at the left end of the lexicographic string.
template<class Accept>
std::vector<Column> partitions(int rows, Accept keep) {
    std::vector<Column> columns;
    auto extend = [&](auto&& self, int i, int last, int high, Column c) -> void {
        if (i == rows) {
            if (high == 2 && keep(c)) columns.push_back(c);
            return;
        }
        for (int x = 0; x <= 2 && x <= high+1; ++x) {
            Column next = c;
            next.part[x] |= 1u << i;
            if (x == last) next.tied |= 1u << i;
            if (x < last) next.desc |= 1u << i;
            self(self, i+1, x, std::max(high,x), next);
        }
    };
    extend(extend, 0, -1, -1, {});
    return columns;
}

// Necessary after a four-coordinate choice in length nine, once all
// disjoint pairs have size at least eight.
inline bool nine_four(int doubles, int singles) {
    return doubles >= 8 || (doubles == 7 && singles >= 1) ||
           (doubles == 6 && singles >= 5);
}

// An anchor column has exactly one nonempty part. Only that part is used
// in the tests. Thus even the direct final test just checks this slice.
template<int Need, int Width>
bool misses(const Column (&chosen)[Width], int depth, const std::array<U,Need>& at) {
    if (depth == Width) return true;
    for (U x : chosen[depth].part) {
        if (!x || (at[Need-1] & x)) continue;
        std::array<U,Need> next;
        next[0] = at[0] & ~x;
        for (int i = 1; i < Need; ++i) next[i] = (at[i]&~x) | (at[i-1]&x);
        if (misses<Need>(chosen,depth+1,next)) return true;
    }
    return false;
}

inline void report(const std::string& name, const Count* nodes, int n) {
    std::cout << name << ':';
    for (int i = 0; i <= n; ++i) std::cout << ' ' << nodes[i];
    std::cout << std::endl;
}

} // namespace finite_words
