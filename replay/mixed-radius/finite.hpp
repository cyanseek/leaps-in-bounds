// Integer-only utilities for enumerating mixed ternary coverings.
#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace finite_words {

using U = unsigned;
using Count = std::uint64_t;

inline void require(bool condition, const char *why) {
    if (!condition) throw std::logic_error(why);
}

constexpr int power3(int n) { return n ? 3 * power3(n - 1) : 1; }

// Coordinate zero is the least significant digit of the word number.
inline int distance(int x, int y) {
    int d = 0;
    while (x || y) {
        d += x % 3 != y % 3;
        x /= 3;
        y /= 3;
    }
    return d;
}

template<int Width>
struct Digits {
    static constexpr int size = power3(Width);
    U equal[size]{}, reversed[size]{}, ones[size]{}, twos[size]{};
    Digits() {
        for (int w = 0; w < size; ++w) {
            int x = w;
            for (int k = 0; k < Width; ++k, x /= 3) {
                U bit = 1u << k;
                if (x % 3 == 1) ones[w] |= bit;
                if (x % 3 == 2) twos[w] |= bit;
                if (k + 1 == Width) continue;
                if (x % 3 == x / 3 % 3) equal[w] |= bit;
                if (x % 3 < x / 3 % 3) reversed[w] |= bit;
            }
        }
    }
};

template<int Limbs>
struct Points {
    std::array<Count, Limbs> word{};
    void insert(int x) {
        require(x >= 0 && x < 64 * Limbs, "point out of range");
        word[x / 64] |= Count{1} << (x % 64);
    }
    bool contains(int x) const { return word[x / 64] >> (x % 64) & 1; }
    int size() const {
        int s = 0;
        for (Count x : word) s += std::popcount(x);
        return s;
    }
    int overlap(const Points& rhs) const {
        int s = 0;
        for (int j = 0; j < Limbs; ++j) s += std::popcount(word[j] & rhs.word[j]);
        return s;
    }
    Points without(const Points& rhs) const {
        Points p = *this;
        for (int j = 0; j < Limbs; ++j) p.word[j] &= ~rhs.word[j];
        return p;
    }
    Points common(const Points& rhs) const {
        Points p = *this;
        for (int j = 0; j < Limbs; ++j) p.word[j] &= rhs.word[j];
        return p;
    }
    // Removes the least point. The sentinel -1 is never a word.
    int take() {
        for (int j = 0; j < Limbs; ++j) {
            Count& x = word[j];
            if (!x) continue;
            int i = 64 * j + std::countr_zero(x);
            x &= x - 1;
            return i;
        }
        return -1;
    }
};

} // namespace finite_words
