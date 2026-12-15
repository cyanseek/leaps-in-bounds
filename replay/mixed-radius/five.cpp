// Radii 2,1,0 on {0,1,2}^5. List positive completions before padding.
// The nearest-pair normalization is also useful for K_3(7,3).
#include "finite.hpp"

using namespace finite_words;
using Set = Points<4>;
constexpr int size5 = power3(5);

struct Geometry : Digits<5> {
    Set all, little[size5], big[size5], above[6][size5], canonical[32][16];
    Geometry() {
        for (int i = 0; i < size5; ++i) {
            all.insert(i);
            for (int j = 0; j < size5; ++j) {
                int d = distance(i, j);
                if (d <= 1) little[i].insert(j);
                if (d <= 2) big[i].insert(j);
                if (j > i) for (int r = 1; r <= d; ++r) above[r][i].insert(j);
            }
            require(big[i].size() == 51 && little[i].size() == 11, "ball sizes");
            for (int z = 0; z < 32; ++z) for (int t = 0; t < 16; ++t) {
                if (!(twos[i] & z) && !(reversed[i] & t)) canonical[z][t].insert(i);
            }
        }
    }
};

const Geometry space5;

struct Completion {
    int a, b, c;
    int ids[13]{};
    Count calls = 0, leaves[14]{};

    void finish(int slots, const Set& uncovered, Set banned) {
        int need = uncovered.size() - c;
        if (need <= 0) {
            int used = b - slots;
            ++leaves[used];
            // Only the 7+4 run can need unrestricted padding, all of radius 1.
            require(uncovered.size() == c, "unaccounted free radius-zero center");
            require(!slots || (a == 7 && b == 4 && c == 0), "unaccounted free small center");
            std::cout << a << ' ' << b << ' ' << c << ' ' << used;
            for (int i = 0; i < a + used; ++i) std::cout << ' ' << ids[i];
            Set singletons = uncovered;
            for (int i = 0; i < c; ++i) std::cout << ' ' << singletons.take();
            std::cout << '\n';
            return;
        }
        if (11 * slots < need) return;
        // Every pair of points in this greedy packing has distance >=3.
        Set rest = uncovered;
        for (int i = 0; i < slots+c; ++i) {
            int u = rest.take();
            if (u == -1) break;
            rest = rest.without(space5.big[u]);
        }
        if (rest.size()) return;

        int minimum = (need + slots - 1) / slots;
        Set by_gain[12]{};
        for (int u = 0; u < size5; ++u) {
            int g = space5.little[u].overlap(uncovered);
            if (g >= minimum) by_gain[g].insert(u);
        }
        for (int g = 11; g >= minimum; --g) {
            Set choices = by_gain[g].without(banned);
            while (true) {
                int u = choices.take();
                if (u < 0) break;
                // Later branches exclude all earlier candidates in this ranking.
                banned.insert(u);
                ids[a+b-slots] = u;
                finish(slots-1, uncovered.without(space5.little[u]), banned);
            }
        }
    }

    void extend(int k, int d, Set uncovered, Set candidates, U zero, U tied) {
        if (k == a) {
            ++calls;
            finish(b, uncovered, {});
            return;
        }
        if (uncovered.size() > 51*(a-k) + 11*b + c) return;
        Set choices = candidates.common(space5.canonical[zero][tied]);
        while (true) {
            int u = choices.take();
            if (u < 0) break;
            ids[k] = u;
            extend(k+1, d, uncovered.without(space5.big[u]),
                   candidates.common(space5.above[d][u]),
                   zero & ~(space5.ones[u] | space5.twos[u]), tied & space5.equal[u]);
        }
    }

    void run(Count expected) {
        // A closest pair goes to 00000 and the word with d low digits 1.
        // No other center can have a smaller positive numerical value.
        for (int d = 1; d <= 5; ++d) {
            int u = (power3(d) - 1) / 2;
            ids[0] = 0;
            ids[1] = u;
            extend(2, d, space5.all.without(space5.big[0]).without(space5.big[u]),
                   space5.above[d][0].common(space5.above[d][u]),
                   31u ^ space5.ones[u], space5.equal[u]);
        }
        Count n = 0;
        for (Count v : leaves) n += v;
        std::cerr << "five: " << a << ' ' << b << ' ' << c
                  << " large prefixes " << calls << " successes " << n << '\n';
        require(n == expected, "five-dimensional regression");
        if (a == 7 && b == 4)
            require(leaves[2] == 9 && leaves[3] == 192 && leaves[4] == 23143,
                    "padding multiplicities");
    }
};

int main() {
    Completion{4,9,0}.run(0);
    Completion{5,7,1}.run(0);
    Completion{6,3,4}.run(0);
    Completion{7,0,6}.run(0);
    Completion{5,8,0}.run(36);
    Completion{6,4,3}.run(4);
    Completion{6,4,0}.run(0);
    Completion{7,4,0}.run(23344);
    require(bool(std::cout.flush()), "could not write the five-dimensional list");
}
