// Small disjoint pairs of parts. After fixing their two symbols we keep
// only the set of rows which matched once, called red.
#include "columns.hpp"
using namespace finite_words;

struct Sparse {
    int n, m, red_count, width;
    U red, blue;
    std::vector<Column> col;
    Count nodes[10]{};
    int chosen[10]{};

    explicit Sparse(int length, int g) :
        n(length), m(length == 9 ? 13 : 11), red_count(g), width(n-2),
        red((1u << g)-1), blue(((1u << m)-1) ^ red) {}

    bool feasible(const Column& p, const Column& q) const {
        for (U x : p.part) for (U y : q.part) {
            if (red_count == 8 && !(x & y) && std::popcount(x|y) < 8) return false;
            if (red & x & y) continue;
            int a = std::popcount(red & (x|y)) + std::popcount(blue & x & y);
            int b = std::popcount(red & ~(x|y)) + std::popcount(blue & (x^y));
            if (n == 10) {
                if (a < 4) return false;
            } else if (red_count == 8) {
                if (!nine_four(a,b)) return false;
            } else {
                // Raw five-cube obstructions only. No pair-size premise.
                if (a < 5 || (a == 5 && b < 8) || (a == 6 && b < 4) ||
                    (a == 7 && !b)) return false;
            }
        }
        return true;
    }

    bool further(int k, const Column& p) const {
        if (red_count != 8) return true;
        for (int i = 0; i < k; ++i) for (int j = 0; j < i; ++j) {
            for (U x : col[chosen[i]].part) for (U y : col[chosen[j]].part)
                for (U z : p.part) {
                    if (x & y & z) continue;
                    U d = (x&y) | (x&z) | (y&z), s = (x|y|z) ^ d;
                    int a = std::popcount(d);
                    if (a < 3 && std::popcount(s) < (3-a)*(6-a)) return false;
                    for (int h = 0; h < j; ++h) for (U t : col[chosen[h]].part) {
                        if (!(t & d) && !nine_four(a + std::popcount(t&s),
                                                   std::popcount(s^t))) return false;
                    }
                }
        }
        return true;
    }

    void search(int k, U tied, const std::vector<int>& pool) {
        ++nodes[k];
        require(k < width, "a sparse candidate passed every filter");
        std::vector<int> next;
        for (int i = 0; i < int(pool.size()); ++i) {
            int index = pool[i];
            const Column& p = col[index];
            if ((p.desc & tied) || !further(k,p)) continue;
            chosen[k] = index;
            next.clear();
            if (k+1 < width) {
                // In length ten repetitions are allowed. In length nine
                // the run checks that all loops fail before using this rule.
                for (int j = i + (n == 9); j < int(pool.size()); ++j)
                    if (feasible(p,col[pool[j]])) next.push_back(pool[j]);
                if (next.empty() || (n == 9 && int(next.size()) < width-k-1)) continue;
            }
            search(k+1, tied & p.tied, next);
        }
    }

    void run() {
        col = partitions(m,[&](const Column& p) {
            for (U x : p.part) {
                int r = std::popcount(red & x), b = std::popcount(blue & x);
                if (!r) return false;
                if (red_count == 8 && r+b < 2) return false;
                int target = red_count == 8 ? 6 : 5;
                if (n == 9 && r == 1 && red_count + 1 + b < 2*target) return false;
            }
            return true;
        });
        if (n == 9) for (const auto& p : col)
            require(!feasible(p,p), "a repeated column needs testing");
        std::vector<int> pool(col.size());
        std::iota(pool.begin(), pool.end(), 0);
        search(0, (red|blue) & ~1u & ~(1u << red_count), pool);
        report("sparse " + std::to_string(n) + " red " + std::to_string(red_count),
               nodes, width);
    }
};

int main() {
    Sparse(10,5).run();
    Sparse(9,7).run();
    Sparse(9,8).run();
}
