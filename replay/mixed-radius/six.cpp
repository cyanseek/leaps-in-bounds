// Enumerate covers of the ternary six-cube by three distinct radius-3
// centers and eight radius-2 centers. Emit a covering list, not orbit counts.
#include "finite.hpp"

using namespace finite_words;
using Residue = Points<6>;
constexpr int side = power3(6);
const Digits<6> digits;

struct Search {
    int chosen[11]{};
    Residue ball[side];
    int shapes = 0, largest = 0;
    Count visits[9]{}, seven = 0, eight = 0;

    void emit() const {
        for (int i = 0; i < 11; ++i) std::cout << (i ? " " : "") << chosen[i];
        std::cout << '\n';
    }

    // Rank all eligible radius-2 centers by gain on the current residue.
    // Equal gains retain their order from the parent, initially numeric.
    // Branch on the first member of a desired completion in this order.
    void search(const Residue& uncovered, int size, int k, U tied,
                const int *options, int length, int ceiling) {
        ++visits[k];
        if (size == 0) {
            require(k >= 7, "earlier completion needs extra padding");
            if (k == 7) {
                ++seven;
                for (int x = 0; x < side; ++x) {
                    chosen[10] = x;
                    emit();
                }
            } else {
                ++eight;
                emit();
            }
            return;
        }
        if (k >= 8) return;
        int r = 8 - k;
        if (size > r * ceiling) return;

        int gain[side], good[side], sorted[side], freq[74]{};
        int kept = 0;
        for (int i = 0; i < length; ++i) {
            int x = options[i];
            int g = uncovered.overlap(ball[x]);
            // Even taking this candidate last cannot pay for this deficit.
            if (g + (r - 1) * ceiling < size) continue;
            good[kept] = x;
            gain[kept++] = g;
            ++freq[g];
        }

        int offset[74], pos = 0, maximum = 0, slots = r;
        for (int g = ceiling; g >= 0; --g) {
            offset[g] = pos;
            pos += freq[g];
            int take = std::min(slots, freq[g]);
            maximum += take * g;
            slots -= take;
        }
        if (maximum < size) return;
        for (int i = 0; i < kept; ++i) sorted[offset[gain[i]]++] = good[i];

        int j = 0;
        for (int g = ceiling; g * r >= size; --g) {
            while (j < offset[g]) {
                int x = sorted[j++];
                if (digits.reversed[x] & tied) continue;
                chosen[3 + k] = x;
                search(uncovered.without(ball[x]), size - g, k + 1,
                       tied & digits.equal[x], sorted + j, kept - j, g);
            }
        }
    }

    void start(int i, int j, int k, int distinct) {
        // Counts i,j,k of coordinates isolating each row of the triple.
        // The other columns are all different, or all equal.
        int col = 1;
        auto append = [&](int count, int a, int b, int c) {
            while (count--) {
                chosen[0] += a * col;
                chosen[1] += b * col;
                chosen[2] += c * col;
                col *= 3;
            }
        };
        chosen[0] = chosen[1] = chosen[2] = 0;
        append(i, 1, 0, 0);
        append(j, 0, 1, 0);
        append(k, 0, 0, 1);
        append(distinct, 0, 1, 2);
        int x = chosen[0], y = chosen[1], z = chosen[2];
        if (x == y || x == z || y == z) return;
        ++shapes;
        U tied = digits.equal[x] & digits.equal[y] & digits.equal[z];

        std::fill(ball, ball + side, Residue{});
        Residue all;
        int n = 0;
        for (int w = 0; w < side; ++w) {
            if (distance(w, x) <= 3 || distance(w, y) <= 3 || distance(w, z) <= 3) continue;
            all.insert(n);
            for (int u = 0; u < side; ++u) if (distance(w, u) <= 2) ball[u].insert(n);
            ++n;
        }
        largest = std::max(largest, n);
        int ids[side];
        for (int t = 0; t < side; ++t) ids[t] = t;
        search(all, n, 0, tied, ids, side, 73);
    }

    void run() {
        for (int i = 0; 3*i <= 6; ++i)
            for (int j = i; i+2*j <= 6; ++j)
                for (int k = j; i+j+k <= 6; ++k)
                    for (int h = 0; i+j+k+h <= 6; ++h)
                        start(i, j, k, h);
        std::cerr << "six: shapes " << shapes << ", max residue " << largest
                  << ", leaves " << seven << " + " << eight << ", padded "
                  << seven * side + eight << "\nnodes";
        for (Count x : visits) std::cerr << ' ' << x;
        std::cerr << '\n';
        require(seven == 1 && eight == 1142, "six-dimensional regression");
    }
};

int main() {
    Search{}.run();
    require(bool(std::cout.flush()), "could not write the six-dimensional list");
}
