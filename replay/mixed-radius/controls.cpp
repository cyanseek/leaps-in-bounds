// Positive controls from the Leaps in Bounds certificates listed in README.md.
// Also check *each* one-row deletion by direct enumeration and the same
// search routines used on the negative instances.
#include "columns.hpp"
#include "lifting.hpp"

using namespace finite_words;

template<int Width, int Radius, int Prefix, int Rows>
void exercise(const std::array<std::string,Rows>& words) {
    constexpr int need = Width - Radius, suffix = Width - Prefix;
    constexpr U all = (1u << Rows)-1;
    using Model = Lift<Rows,suffix,Prefix,Radius-Prefix,1>;
    static Model model;
    Column columns[Width]{};
    std::array<U,Prefix> support;
    for (int i = 0; i < Rows; ++i) {
        const auto& row = words[i];
        require(int(row.size()) == Width, "fixture width");
        for (int j = 0; j < Width; ++j) {
            int symbol = row[j] - '0';
            require(0 <= symbol && symbol <= 2, "non-ternary digit");
            columns[j].part[symbol] |= 1u << i;
            if (j >= Prefix) model.words[i] += power3(j-Prefix) * symbol;
        }
    }
    for (int j = 0; j < Prefix; ++j) {
        int selected = 0;
        while (selected < 3 && !model.first_side[columns[j].part[selected]].empty()) ++selected;
        require(selected < 3, "need another relabelling of the prefix");
        support[j] = columns[j].part[selected];
        model.first_side[support[j]].push_back(columns[j].part[(selected+1)%3]);
    }

    // Hamming distance only. Count all targets with one covering row
    // and compare each omission with the recursive agreement test.
    int private_count[Rows]{}, volume = power3(Width), uncovered = 0;
    for (int t = 0; t < volume; ++t) {
        U hits = 0;
        for (int i = 0; i < Rows; ++i) {
            int d = 0, x = t;
            for (int j = 0; j < Width; ++j, x /= 3) d += x%3 != words[i][j]-'0';
            if (d <= Radius) hits |= 1u << i;
        }
        if (!hits) ++uncovered;
        if (std::popcount(hits) == 1) ++private_count[std::countr_zero(hits)];
    }
    require(!uncovered, "positive control is not a cover");
    std::cout << Width << '/' << Radius << " prefix " << Prefix << " targets "
              << volume << " private";
    for (int i : private_count) {
        require(i > 0, "deleting this row is not a negative control");
        std::cout << ' ' << i;
    }
    std::cout << '\n';
    for (int omit = -1; omit < Rows; ++omit) {
        U mask = omit < 0 ? all : all ^ (1u << omit);
        require(misses<need>(columns,0,{mask}) == (omit >= 0), "target recursion");

        // Supply the observed split at each step. The preliminary
        // relabelling makes the selected masks distinct across columns.
        model.prepare();
        if (omit >= 0) for (auto& layer : model.ball[omit]) layer = {};
        typename Model::Layers radii;
        for (int i = 0; i < Rows; ++i) {
            int r = Radius-Prefix;
            for (U x : support) r += (x >> i) & 1;
            radii[0][i] = r;
        }
        bool ok = model.covers(radii[0]) && model.restore(support,0,radii,1);
        require(ok == (omit < 0), "prefix restoration");
    }
}

int main() {
    std::array<std::string,18> nine;
    int index = 0;
    for (std::string offset : {"201020100","221220200"})
        for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) {
            std::string row;
            for (int h = 0; h < 9; ++h) {
                int v = offset[h]-'0' + i*("020101000"[h]-'0') + j*("121210121"[h]-'0');
                row += char('0' + v%3);
            }
            nine[index++] = row;
        }
    const std::array<std::string,12> ten{
        "0022120000", "0010221111", "1112011111", "2222202222",
        "1102210000", "2210000000", "0021220000", "2201101111",
        "1111112222", "0001022222", "1120011111", "1100112222"
    };
    const std::array<std::string,12> thirteen{
        "1210111110000", "0020222221111", "0011222220000", "2122000000000",
        "2111011111111", "0022211112222", "0000200001111", "1221100002222",
        "2100022222222", "1212100002222", "1201111110000", "1202122221111"
    };
    exercise<9,4,4,18>(nine);
    exercise<10,5,4,12>(ten);
    exercise<10,5,5,12>(ten);
    exercise<13,7,7,12>(thirteen);
}
