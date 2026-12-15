// Remaining length-nine case. The size sum of disjoint parts is >=9.
#include "columns.hpp"
using namespace finite_words;

struct Pattern {
    U twice, once;
};

struct Search {
    int type;
    std::vector<Column> col;
    std::vector<int> pool[10];
    std::vector<Pattern> pairs[10];
    int picked[10]{};
    Count nodes[10]{}, tested = 0;
    Count stamp[8192]{};
    bool allowed[8192]{};

    explicit Search(int shape) : type(shape) {}

    bool compatible(int depth, const Column& c, U x) const {
        for (U y : c.part) {
            if (!(x & y) && std::popcount(x|y) < 9) return false;
            U both = x & y;
            for (int i = 0; i < depth; ++i) for (U z : col[picked[i]].part) {
                if (both & z) continue;
                U d = both | ((x | y) & z);
                int a = std::popcount(d);
                if (a < 3 && std::popcount((x | y | z) ^ d) < (3-a)*(6-a)) return false;
            }
            for (auto [d,s] : pairs[depth]) {
                // Four sets have no triple iff no point in the intersection
                // of either pair occurs in either member of the other pair.
                if ((d & (x|y)) || (s & both)) continue;
                U two = d | both | (s & (x|y));
                if (!nine_four(std::popcount(two), std::popcount(s^x^y))) return false;
            }
        }
        return true;
    }

    void visit(int depth, U tied) {
        ++nodes[depth];
        if (depth == 9) throw std::logic_error("full dense candidate at length nine");
        const auto& choices = pool[depth];
        auto& next = pool[depth+1];
        for (int i = 0; i+(depth ? 9-depth : 1) <= int(choices.size()); ++i) {
            int p = choices[i];
            const auto& c = col[p];
            if ((c.desc & tied) || (!depth && (c.type() != type || !c.oriented()))) continue;
            picked[depth] = p;
            if (depth == 8) throw std::logic_error("full dense candidate at length nine");
            ++tested;
            next.clear();
            // A repeated column is impossible: the two smallest classes
            // have combined size at most eight. The first column is fixed
            // separately and need not precede the remaining ones in order.
            for (int j = depth ? i+1 : 0; j < int(choices.size()); ++j) {
                int q = choices[j];
                bool ok = true;
                for (U x : col[q].part) {
                    if (stamp[x] != tested) {
                        stamp[x] = tested;
                        allowed[x] = compatible(depth,c,x);
                    }
                    if (!allowed[x]) { ok = false; break; }
                }
                if (ok) next.push_back(q);
            }
            if (int(next.size())+depth+1 < 9) continue;
            auto& state = pairs[depth+1];
            state = pairs[depth];
            for (int k = 0; k < depth; ++k)
                for (U x : c.part) for (U y : col[picked[k]].part)
                    state.push_back({x&y,x^y});
            visit(depth+1,tied & c.tied);
        }
    }

    void run() {
        col = partitions(13, [&](const Column& c) { return c.type() >= type; });
        pool[0].resize(col.size());
        std::iota(pool[0].begin(),pool[0].end(),0);
        visit(0,8190u);
        report("nine " + std::to_string(type), nodes, 9);
    }
};

int main() {
    for (int type : {22,23,24,25,33,34,35,44}) Search(type).run();
}
