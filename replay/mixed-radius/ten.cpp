// Completing the ten-column search from the two slice obstructions.
// Incrementally forbid individual supports, then take whole partitions.
#include "columns.hpp"

using namespace finite_words;

constexpr U all_rows = 2047;
constexpr int states = power3(11);

struct Forbidden {
    Count word[32];
    void ban(U set) { word[set / 64] |= Count{1} << (set % 64); }
    bool excludes(const Column& c) const {
        for (U x : c.part) if ((word[x / 64] >> (x % 64)) & 1) return true;
        return false;
    }
    void include(const Forbidden& other) {
        for (int j = 0; j < 32; ++j) word[j] |= other.word[j];
    }
};

struct Profile {
    U twice, once;  // the two masks are disjoint
    Profile append(U x) const { return {twice | (x & once), once ^ x}; }
};

int encode[2048];
int key(Profile p) { return 2*encode[p.twice] + encode[p.once]; }

// step[h-3][key(p)] lists symbols that violate the h-column inequality
// when appended to profile p. A symbol meeting p.twice makes a triple
// and is therefore not forbidden by this inequality.
Forbidden step[3][states], pair_rule[2048];

void prepare(int minimum_pair, int minimum_singles) {
    for (int i = 1; i <= 2047; ++i) encode[i] = 3*encode[i/2] + i%2;
    for (U d = 0; d <= all_rows; ++d) {
        U free = all_rows ^ d;
        pair_rule[d] = {};
        for (U x = free; x; x = (x-1)&free)
            if (std::popcount(x|d) < minimum_pair) pair_rule[d].ban(x);
        if (std::popcount(d) > 7) continue;
        for (U s = free;; s = (s-1)&free) {
            int id = key({d,s});
            for (int i = 0; i < 3; ++i) step[i][id] = {};
            for (U x = free; x; x = (x-1)&free) {
                int a = std::popcount(d | (s & x));
                int b = std::popcount(s ^ x);
                if (!a || (a == 1 && b < minimum_singles) || (a == 2 && b < 2))
                    step[0][id].ban(x);
                if (a < 4) step[1][id].ban(x);
                if (a < 8) step[2][id].ban(x);
            }
            if (!s) break;
        }
    }
}

struct Search {
    int type;
    Count nodes[11]{};
    Column chosen[10]{};
    std::vector<Column> columns;
    std::vector<Profile> pairs[11], triples[11];
    std::vector<int> options[11];

    explicit Search(int shape) : type(shape), columns(partitions(11,[=](const Column& c) {
        return c.type() >= shape;
    })) {}

    // Update the constraints on all later columns. Old constraints remain
    // in force. We need only the profiles that contain the newly added column.
    void add(int n, const Column& c, Forbidden& banned) {
        pairs[n+1] = pairs[n];
        triples[n+1] = triples[n];
        for (U x : c.part) if (x) {
            banned.include(pair_rule[x]);
            for (int i = 0; i < n; ++i) for (U y : chosen[i].part) if (y) {
                Profile p{x&y,x^y};
                if (std::popcount(p.twice) < 3) banned.include(step[0][key(p)]);
                pairs[n+1].push_back(p);
            }
            for (auto p : pairs[n]) if (!(x & p.twice)) {
                Profile q = p.append(x);
                if (std::popcount(q.twice) < 4) banned.include(step[1][key(q)]);
                if (std::popcount(q.twice) < 8) triples[n+1].push_back(q);
            }
            for (auto p : triples[n]) if (!(x & p.twice)) {
                Profile q = p.append(x);
                if (std::popcount(q.twice) < 8) banned.include(step[2][key(q)]);
            }
        }
    }

    void visit(int n, U tied, const Forbidden& banned) {
        ++nodes[n];
        if (n == 10) {
            require(misses<5>(chosen,0,{all_rows}), "surviving ten-column candidate");
            return;
        }
        const auto& pool = options[n];
        auto& next = options[n+1];
        for (int i = 0; i < int(pool.size()); ++i) {
            const Column& c = columns[pool[i]];
            if (c.desc & tied) continue;
            if (n == 0 && (c.type() != type || !c.oriented())) continue;
            chosen[n] = c;
            if (n == 9) {
                visit(10,0,banned);
                continue;
            }
            Forbidden future = banned;
            add(n,c,future);
            next.clear();
            // A shape anchor at n=0 is special. Otherwise keep the columns
            // in increasing lexical order, allowing equality.
            for (int j = n ? i : 0; j < int(pool.size()); ++j)
                if (!future.excludes(columns[pool[j]])) next.push_back(pool[j]);
            if (!next.empty()) visit(n+1,tied & c.tied,future);
        }
    }

    void run(const std::string& title, std::vector<U> marked = {}) {
        U tied = all_rows ^ 1u;
        Forbidden banned{};
        int n = 0;
        for (U x : marked) {
            require(std::popcount(x) >= 2 && !(x & ~all_rows), "marked set out of range");
            tied &= ~(x ^ (x << 1));
            chosen[n].part[0] = x;
            add(n,chosen[n],banned);
            ++n;
        }
        for (int j = 0; j < int(columns.size()); ++j)
            if (!banned.excludes(columns[j])) options[n].push_back(j);
        visit(n,tied,banned);
        report(title,nodes,10);
    }
};

U block(int start, int length) { return ((1u << length)-1) << start; }

int main() {
    // One row belongs to both P and Q. The third part is disjoint from their
    // union. Exclude triples in increasing order of the number of single hits.
    for (int b = 6; b <= 8; ++b) {
        prepare(6,b);
        for (int p = 2; p <= b; ++p) for (int q = p; q <= b; ++q) {
            int r = b+2-p-q;
            if (r < 2 || p+r < 6) continue;
            Search(22).run("triple " + std::to_string(100*p + 10*q + r),
                           {block(0,p), 1u | block(p,q-1), block(p+q-1,r)});
        }
    }
    prepare(6,9);
    for (int p : {2,3})
        Search(22).run("pair " + std::to_string(p) + "+" + std::to_string(6-p),
                       {block(0,p), block(p,6-p)});

    prepare(7,9);
    for (int type : {22,23,24,33,34})
        Search(type).run("ten " + std::to_string(type));
}
