#include "lifting.hpp"

int main(int argc, char **argv) {
    require(argc == 3, "usage: lift six.txt five.txt");
    std::ifstream six(argv[1]), five(argv[2]);
    require(six.good() && five.good(), "need both input lists");
    static Lift<11,6,4,1,3> four;
    static Lift<11,5,5,0,7> five_hits;
    static Lift<13,5,4,0,5> nine;
    while (six >> std::ws && !six.eof()) {
        four.read(six, 11);
        four.run();
    }
    four.counts.print("ten, four");
    require(four.counts.input == 1871 && four.counts.assignments == 2662 &&
            !four.counts.tuples, "four-column audit");

    int a, b, c, used, count = 0;
    while (five >> a) {
        require(bool(five >> b >> c >> used), "bad five-header");
        if (a == 6 && b == 4 && c == 3 && used == 4) {
            // This cannot be a suffix once disjoint parts have total >=8.
            nine.read(five, 13);
            require(!nine.suffix_possible(), "unexpected 6+4+3 suffix");
            ++count;
        } else if (a == 5 && b == 8 && !c && used == 8) {
            nine.read(five, 13);
            nine.run();
        } else {
            require(a == 7 && b == 4 && !c && 2 <= used && used <= 4, "unexpected record");
            five_hits.read(five, 7+used);
            five_hits.pad(7+used);
        }
    }
    require(six.eof() && five.eof() && count == 4, "bad input or multiplicity");
    nine.counts.print("nine, four");
    five_hits.counts.print("ten, five");
    require(nine.counts.input == 36 && nine.counts.retained == 23 &&
            !nine.counts.tuples, "nine-dimensional audit");
    require(five_hits.counts.input == 601240 && five_hits.counts.retained == 17045 &&
            five_hits.counts.assignments == 57879 && five_hits.counts.tuples == 1056,
            "five-column audit");
}
