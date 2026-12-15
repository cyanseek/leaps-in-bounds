# Mixed-radius slices in the ternary cube

This directory checks two finite exclusions. In a ternary matrix whose
rows cover all targets, every target must agree with some row in at
least five coordinates.

| columns | rows excluded | consequence |
| ---: | ---: | :--- |
| 9 | 13 | K₃(9,4) ≥ 14 |
| 10 | 11 | K₃(10,5) ≥ 12 |

A smaller cover can be padded with arbitrary rows. The [known
12-row construction](https://leapsinbounds.org/constants/ternary-covering-code-10-5/)
therefore gives equality in the second case. These are computational
claims for independent checking. A Leaps in Bounds certificate would
require a separate formal proof.

## Running the check

A C++20 compiler and Python 3.9 or later suffice. There is no download,
solver, random seed, floating-point pruning or search cutoff.

~~~sh
python3 replay.py --controls
NATIVE=1 python3 replay.py
~~~

The second command runs everything serially, including the controls.
Omit the optional environment setting for a portable build, or set CXX
to another compiler. Temporary storage holds only small lists and
executables. The largest global table uses about 130 MiB. Search counts
appear below and in the plain text .out files. The counts for the final
two searches are numbers of visited prefixes by depth. They include
only recursive calls, so a node discarded for having no children need
not appear. A list may represent some orbits more than once.

The positive controls are taken from the MIT-licensed
[Leaps in Bounds repository](https://github.com/daniel-munro/leaps-in-bounds/tree/ebb66e3571adc454b22da5ad4ee391ac09704bf2/certificates/ternary-covering-code)
(copyright 2025 Daniel Munro). The 9-coordinate fixture is the pair
of cosets supplied by daniel-munro. The 10- and 13-coordinate fixtures
are the words supplied by himin397. These controls are existing
constructions. They provide no evidence for an improved upper bound.
The program checks all 19,683, 59,049 and 1,594,323 targets, respectively.
It tests the agreement recursion and prefix restoration against the
same examples, then checks every single deletion. Each omitted row
leaves at least one uncovered target. Two different prefix lengths are
tested at length ten.

## A prefix and its neighbours

For an arbitrary set of k columns, choose a symbol in each. Write S for
the set of rows having the chosen symbol in a column, and hᵢ for the
number of chosen sets containing row i. On the remaining coordinates
each row contributes a ball of radius R − k + hᵢ. The union must be the
whole suffix cube. We may increase any radius to get a necessary test.

When no row is hit three times, write d and s for the counts of double
and single hits. A useful test applies whenever every (k+1)-choice with
no triple needs at least L doubles. If d < 3 then

~~~text
s ≥ (3 − d)(L − d).
~~~

At least 3 − d symbols of any further column miss every double. Each
has to contain L − d single hits, and their row sets are disjoint.

A successful suffix cover is only a first test. For a selected set S,
split its complement into the two other symbols Y,Z. Changing to Y
loses one unit of radius on S and gains one on Y. Both changes must
still cover the suffix. In lifting.hpp we try every S and unordered
split that works. The selected sets, with repetition, must have the
prescribed row sums hᵢ. We generate their multisets in a fixed order,
largest intersection with the high-radius rows first. A remaining
demand greater than the number of slots times that intersection size
is impossible. The last set is forced. For each resulting tuple,
restore one full column at a time by checking both alternatives on
every previously restored prefix, hence all combinations. Splits on
different columns are independent choices.

## Enumerating the suffixes

### Six coordinates

The four-column slice of a putative 11 by 10 cover has radii 3,2,1
when there are no triples. First allow three radius-3 rows and eight
radius-2 rows. The number of distinct large centres can be taken to be
three. With fewer, replace redundant copies by arbitrary distinct
centres, or promote smaller balls if there are fewer than three large
slots. In either case at least one of the new large balls can have
its radius reduced by one without losing coverage. The check below
also rules that out.

In six.cpp classify the triple coordinate by coordinate. Each column
is constant, isolates one of the three rows, or has all entries
different. Sort the three isolation counts and use row and letter
permutations. This gives 57 choices with distinct rows. At most 360
points remain uncovered. A small ball contains 73 points before
intersecting with this residue.

At every step rank the remaining small centres by descending gain
(number of residual points covered), breaking ties stably from the
parent order and initially by word number. Branch on the first member
of a desired completion in that order. Earlier candidates can be
removed for the rest of that branch. The chosen gain bounds every
later gain, so a centre whose gain plus that bound for the other
slots is insufficient may also be removed. The sum of the best
available gains must reach the residue size. If a covering finishes
early, add every possible unused row, including duplicates and rows of
gain zero. In particular duplicates among small balls need not be
chosen before a covering is complete.

One search leaf needs only seven small balls. Another 1,142 use all
eight. After the free last word there are 729 + 1,142 = 1,871 rows in
the list. None permits a large radius to decrease. Test **every**
subset of the eight small balls at radius 1 instead of 2. The 2,662
passing profiles yield zero four-set tuples in lift.cpp. This test
allows empty parts. We have proved

> **T4.** Every four-column choice with no triple has d ≥ 4.

### Five coordinates

In five.cpp a triple (a,b,c) denotes a balls of radius 2, b of radius
1 and c singletons. Distinct large centres suffice when searching for
existence, since a redundant large ball can always be moved. When a
full list will be lifted, we justify distinctness separately below.

Send a closest pair of large centres at distance j to 00000 and the
word with j low digits 1. The latter is the smallest positive word of
weight at least j. Choose the remaining large words in increasing
order at mutual distance at least j. Interchange the two nonzero
symbols in a column where all previous entries are zero to require
the first nonzero entry to be 1. In either suffix enumeration, adjacent
coordinates still identical on every selected row can be arranged
with the larger digit at the less significant position in the next
word. These choices lose no covering. Among equivalent completions
take one with lexicographically earliest selection transcript in the
branch orders above. A forbidden digit or descent could be changed
while preserving each prior selected word. The new word has the same
gain at every prior step and smaller number. Either it or another
word is selected earlier, contradicting that choice of transcript.

For the small balls, if the residue has u points and r small balls
remain, some ball must gain at least ceil((u−c)/r) when u > c.
Branch on the first such ball in gain order. A greedy set of pairwise
distance at least 3 needs distinct small balls or singletons. This
packing bound is used even if the packing is not maximum.

| a,b,c | leaves before padding |
| :--- | ---: |
| 4,9,0 | 0 |
| 5,7,1 | 0 |
| 6,3,4 | 0 |
| 7,0,6 | 0 |
| 5,8,0 | 36 |
| 6,4,3 | 4 |
| 6,4,0 | 0 |
| 7,4,0 | 23,344 |

The last list has 9, 192 and 23,143 leaves using two, three and four
small balls respectively. All unused small centres are filled freely.
The checks reject any unexpected early completion or spare singleton
outside this padding rule. A duplicate large centre in the 5,8,0 or
6,4,3 case would give a cover after dropping it, hence also one of
types 4,9,0 or 5,7,1 by padding and increasing radii. Likewise a
duplicate in 7,4,0 would give 6,4,0. All three are impossible.

## Reducing the column search

A pair consists of one part from each of two distinct columns. Suppose
these parts are disjoint. Call their union red. If only an upper bound
on its size is given, enlarge it to that size. Promoting a zero hit to
a single hit can only help the covering and the necessary tests below.

In length ten use T4. In length nine the first four negative entries
of the five-coordinate table give the following necessary rule for
four columns with no triple, by increasing radii when needed.

~~~text
d ≥ 5, and if d = 5,6,7 respectively then s ≥ 8,4,1 respectively.
~~~

In particular, a three-column choice always has a double or triple:
with d = 0 the single-hit inequality would require 12 or 15 rows
respectively. Every part in every remaining column therefore meets
red. For two such columns and parts x,y with no common red row, the
four-column counts, after promotion, are

~~~text
d = red in the union + nonred in the intersection
s = red outside the union + nonred in exactly one part.
~~~

Enumerate columns on the red and other rows with these pair tests.
For length nine also apply the three-column single-hit inequality when
a part contains just one red row. The search sparse.cpp has no
eight-column completion with five red rows at length ten and no
seven-column completion with seven red rows at length nine. Hence
disjoint parts have total size at least 6 and 8 respectively.

No part is empty, since another column has a part of size at most
3 or 4. At length nine a singleton would leave two parts of size at
least 7 in each other column. At length ten a singleton forces the two
parts avoiding it in every other column to have size 5, so the same
row is a singleton everywhere. Select this singleton four times and
use the two other symbols on the remaining six coordinates. The ten
other rows would give a binary radius-one covering of length six.
We can take its words distinct by replacing duplicates. Counting both
parities forces five words of each parity, as 4·6 + 6 < 32. Among five
even words the sum of pair distances is at most 6·6 = 36, by counting
separated pairs in each coordinate. At least two distinct pairs have
distance 2, since 2 + 9·4 > 36. Each gives two common odd neighbours.
These four coincidences cost at least four in the size of their union:
at a common neighbour the edges from the two selected pairs form a
forest, hence cost at least their number. At most 5·6 − 4 + 5 = 31
odd words are covered. Thus both searches may insist on parts of
size at least two.

### Length nine

The four suffixes of type 6,4,3 fail the size tests just proved.
Of the 36 of type 5,8,0, 23 pass those tests. None has a restorable
four-set tuple. Consequently the four-column rule improves to

~~~text
d ≥ 8, or d = 7 with s ≥ 1, or d = 6 with s ≥ 5.
~~~

Use this rule and the three-column inequality with L = 6 for the
case of exactly eight red rows in sparse.cpp. Here each pair of suffix
columns must also respect the size-8 rule, and triples and quadruples
of suffix columns themselves must obey the new constraints. No
completion survives. In both nine-coordinate cases the code checks
that a repeated suffix column would fail the pair test before
requiring distinct columns.

Finally nine.cpp uses total size at least 9 for every disjoint pair.
The sum of the two smallest parts of a 13-row partition is at most 8,
so columns cannot repeat. Enumerating the eight possible smallest
shapes, with the three- and four-column rules, gives no full matrix.

### Length ten

Choose five columns with no triple. Deleting one at a time leaves
at least four doubles each time by T4. Each original double survives
three deletions. Thus 3d ≥ 20, or d ≥ 7. This counting step is
important: a radius-two ball in the five-cube may itself allow a
decrease in radius.

For d = 7 use the 7,4,0 list. Padding gives 601,240 entries. The
minimum part, pair and T4 tests and its three-column consequence keep
17,045. Trying every subset of the four small balls at radius zero
gives 57,879 profiles. Across these, the lift generates 1,056 tuples
(counting multiplicities) and visits 3,728 restoration nodes without
a solution on GCC 13.3. The order of tied splits can affect node counts. Hence

> **T5.** Every five-column choice with no triple has d ≥ 8.

In ten.cpp first exclude a triple of parts with exactly one double
and 6, 7 or 8 single hits, in that order. Fewer than six violate the
three-column inequality from T4. The first two marked parts intersect
in one row and the third avoids both. For sizes p ≤ q of the first
two and size r of the third, try all p,q,r ≥ 2 with p+r ≥ 6 and
p+q+r = s+2. While excluding s, we only assume that every such triple
has at least s singles. The marked columns are deliberately partial.
Only their specified parts are used, even in the final coverage test.

Next exclude a disjoint pair of total size 6, with sizes 2+4 or 3+3,
using the new minimum of nine singles when d = 1. Apply the total of
at least 7 to all remaining pairs and try all five smallest shapes.
Among the last shape, 3,4,4, there are 837 surviving matrices at depth
ten. Each has an uncovered target. No group of branches is omitted
on the basis of a failed heuristic search.

## Symmetry and implementation checks

Use the first two part sizes in increasing order as a shape key. With
no marked sets, fix a minimum-key column, grouping rows by increasing
part size, and try all remaining columns in lexicographic order. In
the other searches start with the marked row classes instead. A column
uses symbols in order of first occurrence. Rows within the same
initial class are lexicographically sorted, so a descent is forbidden
only between adjacent rows that still agree on every chosen column.
For marked sets, equal histories need not be adjacent, which merely
leaves extra representatives.

These row, column and symbol conventions can be imposed together:
take a lexicographically least column-major representative under the
allowed row permutations, independent symbol permutations and
permutations of the remaining columns. Any of the forbidden exchanges
would make it smaller. The first fixed column need not precede the
others in this order.

The ten-column search caches forbidden next parts by the disjoint
sets of double and single rows. If x meets a double the prefix has
a triple and neither T4 nor T5 applies. Otherwise the new doubles are
the old doubles together with x intersected with the singles, and the
new singles are the symmetric difference of x and the old singles.
A part forbidden by an earlier prefix stays forbidden. The test at a
full matrix is an independent recursion on exact agreement counts.

## Two longer lengths

Suppose there are m rows and n columns and **all** pairs of columns
realise every ordered pair of symbols. Write a for the number of
agreements of a row pair, and in each column put
A = Σ binom(s,2), F = Σ binom(s−2,2) over its three part sizes s.
Every size is at least 3. A part of size s splits into three nonempty
pieces in any other column. The largest possible sum of binomial
coefficients of their sizes is binom(s−2,2). Thus

~~~text
Σ binom(a,2) ≤ (n−1)/2 · Σ F,        Σ a = Σ A.
~~~

For m = 11 and n = 12 the shapes 3,3,5 and 3,4,4 give (A,F) equal
to (16,3) and (15,2). Summing binom(a,2) ≥ 3a − 6 is already
contradictory since each 3A − 11F/2 is at least 31.5 and 12·31.5
exceeds 6·55.

For m = 13 and n = 11 the slack in that inequality is
(a−3)(a−4)/2. Each part of size 3 supplies 9 slack, since its three
row pairs agree in that column only. In a part of size 4 the six
pairs have 16 agreements in total, six in that column and one in each
other column. Their positive deficits below three therefore sum to
at least two. Each pair contributing a positive deficit has at most
two agreements, so it contributes to at most two such parts. Slack
dominates the positive deficit, and pairs already counted in a part
of size 3 cannot also be in a part of size 4. We can credit one
additional unit per part of size 4. The resulting per-column lower
estimates for 3A − 5F plus slack are

| shape | A | F | credit | estimate |
| :--- | ---: | ---: | ---: | ---: |
| 3,3,7 | 27 | 10 | 18 | 49 |
| 3,4,6 | 24 | 7 | 10 | 47 |
| 3,5,5 | 23 | 6 | 9 | 48 |
| 4,4,5 | 22 | 5 | 2 | 43 |

Again 11·43 > 6·78. In both cases some pair of columns has an empty
cell. Fix its two symbols and delete those columns. Every row has
spent at least one error. The resulting covering would contradict
one of the two exclusions above. This gives K₃(11,5) ≥ 14 and
K₃(12,6) ≥ 12.

These checks and the reduction were developed with Codex. The
construction credits above refer to the existing upper bounds.
