# Bounds and the structure of equality

[Model and summary](README.md) · [Complete Chinese notes](delivery/README.md) · [Executable checks](REPRODUCE.md)

Throughout, a word on a set of columns assigns one ordinary symbol from $Q=\{0,1,2,3,4,5\}$ to each of them. We count row indices, so the initial lower bound even allows a multiset of rows.

## 1. The lower bound and equality

**Theorem 1.** Every array satisfying the separation requirement has at least 1,080 rows. At that size it works if and only if every three-column word occurs five times and every four-column word occurs at most once.

If a target has at most four rows, repeatedly select one as yet uncovered row and another three-column interaction on that row. Each chosen interaction is new because it covers a row missed by all previous choices. At most three choices leave at most one row. Add arbitrary other interactions as needed to reach three. This contradicts the requirement. Summing the resulting bound of five over the $6^3$ words on any fixed triple of columns gives 1,080.

At equality every target occurs exactly five times. Two occurrences of a four-column word would give two different subtriples $T,U$ with at least two common rows. After choosing $U$, two more interactions leave at most one row of $T$. Conversely, two distinct compatible interactions together prescribe at least four columns. When four-column words do not repeat, each other interaction covers at most one target row. Any three leave at least two out of five. This last implication works with multiplicity **at least** five.

### Holes, a matching and a slice

Suppose equality holds and write the array as $D$. Omitting column $i$ leaves $1296-1080=216$ absent four-letter words, the hole $H_i$. Every triple in this projection has exactly one missing fourth symbol. Thus any three coordinates of $H_i$ determine the fourth and $H_i$ is a Latin cube written as a relation.

Fix an ordered pair of columns $A,B$, and let $p=(x,y,z)$ be a word on the other three. The five rows over $p$ give a matching of size five on $A,B$ by four-column uniqueness. Let $F(p)$ be its unused $A$ symbol. Put

$$
L_f=\{p:F(p)=f\},\qquad T_{ab}=\{p:(a,b,p)\in D\}.
$$

Each $L_f$ is the graph of a Latin square. For example, for fixed $x,y$ exactly five of the six $z$ occur with $A=f$, once each. The six layers partition $Q^3$. For fixed $a$, the six disjoint $T_{ab}$ partition all layers other than $L_a$. Each table has 30 points, uses each symbol five times on each axis, and never repeats a two-coordinate projection. This accounts for all 180 rows in the slice $A=a$.

## 2. An explicit upper bound

**Theorem 2.** An array with 1,086 rows exists.

Write $x=3b+r$ with $b\in\{0,1\}$ and $r\in\{0,1,2\}$. Apply each simultaneous residue permutation $3b+r\mapsto 3b+\sigma(r)$ to every one of the [59 listed seeds](delivery/upper_1086.md), and use the four column orders `01234`, `10324`, `23014`, `32104`. Take the union. The [generator](delivery/generate_1086.py) checks disjoint orbits and canonical seed choices.

| Orbit size | 3 | 6 | 12 | 24 |
|---|---:|---:|---:|---:|
| Number of orbits | 2 | 6 | 15 | 36 |
| Rows | 6 | 36 | 180 | 864 |

The remaining verification is finite. On every column triple, the multiplicity of $(x,y,z)$ is $5+\mathbf1_{x=y=z}$. All five four-column projections are injective. Run `python -B reproduce.py quick` to check these assertions entry by entry against the generated data and compare with the [archived CSV](delivery/upper_1086.csv). Theorem 1 proves sufficiency. The [independent verifier](delivery/verify.py) also computes the maximum coverage by three other interactions using exact sets of row indices. The worst-case residual is two for 2,100 targets and three for 60.

No constant row occurs. A row that could be removed would have to use only triples of multiplicity at least six, forcing a constant row. In fact the [weighted inequalities](delivery/overlap.md) give the stronger bound $|D\cap C|\le984$ for any equality array $D$ and this construction $C$. At least 102 removals and 96 insertions would be needed even after relabelling.

## 3. Optimality with synchronized residues

**Theorem 3.** Suppose, after independent relabelling within each column, all six simultaneous permutations of the residues above preserve the row multiset. Then at least 1,086 rows are necessary. The four column orders used in the construction are unnecessary for this lower bound.

Assume $N=1080+k$ with $0\le k\le5$. For each triple of columns the total excess above multiplicity five is $k$. The group orbits of words on those columns have size three if all residues coincide and six otherwise. Excess is constant on each orbit, so $k=0$ or $3$. For $k=3$ exactly one size-three orbit has excess one on each word, for each triple of columns.

Fix a residue $r$. Keep rows using only $B=\{r,r+3\}$, written as binary words in a table $W$. For a triple over $B$, let $m$ and $c$ be its multiplicities in $W$ and the original table. Swapping the other two residues pairs up all supporting rows outside $W$. Hence $m\equiv c\pmod 2$.

* For $c=5$, if $m\ge3$, two such rows agree in one more column. Another interaction covers them both, and two more suffice to violate separation. Thus $m=1$.
* For $c=6$, if $m\ge4$, keep two specified positions and specify one free position first as $r$, then as $r+3$. These two interactions cover all $m$ rows. A third leaves at most one. Thus $m=0$ or $2$.

When $k=0$ the binary table has eight rows, all triple projections injective. Minimum Hamming distance at least three would give eight disjoint radius-one balls of size six in a space of size 32. When $k=3$ there are seven singletons and a word of multiplicity zero or two on each triple. Seven rows are excluded by the same ball count.

In the remaining nine-row case every column has a five-to-four majority. Recode the majority bit as zero in each column. The doubly covered word on each triple must be `000`. Deleting an occurrence of `00000` would give the impossible eight-row case. If there is no such occurrence, let $n_j$ count rows of Hamming weight $j$. Every triple has two all-zero occurrences, every pair has three, and every coordinate has five zeros. Counting by rows gives

$$
4n_1+n_2=20,\qquad
6n_1+3n_2+n_3=30,\qquad
4n_1+3n_2+2n_3+n_4=25.
$$

Nonnegativity of $n_2=20-4n_1$ and $n_3=6n_1-30$ forces $n_1=5$, $n_2=n_3=0$ and $n_4=5$. Ten rows cannot fit. This proves Theorem 3. The argument uses the symmetry of multiplicities throughout.

## 4. At least twelve occupied intersections

**Theorem 4.** Partition $Q^3$ into six disjoint Latin-square graphs. Discard one and partition the other five into six tables with the three properties in Section 1. At least 12 of the 30 layer–table intersections are nonempty. In particular every ordered pair $A,B$ of an equality array gives at least 72 occupied intersections across the six values of $A$.

The theorem is local. The tables and layers need not be isomorphic. The [original proof](delivery/layer_support.md) and the finite steps below make no symmetry assumption on a five-column array.

### Two finite lemmas

**Lemma A.** A table is uniform if its intersection with each layer uses every symbol on every axis the same number $k$ of times within that layer. Such a nonempty intersection is a $k$-plex. The only possible positive multiplicity partitions for a uniform table are $5$, $3+2$, and $2+2+1$. On a common layer, two 3-plexes from the second type overlap in at least six points, and two 2-plexes from the third type overlap in at least two.

Here is the classification used in [the full lemma](delivery/plex.md). Each pair projection misses a perfect matching. Normalize two missing matchings to identities. The third is a permutation up to conjugacy, so one choice per cycle type suffices. Fill the 30 off-diagonal positions respecting the other two projections. There are 240,096 normalized tables. Testing six axis orders and the 720 permutations on the first axis, with the other relabellings forced by the two missing matchings, leaves 4,260 representatives.

A transversal outside a Latin square forbids 18 of its cells by pair collisions, excluding $4+1$. For the other multi-layer partitions, [the checker](delivery/check_plex.cpp) enumerates disjoint plexes within each table and extends them by Latin rows. It rejects repeated pairs or reuse of a point in another layer. Unoccupied layers may be ordered by their top-left symbols. After five layers the last one is forced. For $3+2$ extending only the 3-plex is a relaxation sufficient for the overlap test.

| Partition | Splits tested | Survivors at the last tested step |
|---|---:|---:|
| $3+2$ | 146,583 | 2 first-layer extensions |
| $3+1+1$ | 7,387 | 0 |
| $2+2+1$ | 28,778 | 82 extensions of one split |
| $2+1+1+1$ | 1,721 | 0 |
| $1+1+1+1+1$ | 69 | 0 |

Transport the marked plexes by every axis permutation and relabelling between the surviving Latin squares. A row permutation and the image of the first column determine the symbol permutation, and then the first row determines the remaining column images. Testing all cells yields families of 32 marked 3-plexes and 27 marked 2-plexes on the respective targets, with minimum intersections six and two.

Consequently at least two of the six tables must be nonuniform. Otherwise subtraction from the layer totals forces the last one to be uniform too. Let $u,v$ count the $3+2$ and $2+2+1$ tables. Each 3-plex is alone among 3-plexes on its layer, so the remaining multiplicity three needs at least one 1-plex. Hence $u\le v$. The $2v$ marked 2-plexes from the third type occupy distinct layers. At least $v$ of these layers receive no 1-plex. Each needs two more 2-plexes from the second type, giving $u\ge 2v$. Then $u=v=0$, and 5-plexes alone cannot fill a layer of multiplicity six.

**Lemma B.** Four transversals in distinct layers, pairwise disjoint on all pair projections, together with any fifth whole layer cannot be partitioned into two such tables.

Join points agreeing in two coordinates. The transversals and the whole layer give a bipartition, so the only choices are independent colour exchanges on components. For each component form the 18 differences of colour counts on the coordinate-symbol planes. A balanced partition is equivalent to signing these vectors to sum to zero. The [enumeration](delivery/sixteen.md) tries all four choices of layer axis on every Latin-cube main class, every eligible quadruple of transversals, and both unused layers. There are 5,349 quadruples and 10,698 failed balancing tests. [The program](delivery/check_sixteen.cpp) asserts both the single-layer and joint counts are zero.

### Support graph and reduction to a cycle

Join each layer to the tables it meets, weighting an edge by intersection size. Weighted degrees are 36 and 30. A component on $l$ layers and $t$ tables has $6l=5t$, forcing connectivity. Ten edges would give a tree. Restricting weights to any one of the 18 planes gives prescribed vertex sums six and five. Successively removing leaves shows uniqueness, so every plane has the same edge counts. This violates Lemma A.

Suppose there are eleven edges. Each layer has degree at least two, so one layer $H$ has degree three and the others have degree two. Let $p$ tables lie in single layers. Each leaves a transversal in its layer. The remaining table degrees $d_j$ satisfy $\sum_j(d_j-2)=p-1$. Thus $p\ge1$. If $p\ge4$, remove four single-layer tables. Their remaining transversals and the fifth layer would partition into two tables. A repeated pair among the transversals would occur at least three times including the fifth layer. Without such a repeat Lemma B applies. Hence $p\le3$.

Let $c_j$ count the whole transversals arriving at table $j$ from degree-two layers with a single-layer table. We must have $c_j\le d_j-2$. Otherwise at most one intersection is left, with uniform counts by subtraction. This yields $4+1$, $3+1+1$, $2+1+1+1$ or five ones, excluded by Lemma A. At most one single-layer table lies in $H$, so

$$
p-1\le\sum_j c_j\le\sum_j(d_j-2)=p-1.
$$

All inequalities are equalities. In particular $H$ has a single-layer table. Remove all single-layer table vertices, then their degree-two layer neighbours other than $H$. This is leaf removal. The remaining connected graph is 2-regular. Regard its $6-p$ layers as a cycle, the intervening tables as edges labelled $c_j$. The labels sum to $p-1$. A transversal $Q_0$ in $H$ is divided into two nonempty pieces between its incident edges.

### Local collision counts

A point outside a Latin square forbids three distinct points of the square by sharing a pair. For $t$ points of an outside transversal these $3t$ points are distinct since no two transversal points share a symbol.

An edge incident to $H$ cannot have label one. With a whole transversal and at most five points of $Q_0$ it needs at least 19 points from the neighbouring layer. The whole transversal already forbids 18 of its 36 points.

Nor can two consecutive edges starting at $H$ both have label zero. Write the layers as $H,D_0,E$. If the first table takes $t$ points of $Q_0$, then $30-t\le36-3t$, so $1\le t\le3$. Its complement $R$ in $D_0$ has $6+t$ points, all needed by the second table. On each axis exactly the $t$ symbols of the chosen transversal points occur twice in $R$, all others once.

Count exclusions from $R$ in $E$ with multiplicity. A collision needs two points sharing a symbol. For a chosen $(x,y,z)$ the two points of $R$ with first coordinate $x$ must be $(x,y,z')$ and $(x,y',z)$, forced by the two pair conflicts. Their only possible common exclusions in another layer are $(x,y,z)$ and $(x,y',z')$. The former belongs to $H$. Each repeated symbol therefore contributes at most one colliding pair. Subtracting all pairs remains a lower bound even for triple collisions. At least $3(6+t)-3t=18$ distinct points are excluded, while the second table needs $24-t\ge21$ points from $E$.

For $p\le2$ both edges at $H$ must have label zero. The next edges in the two directions are distinct and both positive, exceeding the budget. Thus $p=3$. On the triangle, a label two incident to $H$ would leave two consecutive zeros in the other direction. Only labels $0,0,2$ remain, with two opposite the vertex $H$.

### The final finite exclusion

Each incident table must take three points of $Q_0$. For a chosen triple $S$ the nine forbidden points in $D_0$ are exactly $R$. The opposite table contains $R$ and two whole transversals $Q',Q''$. For each pair projection, $D_0,E$ already contribute two points to the three remaining tables. Thus the three transversals must have disjoint pair projections. Also $R$ must avoid both whole transversals on every pair.

The [census proof](delivery/census6.md) starts with 720 permutations, obtains 9,408 reduced squares and 12 main classes, and uses a canonical first face, its stabilizer and a final test over all 24 faces of each cube. The generated 264,248 main classes allow permutations of the four positions and independent symbol relabellings. Testing each position as layer index suffices since the other three axes are interchangeable.

For every admissible triple of transversals choose one as $Q_0$ and one remaining layer as $D_0$. Mark the cells of $D_0$ forbidden by $Q',Q''$. A point of $Q_0$ is eligible if all three cells it forbids are unmarked. Check all three-element subsets of eligible points by counting the 18 planes in $S\cup(D_0\setminus R)$.

| Eligible points | 0 | 1 | 2 | 3 | 4–6 |
|---|---:|---:|---:|---:|---:|
| Designations | 5,037,469 | 302,818 | 12,776 | 596 | 0 |

Across 1,056,992 axis choices there are 594,851 triples and 5,353,659 designations. None of the 596 sets has five points on every plane. This excludes eleven edges and proves Theorem 4. No step asserts existence with twelve.

`python -B reproduce.py layers` runs both lemmas, the [cached transversal implementation](delivery/check_layer_support.cpp) and an [alternate traversal](delivery/check_layer_alternate.cpp) using the four-line checker's uncached transversal generator. The two traversals share the census. For independent regeneration see [Reproduction](REPRODUCE.md).

## 5. How to interpret the remaining reductions

The [unrestricted CNF](delivery/exact.py) has one variable per ordinary row and one per possible hole entry. For each four-word exactly one of six extensions or its hole bit is true. For each projected triple exactly one of the six corresponding hole bits is true. Thus five distinct fourth symbols have a unique extension, giving exactly five rows. Conversely any equality array sets all bits uniquely. The model has 14,256 variables and 211,680 clauses. Exporting it does not decide satisfiability.

For a [specified legal hole](delivery/frame4.md), remove its 216 points from the 2,160 four-words with at most one star. The remaining lines have length six. A proper six-colouring corresponds to a completion with that hole. In the [quadratic criterion](delivery/solve/quadratic.md) a four-bit label is constrained to have exactly one nonzero two-bit half. The coordinate functions have zero line sums over the binary field. Require odd parity of the number of nonzero first halves on each line. The three nonzero values in each half then have equal parity within that half by the zero sums, and all six multiplicities are odd. Their sum is six, so each is one. This gives the colouring. The converse follows by assigning the six labels to the colours.

The proof of the line-space dimensions, independent equation selection and anchoring is in the linked notes. With just the anchor, $4(909-5)=3616$ free bits give $1938+1034=2972$ equations. Fixing an eligible ordinary face containing the anchor gives 2,980 bits and $1656+911=2567$ equations. A choice of two legal faces at that same location with the same anchor names takes one extra bit. The general question still quantifies over the hole. The 24-point obstruction, the [two-face certificates](delivery/gate/gate.md) and the [pure-cycle uniqueness theorem](delivery/cyclic/distinct.md) each have their own input restrictions.
