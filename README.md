# Three-way separable detecting arrays on five six-level factors

[中文全文与结果表](delivery/README.md) · [Proofs](RESULTS.md) · [Topic index](INDEX.md) · [Reproduction](REPRODUCE.md) · [Reuse](REUSE.md) · [Sources and chronology](PROVENANCE.md)

## Abstract

How many tests are needed if every assignment to three factors must survive interference from any three other assignments in at least two tests? For five factors with six levels each, this collection establishes

$$
1080 \le N_* \le 1086.
$$

The upper bound comes from 59 seeds. A counting and parity argument proves that 1,086 is optimal **under simultaneous permutations of the three residue classes**. At 1,080 rows the problem is equivalent to a super-simple orthogonal array of strength three and index five. We give necessary conditions for such an array without assuming symmetry, including a lower bound of 12 nonempty intersections in every five-layer by six-table partition of a slice. The proof combines combinatorial reductions with finite classifications.

**The existence of a 1,080-row array remains undecided here.** The same holds for the restricted question with a pure cyclic shift of the five columns. Neither an unrestricted optimum nor attainability of the 12-intersection bound is claimed.

## Model

Rows are indexed tests in $\{0,\ldots,5\}^5$. An interaction $T$ fixes three distinct column positions and their respective values. Write $R(T)$ for the set of row indices agreeing with it. For each $T$ and every choice of three distinct interactions $U_1,U_2,U_3$ different from $T$, require

$$
\left|R(T)\setminus\bigcup_{i=1}^3 R(U_i)\right|\ge 2 .
$$

The other interactions may use any triples of positions. The parameters are $d=3$, $t=3$, $\delta=2$. Row repetitions are allowed by the model. Equality in the lower bound excludes them. Here $\mathrm{SSOA}_5(3,5,6)$ means that every three-column word occurs five times and every four-column word occurs at most once.

## Check the construction

Run from the repository root with Python 3.12 and its standard library. The first command checks file hashes, regenerates the CSV, verifies all interaction supports and checks the unrestricted SAT encoding. The second runs just the independent verifier.

```sh
python -B reproduce.py quick
python -B delivery/verify.py delivery/upper_1086.csv --rows 1086
```

| Evidence | Result |
|---|---|
| [Construction](delivery/upper_1086.md) · [seeds and generator](delivery/generate_1086.py) · [array](delivery/upper_1086.csv) | 1,086 distinct rows, no four-column collision |
| [Direct support check](delivery/verify.py) | The worst-case residual is exactly two rows for 2,100 targets and three rows for 60 targets. |
| [Integer overlap certificate](delivery/overlap.md) | A hypothetical 1,080-row array shares at most 984 rows with this construction, even after relabelling. |
| [Layer theorem](delivery/layer_support.md) · [finite verifier](delivery/check_layer_support.cpp) | For every ordered pair of columns, at least 12 of 30 cells per slice and at least 72 across the six slices are occupied. |
| [Pair graph](delivery/cut.md) · [cross-pair restriction](delivery/one_repeat.md) | At least nine of ten graphs on 36 value pairs are connected. The only possible disconnected type is $5+31$. |
| [Automorphisms](delivery/group12.md) · [transitive case](delivery/transitive.md) | The full group has order at most 12. If it acts transitively on the five columns it is cyclic of order five. |
| [Single-hole reduction](delivery/solve/quadratic.md) | Given a legal hole, fixing colour names on an anchor line gives 3,616 binary variables and 2,972 equations of degree at most two. The available [exporter](delivery/sparse_frame.py) implements the earlier 7,942-equation criterion. |

## Reading paths

1. [The main proofs in English](RESULTS.md) develop the bounds, the equality model, the layer argument and the finite checks on which it depends. [The complete notes in Chinese](delivery/README.md) link to individual proofs, scripts and certificates.
2. [The classification index](INDEX.md) includes order-five and order-six catalogues, hole geometry, symmetry restrictions, rank arguments, colouring, and the scope of local exclusions.
3. [The reproduction guide](REPRODUCE.md) separates inspection of a saved witness, replay on an archived catalogue, and regeneration of a classification. The principal checks run offline.
4. [The reuse guide](REUSE.md) gives runnable examples for testing data, working with the census, and exporting decision problems.

This is a research archive with mathematical proofs and executable finite checks. The statements have not been formalized in a proof assistant. Sources, historical checkpoints and citation guidance are in [PROVENANCE.md](PROVENANCE.md).
