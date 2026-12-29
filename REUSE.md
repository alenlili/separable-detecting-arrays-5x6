# Reusing the results and tools

[Overview](README.md) · [Proofs and hypotheses](RESULTS.md) · [Topic index](INDEX.md) · [Reproduction](REPRODUCE.md)

## Choose the result that fits the input

| Starting object | What transfers | Boundary |
|---|---|---|
| A test suite with repeated rows allowed | The lower-bound argument and the support-union procedure in [verify.py](delivery/verify.py) | The script fixes five columns, six symbols and three competing interactions. Adapt those constants together for other parameters. |
| A group acting on symbols | [The orbit-excess and parity argument](RESULTS.md) and [seed expansion](delivery/generate_1086.py) | The optimum 1,086 requires all simultaneous residue permutations. A cyclic permutation alone does not give the proof. |
| One Latin cube and six tables | [The support graph](delivery/layer_support.md), [uniformity classification](delivery/plex.md) and [component signing](delivery/sixteen.md) | The proof requires a partition of five layers by pair-injective 30-point tables with every single-symbol margin five. It excludes support below 12. |
| Two disjoint augmented tables | [Independent component flips](delivery/exchange7.md) and the [sharp local example](delivery/exchange7.dat) | Each table has 48 points and meets every allowable line once. At most seven components give at most 64 splits up to colour exchange. Embedding the example in a slice is a separate question. |
| A hole or a partial colouring | [Rank-four criterion](delivery/frame4.md), [sparse export](delivery/sparse_frame.md) and [partial obstructions](delivery/halves.md) | An exclusion for one assignment or one hole applies to that input. A general result needs all relevant hole choices and consistent labellings. |
| A fixed labelled pure five-cycle | [Repeated rows determine at most one completion](delivery/cyclic/distinct.md) and [14 additional parity tests](delivery/cyclic/reconstruct.py) | “Repeated” means an ordinary row with a repeated symbol. Both the cycle and the labels are fixed. Existence is still open in this class. |
| Two fixed crossing slices | [Negative probes and their coverage](delivery/gate/gate.md) and [the batching algorithm](slices/delivery/gate.md) | The minima of seven and five certificates are specific to the supplied 121 and 20 records, the stated group and two- or three-face projections. |

## Example 1. Compute a target's worst-case separation

From the repository root run `python -B examples/one_target.py`. The example uses no third-party library. It reads the public CSV, intersects every other support with one target, and computes all unions of at most three intersections. The result for target `(0,0,0)` in columns `(0,1,2)` is six supporting rows, three coverable and three guaranteed survivors.

A support is a Python integer with bit $i$ set exactly when row $i$ matches. Intersections that are identical may be merged. Reusing an intersection cannot improve a union and any set of fewer than three competitors can be padded. For a different number of competitors, adjust the loop and check that enough distinct interactions exist.

For all targets, use the [independent verifier](delivery/verify.py). Supply headerless CSV, one row per test, five single decimal digits in `0..5` separated by commas. The default expected size is 1,080. The row count is part of the test. For a different size use `--rows N`. For example,

```sh
python -B delivery/verify.py delivery/upper_1086.csv --rows 1086
```

The [1,107-row](delivery/upper_1107.csv) and [1,110-row](delivery/upper_1110.csv) data are comparison arrays with different generating rules. Use their actual row counts.

## Example 2. Read one independent Latin-cube representative

```sh
python -B reproduce.py prepare
python -B examples/one_cube.py
```

Each block in [the census manifest](data/census6.json) is a stream of 216-byte ASCII records without line separators. In a record, byte $36x+6y+z$ is the fourth coordinate, encoded as the digit from 0 through 5. [The example](examples/one_cube.py) validates all four triple projections, then counts the points on each level set. A main class allows axis permutations and independent symbol permutations. When combining several cubes, keep their relative maps. Independently normalizing all of them can erase compatibility information.

### Frequently used encodings

* A four-column slice has 180 ordinary words. In [the cyclic manifest](delivery/cyclic/inputs.tsv), formats `index5`, `index2` and `slice2` end with a single 720-digit field. Its groups of four are rows. Use [catalog.py](delivery/cyclic/catalog.py) to validate the different conventions including `cyclic7` and `twist5`.
* Missing four-words can be completed with one star in the omitted position. In an equality array this produces 2,160 rows. Every four-word with at most one star occurs exactly once on each projection. Most programs write the star as 6. The supplementary [slice routines](slices/delivery/README.md) use 0 internally and ordinary values 1 through 6. Their external ordinary data remain zero-based.
* A [crossing input](delivery/gate/cross6.in) has two 720-digit boundaries and two 216-digit words, each containing six squares. A [probe](delivery/gate/double7.dat) records a one-based input number, direction, nonzero row, nonzero column, and a second column or zero. The C++ verifier proves the probes fail and the Python programs check their coverage and optimality in the stated family.
* [One legal hole](delivery/cycle.hole) is given by 216 function values ordered on triples. The [face samples](delivery/solve/faces.dat) have their own layout, described in [the quadratic note](delivery/solve/quadratic.md).

## Example 3. Export the unrestricted decision problem

```sh
python -B delivery/exact.py decision.cnf
```

The file is DIMACS CNF. Write $[w]_6$ for the base-six value of a word, leftmost digit most significant. Variable $1+[w]_6$ selects an ordinary five-word. Variable $7777+1296i+[v]_6$ marks a missing four-word $v$ when column $i$ is omitted, for $i=0,\ldots,4$. The encoding has no symmetry-breaking assumptions. See [the argument](RESULTS.md) for equivalence.

Given a solver's DIMACS `v` lines containing the positive variables of a satisfying assignment, decode and then verify independently.

```sh
python -B delivery/exact.py candidate.csv --decode model.txt
python -B delivery/verify.py candidate.csv
```

The decoder treats unlisted variables as false and checks every clause. A timeout or a partial search gives no nonexistence proof.

## Example 4. Work with a specified hole

```sh
python -B delivery/sparse_frame.py delivery/moments_local_slices.dat --hole delivery/cycle.hole --export sparse.json
```

The positional file supplies a smaller positive control. The exported equation data correspond to the specified hole. Use `points` and `reference` for numbering and colour names. The four rows of 904 bits in an assignment use the least-significant bit first within each row. Reconstruct the tree potentials, check 7,561 chords, then 171 plane parities, restore star values with `star_from_five`, and check 210 extra pairs. [The implementation](delivery/sparse_frame.py) and [the full decoder](delivery/check_frame.py) share the anchor and evaluation order. With an assignment in `bits.txt` use `--assignment bits.txt`. Rejection concerns that bit string.

Other representations include [a binary polynomial system](delivery/binary_model.md), [a scalar system over the field of seven elements](delivery/scalar7.md) and [two independent colouring problems after fixing binary choices](delivery/split.md).

## Attribution and redistribution

Identify the exact theorem, hypothesis, file and snapshot when reporting a result. Preserve the literature references for the particular method or classification. [Provenance](PROVENANCE.md) separates original computations from external inputs. This guide describes technical reuse. No software or data licence has been assigned here.
