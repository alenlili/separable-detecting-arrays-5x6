# Provenance and scope

[Overview](README.md) · [Chinese bibliography](corners/delivery/sources.md) · [Reproduction](REPRODUCE.md)

## Problem and literature

The question is the five-column, six-symbol instance with $d=t=3$ and $\delta=2$ in the notation of Ce Shi, Tatsuhiro Tsuchiya and Chengmin Wang, [*Separable detecting arrays*](https://www.aimspress.com/aimspress-data/math/2024/12/PDF/math-09-12-1657.pdf#page=8), *AIMS Mathematics* 9 (2024), 34806–34826. See Theorem 3.2 and the possible exceptions in [Lemma 4.2 and Theorem 4.3](https://www.aimspress.com/aimspress-data/math/2024/12/PDF/math-09-12-1657.pdf#page=10). Here $v=6u$, $u=1$ and $d+\delta=v-1=5$. An exception to a sufficient existence result leaves the parameter undecided by that result.

The project notes trace this context to [Tang and Yin](https://link.springer.com/article/10.1007/s10114-011-0184-7) and [Shi and Yin](https://doi.org/10.1007/s10623-012-9771-6). The parameter statement above follows the 2024 paper. The earlier Shi–Yin paper was available to the project at bibliographic and abstract level. The [original literature notes](delivery/README.md) and [method-specific references](corners/delivery/sources.md) record the scope of those checks. The open status in this archive describes what the included arguments establish. It makes no claim of priority or exhaustive current literature coverage.

B. D. McKay and I. M. Wanless, [*A census of small latin hypercubes*](https://users.monash.edu.au/~iwanless/papers/hypercubesSIAM.pdf#page=5), *SIAM Journal on Discrete Mathematics* 22 (2008), 719–736, and [their catalogue page](https://users.cecs.anu.edu.au/~bdm/data/latincubes.html) are the external comparison sources for small Latin hypercubes. The project records a one-to-one match of its 264,248 generated classes after canonicalization. [The comparison algorithm](delivery/compare6.cpp) and [the coverage proof](delivery/census6.md) explain what was compared. The public archive contains the project's own generated order-six representatives. Replaying exact historical indices requires the separately supplied external file.

## Evidence and attribution

| Material | Origin and interpretation |
|---|---|
| [1,086-row witness](delivery/upper_1086.csv), [construction](delivery/generate_1086.py) and [proof](delivery/upper_1086.md) | Project construction and counting argument. The generator stores the representatives. The verifier reads only the array. |
| [Independent census data](data/census6.xz) | Concatenation in numeric block order of the 12 output files of [census6.cpp](delivery/census6.cpp). Digests and record counts are in [census6.json](data/census6.json). |
| [Cyclic inputs](delivery/cyclic/upstream.zip) | Fourteen project-generated upstream lists preserved byte for byte. [The input register](delivery/cyclic/inputs.tsv) identifies the proof and generator of each. The ZIP omits redundant copies of those articles and programs. |
| [Slice supplement](slices/delivery/README.md) and [nine-cell supplement](corners/delivery/README.md) | Supplementary project work. The files include explicit controls, timings and sampling evidence. A timing or a sample does not certify exhaustive coverage. |
| [Local algebra](delivery/solve/quadratic.md) | The one-hole criteria are deductive. Enumeration checks the specified fixtures. The [input builder](delivery/solve/rebuild_faces.py) uses three small lists from the [four-link classification](delivery/four_links.md) and a positive control. |
| [Support](delivery/check_layer_alternate.cpp), [orbit](delivery/gate/audit_orbits.py), [face](delivery/solve/audit_three.py) and [cyclic](delivery/cyclic/audit_rank.py) cross-checks | Secondary implementations from the project's verification work, adapted to relative paths. They share inputs with the primary checks. No separate referee report is implied. |

The English exposition, topic index, relative paths, compressed snapshots and command wrappers organize the underlying Chinese proofs and computations. The principal construction, C++ verifiers, Python models, and final certificate data retain their original bytes. The archive has no attached author list, licence, repository address or publication identifier. External authors above are credited for their cited work.

## Research chronology

Dates refer to UTC research records. The file-level dates in [the evidence register](data/history.tsv) come from the original local modification times, which can also reflect edits or incorporation into the collection. They are neither release dates nor a priority record. The register supplies SHA-256 values for the source and the distributed version so that editorial changes can be distinguished from byte-preserved inputs.

| Recorded date | Checkpoint |
|---|---|
| 2026-12-26 | [Construction and restricted optimum](delivery/upper_1086.md), [overlap bound](delivery/overlap.md), [binary model](delivery/binary_model.md) and [moment certificate](delivery/moments.md). |
| 2026-12-27 | [Order-six census and comparison](delivery/census6.md), [group products](delivery/product.md) and [additive restrictions](delivery/abelian.md). |
| 2026-12-28 | [Order-five classifications](delivery/five.md), [slice diversity](delivery/diversity17.md), [matching groups](delivery/signs.md) and [column transitivity](delivery/transitive.md). |
| 2026-12-29 | [Connected pair graphs](delivery/one_repeat.md), [order bound on automorphisms](delivery/group12.md), [rank-four criterion](delivery/frame4.md) and [nonuniformity](delivery/plex.md). |
| 2026-12-29, 13:11 UTC | The recorded range was 1,080–1,086. The uniformity classification had 240,096 normalized tables and 4,260 representatives. |
| 2026-12-29, 13:24 UTC | [Twelve occupied cells](delivery/layer_support.md), [crossing certificates](delivery/gate/gate.md), [quadratic criteria](delivery/solve/quadratic.md) and [fixed-cycle uniqueness](delivery/cyclic/distinct.md) in the final research snapshot. The general bounds were unchanged. |

## How to cite a result

Identify the archive by its title *Three-way separable detecting arrays on five six-level factors*, the research snapshot of 2026-12-29 13:24 UTC, the relative note and section, and preferably the file digest in [SHA256SUMS](SHA256SUMS). For a computational claim identify the input catalogue, the program and whether the list was regenerated. Cite the literature separately when using its definitions, earlier results or external data.
