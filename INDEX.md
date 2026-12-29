# Index of results and methods

[Overview](README.md) · [Chinese results table](delivery/README.md) · [Main proofs](RESULTS.md) · [Reproduction](REPRODUCE.md) · [Reuse](REUSE.md)

Use the filenames as stable search terms. The Chinese titles link to full derivations, exact hypotheses and finite checks. The [unrestricted SAT encoder](delivery/exact.py) is explained in [the final section of the English proofs](RESULTS.md) and [the Chinese overview](delivery/README.md).

## Construction, optimality and distance

Start with the first paper for the seed list and synchronized residue action. The other bounds concern overlaps and restricted ways to shorten arrays.

- [1,086 行的构造及一个最优性结论](delivery/upper_1086.md) · `upper_1086`
- [用七阶拉丁方交换局部行，再限制为六个符号](delivery/upper.md) · `upper`
- [任意 1,080 行解与当前构造至多重合 984 行](delivery/overlap.md) · `overlap`
- [从模 7 的 1,110 行实例到下界取等至少需要多少改动](delivery/distance.md) · `distance`
- [与任意七阶完整阵的差距](delivery/distance7.md) · `distance7`
- [五重缺口中的装填阵与七值完整阵删行](delivery/packing.md) · `packing`

## Equivalent decision problems and relaxations

The critical dimension, polynomial, splitting and rank models address equality. The moment certificates show compatibility with particular relaxations.

- [等价的二元矩阵问题，临界维数为 3 或 4](delivery/critical.md) · `critical`
- [一份二元选择和两组线性检验](delivery/split.md) · `split`
- [单个七元函数的等价判定](delivery/scalar7.md) · `scalar7`
- [不要求对称性的二元多项式模型](delivery/binary_model.md) · `binary_model`
- [七阶缺角面迫使二元正交表示给出真正的六色着色](delivery/frame4.md) · `frame4`
- [只检验 21 条短线的点对](delivery/sparse_frame.md) · `sparse_frame`
- [只给部分分组时的两种提前排除](delivery/halves.md) · `halves`
- [单个缺口的二次判据与指定切面的两种补法](delivery/solve/quadratic.md) · `solve/quadratic`
- [四点计数与半正定检验的适用范围](delivery/moments.md) · `moments`
- [要求四点计数也来自实际切片的结果](delivery/moments_local.md) · `moments_local`

## The twelve-intersection proof and local completion

Read the census, uniformity and four-transversal lemmas before the support bound. The last two notes concern independent colour exchanges and specific crossing certificates.

- [从六阶拉丁方生成全部六阶拉丁立方](delivery/census6.md) · `census6`
- [按未用值分层时不可能处处均匀](delivery/plex.md) · `plex`
- [四条横截线与一张完整方不能平分成两张小表](delivery/sixteen.md) · `sixteen`
- [每张切片至少有十二个非空层间交集](delivery/layer_support.md) · `layer_support`
- [两张补星小表的并集至多有七个可独立交换的分量](delivery/exchange7.md) · `exchange7`
- [用两张缺口面排除给定的交叉切片](delivery/gate/gate.md) · `gate/gate`

## Actual matchings and connectivity

Cliques of the five actual pairs at each triple form a graph on 36 vertices. The connectivity proof combines several disjoint-size exclusions.

- [五个实际配对能否把两列的 36 种取值分成互不相通的组](delivery/cut.md) · `cut`
- [不能把十个取值对与另外二十六个完全分开](delivery/ten.md) · `ten`
- [三条横截线给出的 15 对排除](delivery/fifteen.md) · `fifteen`
- [六阶拉丁立方的均分与 18 对排除](delivery/eighteen.md) · `eighteen`
- [十对位置中至多一对能有五重小表](delivery/one_repeat.md) · `one_repeat`
- [五对匹配在有序三元组上必连通](delivery/transport3.md) · `transport3`
- [两列各取两个符号时，至少六次不能按剩余符号配对](delivery/pair_hits.md) · `pair_hits`
- [用两个未用值预测一行，置换对至多一组](delivery/prediction.md) · `prediction`
- [固定两列后的小表能重复几次](delivery/repeated.md) · `repeated`
- [固定两列后至少出现 17 种小表](delivery/diversity17.md) · `diversity17`

## Permutations, ranks and group equations

Distinguish joining the two unused values directly from joining each to a star. Some conclusions apply to a single four-column slice.

- [五对匹配的相对置换群与奇偶性](delivery/signs.md) · `signs`
- [同一组五对匹配的两种补法](delivery/six.md) · `six`
- [同一补齐置换至多出现 32 次](delivery/agreement.md) · `agreement`
- [每对列的 216 个补齐匹配至少用九种置换](delivery/nine_permutations.md) · `nine_permutations`
- [五对匹配在模 7 下的秩](delivery/rank.md) · `rank`
- [七元匹配的模 7 秩](delivery/fullrank.md) · `fullrank`
- [七元匹配本身的满秩性质](delivery/raw_rank.md) · `raw_rank`
- [小表向量在两个缺口之外的维数](delivery/gradient.md) · `gradient`
- [五列情形的秩下界再提高一维](delivery/rank_seven.md) · `rank_seven`
- [五对部分匹配不能全部保持交比](delivery/cross_ratio.md) · `cross_ratio`
- [三列群乘积和另外两列的任意函数](delivery/product.md) · `product`
- [任意阿贝尔群方程至少偏离 180 行](delivery/abelian.md) · `abelian`
- [在不同位置同时出现模 7 零和小表的限制](delivery/planes7.md) · `planes7`

## Hole intersections, geometry and labels

The 216 absent words on a projection constitute a Latin cube. Near-extremal slices can be classified without making a symmetry assumption on the full array.

- [任意三组缺口的交集上限](delivery/intersection.md) · `intersection`
- [单列切片的四重交集与五值子表的数目](delivery/quartet.md) · `quartet`
- [180 行切片离完整拉丁立方有多远](delivery/near.md) · `near`
- [18 个截面中至多 12 个只重复两对](delivery/near_planes.md) · `near_planes`
- [两个未用值的最少重复形成四边形时，切片唯一](delivery/near_cycle.md) · `near_cycle`
- [三对列的最少重复形成三角形时的全分类](delivery/near_triangle.md) · `near_triangle`
- [达到十二个最少重复截面的列对不能组成三角形](delivery/joint_twelve.md) · `joint_twelve`
- [合并任意两个平行切片后的缺口关系](delivery/four_links.md) · `four_links`
- [同一列至多一张切片有五对以上的缺值图达到四个分量](delivery/five_links.md) · `five_links`
- [任一符号在至多两列有固定的未用搭档](delivery/three_marks.md) · `three_marks`
- [任一列的一个符号不可能和其余四列都有唯一搭档](delivery/singletons.md) · `singletons`
- [任意两张三维截面之间的距离](delivery/faces.md) · `faces`

## Deleting symbols and embedding smaller arrays

The order-five classification includes 15 main classes of Latin cubes and 86 of complete five-column arrays. The embedding constraints apply to every choice of deleted symbols where indicated.

- [删去各列一个符号后，能否嵌入五阶完整阵](delivery/five.md) · `five`
- [五值部分能嵌入拉丁立方的切片至多一张](delivery/five_slices.md) · `five_slices`
- [五列各去掉一个符号后，余下各行不能落在模 5 定和面上](delivery/finite.md) · `finite`
- [三项相加再加一个任意五阶拉丁方的方案也不成立](delivery/binary_op.md) · `binary_op`
- [五值范围内三列都不重的子集](delivery/sub5.md) · `sub5`
- [与 128 行二元仿射四值子阵最多重合 124 行](delivery/core4.md) · `core4`
- [用 435 行五值子表表示整个问题](delivery/core435.md) · `core435`
- [五值子表的三列计数何时能作五循环](delivery/marginal.md) · `marginal`
- [五重缺口处不能有七组三列计数允许五循环](delivery/seven.md) · `seven`

## Quotients, parity and subarrays

When a statement hypothesizes a subarray, existence of that subarray is a separate question. Track the partition of each column across a comparison.

- [任意合并符号后，四列决定第五列的规则至少偏离 76 行](delivery/coarsening.md) · `coarsening`
- [每列分成两个三元组时的偏离数](delivery/binary_gap.md) · `binary_gap`
- [每列分成三对时的偏离数](delivery/ternary_gap.md) · `ternary_gap`
- [任意选取五对符号后的计数不等式](delivery/pairs.md) · `pairs`
- [任意三对划分都要出现小的非空块](delivery/sparse.md) · `sparse`
- [四个缺口的二分条件](delivery/binary_faces.md) · `binary_faces`
- [五个缺口不能共享固定的二元奇偶规则](delivery/odd.md) · `odd`
- [不存在分组后每块内任意两列仍均匀的解](delivery/balanced.md) · `balanced`
- [两张切片的缺口在三对划分下不能逐一互补](delivery/tri.md) · `tri`
- [同一列中至多一个值能给出这类切片](delivery/tri_stack.md) · `tri_stack`
- [两种颜色在三元分块中的限制](delivery/pair_blocks.md) · `pair_blocks`
- [任意三元定和面上都不能含有完整的 648 行三强度子表](delivery/core.md) · `core`
- [不能通过这样的 648 行子表分解](delivery/affblocks.md) · `affblocks`
- [指数二子表中，每列选两值不能占满 16 行](delivery/full16.md) · `full16`
- [指数二子表不能只占 54 个标签块](delivery/blocks54.md) · `blocks54`
- [任一指数二子表至少要占 58 个标签块](delivery/extra_labels.md) · `extra_labels`
- [任意两种普通颜色与缺口不能逐块采用各自的九点划分](delivery/local.md) · `local`
- [任意两种普通颜色与缺口的联合位置](delivery/union.md) · `union`

## Automorphisms and the pure cycle

General group restrictions concern a hypothetical equality array. The last two papers impose a pure five-cycle on the whole array. Compare rows in the same labelling.

- [两项关于下界取等的必要条件](delivery/proof.md) · `proof`
- [五重缺口处的局部五循环不可能同时存在](delivery/outer.md) · `outer`
- [五个缺口的精确检验与全自同构群](delivery/solvable.md) · `solvable`
- [五个缺口不允许五阶域的整个仿射群作用](delivery/f20.md) · `f20`
- [三张切片的限制与符号自同构的自由作用](delivery/cycles3.md) · `cycles3`
- [同一列至多一张切片有五阶自同构](delivery/fivecycle.md) · `fivecycle`
- [各张切片独立允许三列循环时的限制](delivery/turns.md) · `turns`
- [列置换群不能含有三循环](delivery/twisted_turns.md) · `twisted_turns`
- [全自同构群的阶至多为 12](delivery/group12.md) · `group12`
- [列作用传递时的群结构](delivery/transitive.md) · `transitive`
- [按一行使用的符号数分解](delivery/support.md) · `support`
- [五列循环条件下的切片群](delivery/cyclic_slices.md) · `cyclic_slices`
- [重复行唯一决定纯循环整表](delivery/cyclic/distinct.md) · `cyclic/distinct`

## Supplementary cyclic classifications

The 14 archived inputs have their own manifest. The full replay adds orbit counts and regular-subgroup exclusions. The limited trials in the window notes do not settle the pure cycle case.

- [按同一符号的次数检查五列纯循环](delivery/cyclic/README.md) · `cyclic/README`
- [从任一四列切片恢复五列循环标号](delivery/cyclic/slices.md) · `cyclic/slices`
- [四列切片的列作用不能传递](delivery/cyclic/regular.md) · `cyclic/regular`
- [循环分类的复验与依赖](delivery/cyclic/integrate.md) · `cyclic/integrate`

## Crossing and completion algorithms

The two supplementary directories have separate working directories. See their individual command blocks and the reproduction guide.

- [180 行切片及第五列的拼接](slices/delivery/README.md) · `slices/delivery/README`
- [一张在任意方向上留三层就能唯一复原的切片](slices/delivery/rigidity.md) · `slices/delivery/rigidity`
- [两张补星小表的并集至多有七个可独立交换的分量](slices/delivery/components.md) · `slices/delivery/components`
- [七分量定理的独立移植清单](slices/delivery/portable.md) · `slices/delivery/portable`
- [一横一竖之后的整行检验](slices/delivery/batch.md) · `slices/delivery/batch`
- [交叉切片的批量预筛、最小证书和缺口索引](slices/delivery/gate.md) · `slices/delivery/gate`
- [九格补全与配对图　1,080 行能否达到](corners/delivery/README.md) · `corners/delivery/README`
- [取值对共现图的三个排除及跨列限制](corners/delivery/cuts.md) · `corners/delivery/cuts`
- [任意九张小表的精确补全](corners/delivery/corner.md) · `corners/delivery/corner`
- [文献与公开实现如何用在 1,080 行问题上](corners/delivery/sources.md) · `corners/delivery/sources`
