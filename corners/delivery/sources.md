# 文献与公开实现如何用在 1,080 行问题上

本次查到的直接文献仍将参数 $`t=3,k=5,v=6,d=3,\delta=2`$ 留在例外集合。没有查到能判定本例的公开构造或否证。这里的分量排除依赖六阶拉丁立方目录和本地穷举。九格补全及跨列限制在[本目录](README.md)中另给证明。

## 1　超简单正交阵和可分离检测阵

* Ce Shi、Tatsuhiro Tsuchiya、Chengmin Wang，[Separable detecting arrays](https://www.aimspress.com/aimspress-data/math/2024/12/PDF/math-09-12-1657.pdf#page=8)，AIMS Mathematics 9 (2024), 34806–34826。定理 3.2 说明指数 $`d+\delta`$ 的超简单正交阵给出相应的最优 SDA。[引理 4.2 第 2 项](https://www.aimspress.com/aimspress-data/math/2024/12/PDF/math-09-12-1657.pdf#page=10)保留 $`v=6u,\gcd(u,6)=1,\lambda\in\{v-1,v-5\}`$。[定理 4.3 第 2 项](https://www.aimspress.com/aimspress-data/math/2024/12/PDF/math-09-12-1657.pdf#page=11)对 $`d+\delta`$ 给出对应例外。本题 $`u=1,d+\delta=5=v-1`$ 正好落入其中。“可能例外”没有断言不存在。取等反向推出超简单性，直接用[原题的两行遮盖论证](../../delivery/README.md)即可。
* 上文引述的早期工作包括 [Shi 与 Yin 的论文记录](https://doi.org/10.1007/s10623-012-9771-6)。本次只核到该篇题录，具体参数采用上条可核原文。相邻的 [Detecting arrays on graphs](https://www.aimspress.com/aimspress-data/era/2025/5/PDF/era-33-05-147.pdf) 定义 2.1 及构造 4.5 处理图边指定的二因素交互，不能替换全部十组三因素交互。[Lower Bounds and Construction of Detecting Arrays](https://onlinelibrary.wiley.com/doi/10.1002/jcd.70022) 仅按摘要核对，混合水平阵的下界和禁忌搜索未给本例的取等证书。

## 2　一个缺口的完整目录和 3-plex

* B. D. McKay、I. M. Wanless，[A census of small latin hypercubes，表 1](https://users.monash.edu.au/~iwanless/papers/hypercubesSIAM.pdf#page=5)，SIAM J. Discrete Math. 22 (2008), 719–736。六阶三维有 95,909,896,152 个约化立方，5,678,334 个同位类，264,248 个主类。以四列关系表示，主类允许四个位置交换和每列独立重标。从[公开数据说明](https://users.cecs.anu.edu.au/~bdm/data/latincubes.html)可取[压缩目录](https://users.cecs.anu.edu.au/~bdm/data/mc666.txt.gz)。去掉每行最后两个群阶字段，前面共 216 个符号，输入三元组按字典序。原题有[从零再生目录的程序与覆盖说明](../../delivery/census6.md)。
* 这个目录覆盖任一单独缺口，**不能把多个缺口分别约化后当成已有共同标号**。本次只约化一个缺口。15 和 16 必须试遍四种输出位置。18 在选 108 条时四个方向对称，只在末端分表时试四种输出。计数均保留立方稳定子造成的重复。
* J. Egan、I. M. Wanless，[Indivisible partitions of latin squares，第 4 节，表 3–4](https://users.monash.edu.au/~iwanless/papers/DataIndivJSPI.pdf#page=9)，J. Statist. Plann. Inference 141 (2011), 402–417。六阶 12 个主类中 8 个有 3-plex，最小正数 512，最大 1,792。和[单面枚举](../tools/src/profile18.cpp)的数值范围吻合。3-plex 只规定行、列、符号各三次，要求它分成三条横截线会多加条件。即使所有面各有 3-plex，也要在每个公共格上使用同一个二值决定。95,629 与 5 这两个层次的差异详见[联合检查](cuts.md)。

## 3　从能避开的方到能分层的并集

* D. S. Krotov、V. N. Potapov，[On Multifold MDS and Perfect Codes That Are Not Splittable into Onefold Codes](https://old.math.nsc.ru/~potapov/KP04.pdf#page=2)，Problems of Information Transmission 40 (2004), 5–12。定义 1、2 和注 3 区分了每线有固定点数与能分为相应多个单层。二维可由正则二部图的完美匹配分解保证。其第 2 节中 $`\ell<q/2`$ 的构造以及 $`4\mid q,\ell=q/2`$ 的构造都不能直接处理 $`q=6,\ell=3`$。本题补星后还有短线，采用同线点成团后的完整着色判定。
* C. Bowtell 等，[Extendibility of Latin Hypercuboids](https://arxiv.org/pdf/2502.08868)，引言及定理 8。对每个 $`n>5`$ 存在不可分层的 $`(n^2,\lfloor n/2\rfloor)`$-array。这里体现的是“存在某些坏例”，并不说明所有满足行列和的候选都坏。本题有 108 条普通坐标对的线和 36 条含星坐标对的短线。避开三表的拉丁方只完成前一步，试验中 8,640 个截面均通过这一步，余下着色才拒绝了其中 8,610 个。
* A. Barnoff、C. Bright，[Improving SAT Solvers on Orthogonal Latin Square Problems，第 3.2.1–3.2.3 节](https://arxiv.org/pdf/2605.02132#page=9)，[MOLS_EP 源码](https://github.com/aaronbarnoff/MOLS_EP) 中的 `mols_myrv.cpp` 和 `mols_reg.cpp`。可借用的做法是先列局部对象、再精确覆盖，在求解器里用 IPASIR-UP 反馈不能延拓的选择。本题应替换为“避开支撑的拉丁方、补集三着色、按支撑加禁配”。不需要六阶正交伴方，直接调用原程序的正交性条件会改变问题。

## 4　局部替换和饱和角

* R. Bean，[The size of the smallest uniquely completable set in order 8 Latin squares](https://arxiv.org/pdf/math/0403005#page=1)，引理 1 与算法 1(B) 用交易集合迭代增加约束。对本题可以改变已知小表的一次二阶交错子方，保留同线容量再重新检测可补性。[固定样本的生成方法](../tools/src/fixtures.py)还要求与另两表增广后不交。这样的移动是否连通所有合法小表或所有可补的三表，没有据此证明。
* M. J. Grannell、T. S. Griggs、M. Knor，[Biembeddings of symmetric configurations and 3-homogeneous Latin trades，定理 4.1](https://www.math.sk/knor/PREP/p059.pdf#page=9) 给出连通 3-齐次拉丁双交易与环面三角剖分的对应。[C. Hämäläinen 的定理 1.1](https://arxiv.org/pdf/0710.0938#page=2) 引述并另证 Cavenagh 的三横截线分解。若九格每个普通点只出现零或三次，[两个剩余 18 点集](corner.md)必须形成这样的交易。使用连通分类时应先分解分量。一般九格可能出现一次或两次，这个结论也不能套到任意 3-plex 上。
* [SageMath 的 latin.py](https://github.com/sagemath/sage/blob/develop/src/sage/combinat/matrices/latin.py#L2343) 提供 `is_bitrade` 等检查。此处可直接按三种二列投影及不交性实现，无需安装 Sage。
