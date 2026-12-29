# 180 行切片及第五列的拼接

从仓库内的 `slices` 目录复算。先运行 `python -c "from pathlib import Path; Path('tools/scratch').mkdir(parents=True,exist_ok=True)"`。原始命令使用 PowerShell。另见[最少两面证书](../../delivery/gate/gate.md)。

**六值 1,080 行存在性仍未判定。** 本节给出一个对所有切片都适用的局部精确界、两套拼接程序以及前缀规模的估计。没有遍历所有四面起点，也没有得到五列六值的完整表。

* [四层重分不能遍历所有切片](rigidity.md)。新构造的 180 行切片在任一方向的七个平行层中，任留三层便唯一确定全部层，忽略未定普通层的重排。140 个起点全部验证。因此即使每一步都可换方向，重分至多四个平行层的操作仍有孤立主类。
* [两色分量上界](components.md)证明，任意两张不交的补星 30 行小表组成的图至多有 **7 个连通分量**。两色并集固定、忽略整体交换时至多有 64 种分法。局部达到上界的[例子](seven.dat)和穷尽程序均已复核。
* [按两行两列起步](corner.cpp)只需四张带标号小表即可判定其能否延伸，可另给一至四张相邻缺口方。五值对照在四张缺口方都未知时得到 **7 个补法**，补入指定四张后仅有一个。
* [交叉切片的批量预筛与覆盖](gate.md)。原算法 `cross6.in` 的 121 条只需 18 个整对代表，或 7 条两面失败证书。这个 7 在该标号群及指定投影族下是最小值。五组另外 20 条记录各用一条证书即可排除。给定一侧立方后可在另一侧缺口索引中预禁单张方。[单行原理](batch.md)与[七分量定理移植清单](portable.md)各自独立。
* 固定一张六阶缺口方和两张普通面再补余下四面，是无损的切片生成方法。128 次加权抽样提示，单是这种局部相容前缀，在约化后就可能有 $`10^{17}`$ 到 $`10^{18}`$ 量级。下文给出抽样的精确定义及统计下界。此数不是完整切片数。

## 1　补星表示

记每列有 $`n`$ 个普通值，另有星号。六值时取 $`n=6`$，五值对照取 $`n=5`$。程序内部 0 表示星号，1 至 $`n`$ 为普通值。普通行的输入输出另用原题的 0 至 $`n-1`$。

若四列表任意两列取值恰出现 $`n-1`$ 次，任意三列取值至多一次，则给每个缺失三元组在其余位置补一颗星。所得 $`U^+`$ 的三列投影恰好覆盖每个至多一星的三元组一次。普通三元组由补法直接满足，带星三元组的唯一性来自固定两列后第三列恰缺一个值。反方向只取普通点就还原原条件。五列表中的三列与四列条件同理，六值时补星得到 2,160 行。

固定末三个坐标 $`X,Y,Z`$，记其至多一星的三元组集为 $`V`$。六值时大小 324。固定其中两项且不同时为星，让余下一项取遍可用值，称为一条线。在 $`U^+`$ 中按首列分层。

* 星层 $`K`$ 是六阶拉丁方，只覆盖普通点，36 点。
* 每个普通层 $`A`$ 是每线恰一点的 48 点集，含 30 个普通点。加上全星点就是七阶拉丁方。序列化时按 $`x,y`$ 行优先写出 $`z`$，没有取值的格用 `-`。普通层仅首格空缺，星层首行与首列都空缺。
* $`K`$ 和其余六层不交，恰好划分 $`V`$。反过来，这样的分割恰给一张合格切片。

因此无论从哪一列分层，首个普通面都可用 4,260 个代表之一。**一旦定下首面，不可再把第二面独立归一化**，必须保留相对标号，或使用首面的稳定子。给出指定的 $`K,A,B`$ 后，余部每线恰有四点。程序不要求 $`K,A,B`$ 有任何自同构。

## 2　四面余部

[生成器](suffix.cpp) 对余部的一条线取固定顺序，用该线上的点为剩下四个普通面命名，消去 $`4!`$ 种排列。选出前两面 $`C,D`$ 后，余部沿线连边，通过二染图补最后两面。若图有 $`h`$ 个连通分量且二分，给出 $`2^{h-1}`$ 个无序补法。回调按每个独立分量是否交换列出所有补法，命令行默认只写第一张完整切片及总计数。

选一张面时固定 $`x`$。普通 $`x`$ 处的 $`y,z`$ 必构成七元置换，星 $`x`$ 处为普通值上的六元置换。把置换写为 49 位集合。各行枚举余部容许的全部置换，跨行只要求这些集合互不相交。七行一共 48 个位置，必然覆盖所有可用 $`y,z`$，所以最后一行若可填必唯一。各行间兼容表使用位集求交。

[容量检查](bounds.cpp) 枚举 4 至 7 阶、度数为 3 或 4 的正则二部图。把第一行的邻居送到最前，再按行掩码排序其余各行，递归维护列度。按已用列的集合做动态规划，数完美匹配数。六、七阶四正则图的最大匹配方案数分别为 82 和 148，三正则分别为 36 和 54。因此每个四正则行表容纳 160 项足够。带禁点时只会减少。

| 检验 | 结果 |
|---|---|
| 四值循环缺口方 | 1,696 个可作首面的方，48 个无序补法，独立 Python 逐表选择同为 48 |
| 主项目 `moments_local_slices.dat` 第一张切片 | 同一方向 15 种两面选择，固定各自缺口后每种恰有一个无序补法 |
| 固定六值循环缺口方的贪心例子 | 种子 1 第五个前缀得到[180 行切片](witness.dat)，普通投影独立核验通过 |

检验余部时不对所有实现路径计数相加来推断主类数。生成一张完整切片后，指定首列方向有 15 种无序选对，还涉及改变首列、独立符号重标以及稳定子。

## 3　四张普通面的五列补全

把五列表的前两个坐标记作 $`P,Q`$。在 $`(p,q)`$ 处填入三元组块 $`T_{pq}\subset V`$。普通位置填普通面，恰好一星的位置填六阶缺口方，双星位置为空。每一普通行、普通列都要分割 $`V`$，星行、星列分别分割 $`n^3`$ 个普通三元组。这与五列表补星后的全部四列投影条件等价。保留 $`P,Q`$ 的投影由每块各条线恰用一次保证，删去其中一个的投影由行列分割保证。

[corner.cpp](corner.cpp) 输入按行优先给出下表八项，省去左上角。普通四块必须给出，$`K_i,L_j`$ 可给 `?`。

| $`P\backslash Q`$ | 星 | 1 | 2 |
|---|---|---|---|
| 星 | 空 | $`L_1`$ | $`L_2`$ |
| 1 | $`K_1`$ | $`T_{11}`$ | $`T_{12}`$ |
| 2 | $`K_2`$ | $`T_{21}`$ | $`T_{22}`$ |

1. 前两行、两列分别枚举。未知的 $`K_i,L_j`$ 逐行从普通置换中枚举，与该行或列两张指定普通面不交。随后调用余部算法得到该行或列的全部方案。
2. 第一行余下位置任意固定次序，第二行余部以列内不交为边，遍历二部图所有完美匹配，另检验 $`K_1\cap K_2=\varnothing`$。前两列同样操作。合法性来自剩余 $`P`$ 和剩余 $`Q`$ 的独立重标，分别固定第一列和第一行的次序。计数只商去这两组未指定值的排列。
3. 现在每一新行已知前两块。枚举避开这两块和 $`K_1,K_2`$ 的新缺口方，求余部，再用完美匹配把余部对齐到前两行。每个未定行各选一个方案，要求同行号以外的同列块互不相交，包括第 0 列的缺口方。
4. 每个剩余普通列至此已有全部 $`n`$ 张普通面，遗漏点唯一给出该列的星块。由投影线计数，每条普通长线剩一点，短线无剩余，故必为普通拉丁方。程序还核对星行、星列互不相交且覆盖所有普通点，并直接验证全部行列分割。

这套判定不需要全体切片目录。用模 5 的例子 $`\sum x_i=0,\ \sum i x_i\ne0`$ 取四个普通块。固定任意三项时，前式给五个配对，后式去掉一个，因两个剩余系数不同。每个四列取值至多一行。省去所有星块时，每条起始行或列均有 64 种候选缺口方，产生 9 种切片，相邻两行及相邻两列各有 4 种对齐组合，终得 7 个补法。给出四张原始缺口方时每条起始行或列均只剩一套补法，最后整表也唯一。两次都独立核对输出的第一份 500 行表及其输入块。

对 [witness.dat](witness.dat) 中前两张普通面，仅枚举避开二者的六阶方就得到 **31,474** 张。将它们在一个局部 $`2\times2`$ 中按两条对角线各重复一次，只用于测试 `countK` 模式。若每个前缀都单独求四面余部，单条边就需要 31,474 次调用。尚未对这个六值起点跑完补全。

## 4　前缀数量的抽样估计

[加权程序](weight.cpp) 与 [汇总](stats.py) 估计所有带标号且两两不交的 $`(K,A,B)`$，其中 $`A,B`$ 有序。首选 9,408 个约化六阶方中均匀的一张 $`K`$。每个约化方的还原重标倍数相同，全部有 $`N_K=9408\cdot720\cdot120=812851200`$ 个。还原时首行可任取一排列，其后首列中其余五项可独立排列。对这一固定 $`K`$ 可用的面数和后续补法数在还原前后相同。

对 $`A`$ 的第 0 至 3 行，每行在避开已占位置的置换中均匀选择，后三行从全部相容补法中联合均匀选择。对 $`B`$ 在扣去 $`A`$ 后重复。令 $`W`$ 为这十个分支数的乘积，遇死路为零且计入样本。任何给定的有效有序对被选中的条件概率正好为 $`1/W`$，故 $`N_K\mathbb E W`$ 为所需总数。三坐标置换与各自重标的群大小为 $`G=6\cdot720^3`$。再允许交换 $`A,B`$，前缀等价类数至少为 $`N_K\mathbb E W/(2G)`$。这一步没有把可能存在的稳定子当成平凡。

[原始随机字节](draws.bin)取自一次本地系统随机源读取，按小端 32 位逐项消费，用拒绝法去掉取余偏差。[128 次记录](draws.txt)中 35 次有前缀，四面余部共列出 85,586 个 $`C`$，其中 13,068 个 $`(C,D)`$ 到达二染检验，无一次补全。估计量 $`Z=N_K\overline W/(2G)`$ 为 $`8.91\times10^{17}`$。在随机字节独立均匀的抽样模型下，若前缀类数为 $`N`$，则 $`\Pr(Z>40N)\le1/40`$，直接来自非负性和马尔可夫不等式。本次 $`\lfloor Z/40\rfloor=22,278,213,076,501,553`$。这是统计下界，**不是确定性的计数证明**。单次最大加权值达 $`3.67\times10^{19}`$，不能据此给出狭窄置信区间。

即便按该统计下界、每个等价前缀仅一微秒计算，逐项检查也约需 706 单核年。这个代价针对先生成所有这样的前缀再逐个求余部的路线。大量前缀可能根本没有完整切片。若再乘其无序余部解数并改用除数 $`30\cdot4G`$，所得估计针对完整切片主类数的下界，因每张无序切片有 30 种有序选对，且分层方向有 4 种。本次样本该数为零，没有得到完整切片数的正统计下界。独立贪心的成功例未混入加权估计。

## 5　复验

从 `slices` 根目录运行。`tools/run.ps1` 把子进程限制到单个逻辑核和 BelowNormal 优先级，不改变其他任务。所有程序保留断言。过程文件位于 `tools/scratch`。

```powershell
foreach ($name in 'bounds','suffix','weight','corner') {
    & tools/run.ps1 g++ -O2 -std=c++14 -march=native "delivery/$name.cpp" -o "tools/scratch/$name.exe"
}
& tools/run.ps1 tools/scratch/bounds.exe
& tools/run.ps1 python delivery/audit.py prefix ../delivery/moments_local_slices.dat | Set-Content -Encoding ascii tools/scratch/known.txt
& tools/run.ps1 tools/scratch/suffix.exe 4 0 1 | Set-Content -Encoding ascii tools/scratch/small.log
& tools/run.ps1 tools/scratch/suffix.exe 6 0 15 tools/scratch/known.txt | Set-Content -Encoding ascii tools/scratch/known.log
& tools/run.ps1 tools/scratch/suffix.exe 6 1 5 | Set-Content -Encoding ascii tools/scratch/sample.log
& tools/run.ps1 python delivery/audit.py check tools/scratch/small.log tools/scratch/known.log tools/scratch/sample.log
& tools/run.ps1 tools/scratch/weight.exe delivery/draws.bin 128 | Set-Content -Encoding ascii tools/scratch/replay.log
& tools/run.ps1 python delivery/stats.py tools/scratch/replay.log
Compare-Object (Get-Content delivery/draws.txt) (Get-Content tools/scratch/replay.log)
foreach ($mode in 'fixed','open') {
    if ($mode -eq 'fixed') {
        & tools/run.ps1 python delivery/corner_audit.py five | Set-Content -Encoding ascii tools/scratch/input.dat
    } else {
        & tools/run.ps1 python delivery/corner_audit.py five open | Set-Content -Encoding ascii tools/scratch/input.dat
    }
    & tools/run.ps1 tools/scratch/corner.exe 5 tools/scratch/input.dat | Set-Content -Encoding ascii tools/scratch/result.log
    & tools/run.ps1 python delivery/corner_audit.py check 5 tools/scratch/input.dat tools/scratch/result.log
}
& tools/run.ps1 python delivery/corner_audit.py six delivery/witness.dat | Set-Content -Encoding ascii tools/scratch/six.txt
& tools/run.ps1 tools/scratch/corner.exe 6 tools/scratch/six.txt countK
```

可继续推进的切口是以缺口目录返回的单面及双面索引作为缓存键，先统计同键重用率，再选两面或三面预筛。若走切片之间的局部替换路线，须允许更大的重分或跨方向的操作，先确认能否离开上述孤立主类。若要断言穷尽，仍需给出覆盖所有有效起点的理由。

