# 一横一竖之后的整行检验

已知一张横切片、一张竖切片在同一张小表处交叉。把这个交叉位置记成 $`(0,0)`$，这里 0 是原算法的普通编号。用 $`i,j=1,\ldots,5`$ 标记未定的行列。沿用[切片表示](README.md)的 $`V`$，记

* $`T_{i0},T_{0j}`$ 为给定的两条边上的 48 点补星小表。
* $`H_i=T_{i*},H'_j=T_{*j}`$ 为两张六阶缺口立方中仍需求出的十个 36 点普通面。每张立方的第 0 面由交叉的切片给定。

**单行检验的两种放宽。** [prefix_filter.h](prefix_filter.h) 的 `feasiblePrefix` 每次只看 $`H_i,H'_a,H'_b`$，可以复用到另外七张面不同的所有索引结果。返回假就同时排除这一批。只看 $`H_i,H'_a`$ 的 `feasibleTwo` 共用范围更大，单次开销也大得多。两者返回真均仅表示所检验的一行能在放宽后的条件下填好。批量运行建议见[对称约化、缓存与索引实测](gate.md)。

## 1　固定行的等价判定

行 $`i`$ 的未知五个位置必须把
$$
 R=V\setminus(T_{i0}\cup H_i)
$$
分成五张每线恰一点的表。它们依次需要避开
$$
 B_j=T_{0j}\cup H'_j.
$$
若某张 $`H'_j`$ 尚未求出，直接取 $`B_j=T_{0j}`$ 即是必要条件。若已有其他行填完，把它们在列 $`j`$ 的表也加入 $`B_j`$，即是逐行延伸所需的新禁集。每条线在 $`R`$ 中恰有五点。

[batch.h](batch.h) 实现三种操作。

1. **生成某个位置的全部候选。** 在 $`R\setminus B_j`$ 中，对每个 $`x`$ 列出 $`y,z`$ 可选的置换。逐行选置换，已选置换用位集滤掉与之重合的后续置换。行的先后按候选数排列。最后一行必须用满仅存的全部 $`y,z`$ 对，故至多一种。这样得到的 48 点集恰好是该位置的全部小表。比较单元测试时可与原算法 `Glyph::compute` 的 DLX 列表直接逐项比对。
2. **同时考虑第三格。** 对选择的两个位置 $`a,b`$ 生成候选，逐对只留不交的两张，设扣掉它们的余部为 $`W`$。余下位置 $`c,d,e`$ 中，$`W\cap B_d\cap B_e`$ 的每一点都被迫放入 $`c`$。若三处都禁用某点则失败。算法按剩余点数和强制点数给三个位置排序，挑其中一个作 $`c`$，筛出包含全部强制点、落在 $`W\setminus B_c`$ 中的逐行置换。每个逐行列表至多有 54 个置换，由[正则图计数](bounds.cpp)可知。七个列表都非空才进入整张第三面搜索。另一种实现 `visit` 预先生成第三格的全部候选，以各点为倒排索引，按前两格占用的点用位集批量去掉第三格候选。
3. **带禁点的最后两色。** 扣去 $`c`$ 后每线恰有两点。按[分量定理](components.md)连边，遇到奇圈立即退出。二分时每个连通分量只有两个方向，按 $`B_d,B_e`$ 去掉冲突的方向。各分量独立，遍历所有余下的方向选择即给出全部解。只需要可行性时，第一个解即可返回。

两侧各一张缺口面的版本先生成 $`a`$，然后才决定 $`b`$。从未给缺口的四个位置中选取扣掉 $`a`$ 后剩余点最少的位置，只生成与当前 $`a`$ 相容的 $`b`$。此时逐行列表最多 148 项。这样省去整个放宽的第二格候选池。

前三步保留所有合法解，因为前两位置的任何合法选择都进入不交枚举，合法第三张必满足所有强制点，余部两色与图的带禁点二染严格等价。若对全部行依次这样做，每个新位置再避开已有行在同列的所有点，最后各列互不相交的点数已达 $`|V|`$，所以也各自划分 $`V`$。在两张缺口立方已核验的前提下，这就是原算法交叉起点的完整判定。

## 2　与主项目连接

[batch_link.cpp](batch_link.cpp) 是可编译的调用示例。它只读取主项目的 `crossrow.cpp`，保留其读入、补星、投影验证、最终文件输出，单独替换中段。包含两个文件时用宏临时改名原来的 `main`。在主项目根目录下使用相应的相对路径即可。

```cpp
#define main crossrow_original_main
#include "tools/cohere/crossrow.cpp"
#undef main
#include "slices/delivery/batch_link.h"
// Inside a function, after calling setup() once
Link::test.side(a, x, false);
Link::test.side(b, y, true);
BatchLink::Search search;
search.solve(Link::test, [&](const BatchLink::Search &s) {
    s.store(Link::test);
    Link::emit(path, Link::test.whole);
    return true;
});
```

`BatchLink::decode` 把原算法 `Bit` 中的普通值 0 至 5 变为 1 至 6，星号 6 变为 0。分路的 `Plane` 是七个 64 位数，三元组 $`(x,y,z)`$ 在第 $`x`$ 项的位号为 $`7y+z`$。`encode` 做反向转换。原算法输入中 `a,b,x,y` 依次是横切片、竖切片、星行立方、星列立方。立方读入后 $`H_i`$ 对应 `whole[i][6]`，$`H'_j`$ 对应 `whole[6][j]`。

在 `kindex.h` 还没有枚举完立方时，可以直接在同一标号下调用以下部分。索引内 `Sq` 需先用原算法 `batchK.cpp` 中 `Query::print` 同样的逆变换送回交叉切片的标号。改变坐标角色或实施独立重标后要重建键。不能用单张方的主类编号代替带标号的方。

```cpp
#include "slices/delivery/prefix_filter.h"
Batch::Plane convertSquare(const Census::Sq& L) {
    Batch::Plane p{};
    for (int x=0;x<6;x++) for(int y=0;y<6;y++)
        p[x+1] |= Batch::bit(7*(y+1)+L[x][y]+1);
    return p;
}
// In the common labels, T0j[0] denotes the first unfilled ordinary column.
Batch::Problem pr(6);
Batch::Count stats;
bool pass = Batch::feasiblePrefix(pr,Ti0,Hi,T0j,a,b,Ha,Hb,&stats);
```

这里 `a,b` 是 0 至 4 的位置索引，`Ha,Hb` 是这两个位置的普通方。给定方向和两条切片后，缓存键可以取 $`(i,a,b,H_i,H'_a,H'_b)`$，另外两张立方共七个未用面不用加入。两面版删去 $`b,H'_b`$。[gate.h](gate.h) 实现了批量缓存，[index_gate.h](index_gate.h) 可在索引展开时过滤。[batch_link.cpp](batch_link.cpp) 仍按条调用整表判定。

## 3　实测范围

下表只使用主项目 `delivery/gate/cross6.in` 的第一条记录，未重新搜索全样本。各行选定的两个位置按原算法编号。前两列尺寸是在两张对应缺口方均已指定下实算的候选池大小。表中的“通过逐行”表示第三格的七个置换列表均非空，并不保证可组合。

| 行 | 选用位置 | 两池大小 | 不交对 | 全禁集下通过逐行 | 仅三张缺口方时通过逐行 | 两种情况下完整第三格 |
|---:|---|---|---:|---:|---:|---:|
| 1 | 5、3 | 97、133 | 4 | 0 | 3 | 0 |
| 2 | 3、4 | 114、350 | 8 | 1 | 8 | 0 |
| 3 | 5、2 | 72、114 | 2 | 2 | 2 | 0 |
| 4 | 5、4 | 65、115 | 9 | 3 | 9 | 0 |
| 5 | 4、3 | 65、72 | 2 | 0 | 2 | 0 |

第一行五个位置的候选池按列编号为 131、5,338、133、334、97，与原算法精确覆盖列表逐项相同。用第三格整池时第一行改选 5、1 为前两格，剩两对，第三格仍为空。按两格强制方案进行整表判定时，程序按交集大小优先处理第四行，生成 180 张单格候选，9 对不交，3 对通过逐行，完整第三格为零。

只用 $`H_1,H'_5`$ 的进一步放宽仍失败。第一行产生 633 个不交对，632 个通过逐行，恰一个通过第三格，末两色检验失败。这一结果只涉及上述带标号交叉切片和两张指定普通面。

[只数缓存键的程序](reuse.py) 读取该文件所有 121 条记录的标识。固定 $`H_1,H'_5`$ 有 81 个键，49 个出现一次，28 个出现两次，4 个出现四次。再加 $`H'_3`$ 有 90 个键，63 个出现一次，25 个出现两次，2 个出现四次。此组只减少九个不同键，考虑到不交对从 4 增为 633，优先用三面版本。其余数据需根据实际重用率判断。

五值 `cross5.in` 交叉例的四行各自得到一个补法，整表给出 500 行并通过原算法的全部三列、四列验证。六值局部阳性检验从 [witness.dat](witness.dat) 构造一行，再给每个未知位置设置与已知解不冲突的一张普通面和一张缺口方作为禁集。五个候选池大小依次是 10、30、44、14、15。直接逐池穷举、第三格整池位集、前两格强制的方法得到同一个唯一解。10 种三面预筛及一次两面预筛均保留它。这些人工禁集仅验证单行算法。

## 4　复算

在`slices` 目录使用已有主项目的本地输入。程序和输入的 SHA-256 分别如下。

| 文件 | SHA-256 |
|---|---|
| `tools/cohere/crossrow.cpp` | `CFD74ED77183B9C02592FBF5C7F6563E74A2E6B3E15D8B64BC2552D9DBC4B921` |
| `delivery/gate/cross6.in` | `0E9C0498EB0664B806BE9589661BB0C837E95FEEF82006E9238B22400FB00EC2` |
| `delivery/gate/cross5.in` | `679D951CF06A6BC1CD4F9B02196C12E0A8409138B02F347C3D10BE1D2B478514` |

```powershell
$d='../delivery/gate'
foreach ($n in 5,6) {
    & tools/run.ps1 g++ -O1 -std=c++14 -march=native "-DORDER=$n" delivery/batch_link.cpp -o "tools/scratch/link$n.exe"
    & tools/run.ps1 "tools/scratch/link$n.exe" "$d/cross$n.in" 1 "tools/scratch/result$n.csv"
}
& tools/run.ps1 g++ -O1 -std=c++14 -march=native -DORDER=6 delivery/batch_probe.cpp -o tools/scratch/probe6.exe
& tools/run.ps1 tools/scratch/probe6.exe "$d/cross6.in" 1 1 check
& tools/run.ps1 tools/scratch/probe6.exe "$d/cross6.in" 1 5 force
& tools/run.ps1 g++ -O1 -std=c++14 -march=native delivery/prefix_probe.cpp -o tools/scratch/prefix_probe.exe
& tools/run.ps1 tools/scratch/prefix_probe.exe "$d/cross6.in"
& tools/run.ps1 tools/scratch/prefix_probe.exe "$d/cross6.in" 1
& tools/run.ps1 python delivery/reuse.py "$d/cross6.in"
& tools/run.ps1 g++ -O1 -std=c++14 -march=native delivery/positive.cpp -o tools/scratch/positive.exe
& tools/run.ps1 tools/scratch/positive.exe delivery/witness.dat
```
