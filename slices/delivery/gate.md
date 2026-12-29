# 交叉切片的批量预筛、最小证书和缺口索引

**六值一般存在性仍未判定。** 给定同一标号的交叉切片，这里可以在只取到两张或三张指定缺口面时排除一批立方组合。本页的有限覆盖只针对原算法的两个已给样本。所有方法均允许不具对称性的整表。

|六值输入|交叉切片组|立方对|整对轨道|最少局部证书|两面证书|另一路证书|
|---|---:|---:|---:|---:|---|---|
|`cross6.in`|1|121|18|7|[7 条两面](double7.dat)|[6 条三面和 1 条两面](project7.dat)|
|`xcheck20.in`|5|20|16|每组 1|[5 条两面](double5.dat)|[5 条三面](project5.dat)|

**实用建议。** 已有完整立方对时，遇到成组的大对称样本，优先用 `gate_run representatives` 取代表交给原 `x7q`。小组可直接用 `x7q`，或用 `same` 检查并缓存同一前两格。需要短证书时用 `plan_run`。如果一侧只出了一张方，已证的两面失败能立即禁用另一侧某个位置的某张方。在这两个样本上从头逐个求两面证书的成本较高，建议只复用已有规则，或在大量重复且估价低的投影上求证。

## 1　为何可以合并

沿用[单行原理](batch.md)。输入 `u v x y` 中，`u` 给出 $`T_{0j}`$，`v` 给出 $`T_{i0}`$，`x` 给出 $`H'_j`$，`y` 给出 $`H_i`$。交叉中心 $`T_{00}`$ 相同。程序中首项为切片编号的字符串仍使用原算法普通符号 0 到 5。内部面用 `Plane[x]` 的第 $`7y+z`$ 位表示点，内部 0 为星，普通值为 1 到 6。

[orbit.h](orbit.h) 在后三个坐标上取角色置换和各自固定星的独立重标。先定角色次序，再定第一坐标的 720 种置换。中心表在第三坐标为星时定义从第一坐标到第二坐标的双射，第二坐标为星时同样确定第三坐标，所以另两置换唯一。逐一核验中心、两边全部普通面及缺口方，允许交换两边，各边的五个位置按面内容唯一重排。这样穷尽保持这对有根边界的上述变换。每个变换都是五列表坐标及符号的可逆变换，任一补法随之搬运。合并等价的输入无需假定一个补法自身被这个变换固定。

对每个整对取最小像，可把 121 条降到 18 个轨道。它的边界群阶为 10，保方向和换方向各 5 个。另五组的群阶依次为 2、2、2、1、2。只取代表时输出每轨道遇到的第一条原始记录，用其求出的整表可直接复核。缓存达到 4,096 个代表时清空，最多重复检验，不会丢掉新轨道。

固定方向 $`d`$、行 $`i`$、两列 $`a,b`$，给定的三张方为 $`H_i,H'_a,H'_b`$。两面模式只给前两张。其余位置仍避开 $`T_{0j}`$。整表若存在，这一行必能在放宽后填满。故单行失败可以同时排除所有共享指定方的记录，以及这些记录经上述群作用得到的全部像。两列交换必须连同各自的方一起交换。已有行产生的附加禁点不能用于这种共享。

证书每行五个十进制整数，依次为输入条号、方向、行、列一、列二。除方向外均从 1 起算。方向 0 如上，方向 1 对调横竖，列二为 0 表示只给两面。两类独立核验如下。

* [project_verify.cpp](project_verify.cpp) 调用原 [prefix_filter.h](prefix_filter.h) 穷尽这些单行。`double7.dat` 七个键产生的不交对分别为 429、337、703、404、293、704、3972。最后两键分别有 1、3 个完整第三格，末两色检验均失败。其余五键没有第三格。`project7.dat` 改用三面后只需 18、5、703、7、11、3、103 对。
* [project_check.py](project_check.py) 独立从普通点重建边界和群，遍历所有记录、方向和位置，直接算出每个投影及所有群像能覆盖的原始记录集合。对 `cross6.in`，两面、三面各只有 34 种不同覆盖集合，任一种最多 20 条，混用也至少要 $`\lceil121/20\rceil=7`$ 条。两份证书分别给出六块各 20 条以及单独第 49 条，恰好无交并满 121 条。五个四条组各能用一个证书覆盖。最小性仅指固定边界及上述群、固定位置并指定两面或三面的单行失败投影。更强的必要条件、更多等价关系、改变交叉起点均不在此下界内。

## 2　缓存、代价和截断

[contract.h](contract.h) 明确检查普通符号、长度、投影、面和方的不交性、交点、立方各层及根面。`prefix_probe INPUT` 仍只测首条的五行，附加十进制 1 至 5 时测试指定数量的两面行。超范围、非数字、空文件和残缺记录均报错退出。旧 `batch_probe` 和 `batch_link` 的条数、行数、模式及输入检查也已加强。旧探针用于小规模复核，批量输入走有上限的入口。

[gate.h](gate.h) 和 [stream_gate.h](stream_gate.h) 分开缓存完整候选池及已判定结果。池键是完整可用点集，结果键是方向、行列位置与指定方的全部带标号内容。分组以对齐的边界为准，换组清空。普通符号数固定于一个引擎。直接单行测试另起缓存。通过仅表示这个放宽行可填。

|入口|用途|
|---|---|
|`gate_run 6 INPUT same`|与 `x7q` 选同一行和前两格，缓存相同的三面键。`plain` 关闭两类缓存。|
|`gate_run 6 INPUT auto`|比较横竖两个方向。`route` 还检查已证失败键能否直接复用。|
|`gate_run 6 INPUT orbit`|整对规范化选位置，再按三面规范像合并键。|
|`gate_run 6 INPUT fixed`|诊断用。固定第 1 行第 5 和第 3 列，在 121 条中 4 条触发上限，均原样送出。|
|`plan_run 6 INPUT`|[plan.h](plan.h) 按整对轨道建立投影覆盖集合，先最小化证书数，再比较估价。加 `cheap` 优先最小化估计总代价。|

`plan_run` 每块至多 256 条、64 个整对轨道。至多 18 个轨道时，动态规划在未覆盖集合中取首项，尝试包含它的每个投影并扣掉对应集合。其余块按单位新增覆盖量的估价贪心选择。估价按两个禁集在普通首坐标层的重合点数乘 5、星层重合点数乘 3 求和，设为 $`s`$，单格估价为 $`(10+s\bmod10)2^{\lfloor s/10\rfloor}`$。位置选择与估价均不参与失败证明。最少投影数只有在相应投影都证实失败后才给出同样大小的否决证书。

六值时第一格可用集的大小是 $`156+`$ 两禁集的重合点数。先查较小的池。`plan_run` 若第二格可用集超过 182 点，就按首格逐个生成第二格。超过 186 点时放掉第二个列缺口，改为每次从其余四格中选择可用集最小的一格，保留该格的边界禁点。每个真解仍在某一分支。若此放宽成功，记为暂缓。例子为第 4 条第 4 行第 3 列，两个禁集重合 57 点，改用第 5 列的单独缺口就排除了对应的 20 条。

默认逐层至多 256 项，完整池至多 8,192 张，缓存合计至多 49,152 张，池键和判定键各至多 4,096 个。单池或逐格搜索节点上限为 262,144，池乘积上限 1,500,000，不交对上限 2,048。截断从不作为失败，也不把半个池放入缓存。两入口在标准输出只写仍需原算法检查的原始记录，包含通过与暂缓两类。`representatives` 则只做等价合并。统计和可选的 `trace` 写到标准错误。退出非零时应丢弃该轮输出。

## 3　缺口索引展开前的否决

[index_gate.h](index_gate.h) 接受主项目 `CatalogK::Index` 对象。调用方先包含 `orbit.h`，再包含原算法 `kindex.h` 或已经包含它的文件，最后包含本接口。令 `q` 为原算法 `batchK.cpp` 的 X 侧 `Query`，已在共同标号下执行 `prepare()`。`ys` 是 1 至 64 条同组、已对齐的 Y 立方字符串。大组可按块处理。

```cpp
IndexGate::Scan scan(pr, index, Census::inverse(q.to), base, ys);
scan.learn(axis, i, a, h, ha);
scan.solve(q.no, IndexGate::Policy::Both,
    [&](int yno, const CatalogK::Tables& x) {
        keep_for_full_check(q.print(x), ys.at(yno));
    });
```

`keep_for_full_check` 表示调用方的后续处理。`learn` 可调用零次或多次，位置用 0 至 4，参数只需指定位置的两张方。它先用当前边界独立证明失败，通过或暂缓不生成任何掩码。索引编号的方先按 `inverse(q.to).act` 还原。若另一侧来自另一请求，也要先逆其自身变换，再实施交叉对齐。

**两面失败给出逐位置禁方。** 例如 $`H_i=h,H'_a=k`$ 失败，则对所有第 $`i`$ 面为 $`h`$ 的 Y，X 的第 $`a`$ 面不能是 $`k`$。将全部群像转到 X 请求的规范坐标，按打包后的方与位置存储相应 Y 的 64 位掩码。它能在 `Index::access` 前准备好。读到主面编号时立即剔除被禁的 Y，若整块全禁则跳过整个主面桶。其余四张方也逐位置施加同一规则。无需写入原算法索引或删除原本合法的缺口立方。

**三面失败能一次删去多种分配。** 固定索引主面后，余下四张方有 24 种位置双射。先将四个 `choice` 位集转为 24 位并求交，得到全部可行分配。若一条否决只依赖索引侧一个位置，就清去这个位置相同的所有分配。依赖两个位置时清去两个位置都相同的分配，同时检查对侧指定面相同的其他 Y。若只依赖索引主面，可省略该 Y 对应的后续桶项。`Both` 在可行分配上选三面，`Pivot` 在桶内首次确定有可行分配时只试主面和对侧两面，较难的主面直接保留。`Hybrid` 顺次用两者。`Replay` 只施加已证的两面禁方，可用于检查纯索引效果。

[index_replay.cpp](index_replay.cpp) 直接只读包含原算法 `batchK.cpp`，按样本 X 立方在根面稳定子下的完整轨道建小索引。仅用稀疏映射替换初始化所需的大哈希表，复用原 `group`、`stack`、`action`、`access`、`solve` 及 `Query`。先确认原算法求出的 X 严格等于输入集合，再对 5 个主面位置各自核对完整笛卡尔积，另逐项核对 $`5\cdot 2^{16}=327680`$ 个可用位置矩阵。强制资源上限为零时应保留全部 141 条。

|样本|原小索引桶项|仅试主面后实际读取|预先加入全部两面规则后实际读取|预禁后仍送出|
|---|---:|---:|---:|---:|
|121 条|22|22|22|0|
|另 20 条|24|21|18|0|

121 条预禁按证书顺序加入后剩余数为 101、81、61、41、21、1、0，规则压到 15 个不同的规范方。按默认主面，18 个主面与 Y 的组合在进入桶之前被禁，对应 33 个完整立方对，另 88 个分配在还原全部表之前被禁。每个主面桶仍有需要检查的 Y，因而读过的桶项数未降。每组改用另四种主面都复验为零输出。规则取样位置选自已知前缀，接口不需要整对才能验证规则。小索引既没有重新生成完整的 264,248 类立方目录，也不能代表完整索引的扫描节省率。

## 4　计时与通过范围

[compare.cpp](compare.cpp) 直接包含原算法 `x7q.cpp`，按 `quick` 选择首行，逐级调用原 `fastrow` 至首行结束。每种模式从同一批已读入的字符串开始，重复轮次清缓存。时间含分组、对齐、规范化和搜索，文件读取、共同的准备与后续整表搜索除外。Windows、MinGW GCC 6.3、C++14、`-O2 -march=native`、单核 BelowNormal。下表每格为平均 CPU 毫秒和墙钟毫秒，121 条重复 3 次，20 条重复 7 次。Windows 进程时间量化为约 15.6 毫秒，且同机另有作业，小差异不据以排序。原始输出见 [gate-times.txt](gate-times.txt)。

|方法|121 条 CPU / 墙钟|20 条 CPU / 墙钟|
|---|---:|---:|
|原 `x7q` 首行|468.8 / 935.2|37.9 / 75.6|
|同位置三面缓存|312.5 / 497.0|33.5 / 83.6|
|整对取代表后 `x7q`|78.1 / 159.3|67.0 / 102.0|
|规范三面键|99.0 / 223.8|67.0 / 109.0|
|最少投影|322.9 / 655.5|91.5 / 132.2|
|优先估价|166.7 / 252.5|46.9 / 50.5|

原 `x7q` 分别有 83、4 条通过前两格，没有通过第三格的记录。`same` 逐条比较前两格判定全部一致，三面键命中 27、10 次，额外池命中 14、1 次。`orbit` 命中 105、10 次，实际求解 16、10 个三面键。`cheap` 各用 11、6 个键。以上六值批次都没有通过或暂缓的记录。三面版忽略后三个位置的缺口，但检验整行，和原程序的前三格检验没有一般的强弱关系。

五值完整阳性 `cross5.in` 经过取代表、同位置、规范三面和两种覆盖选择都保留。原算法原程序从保留的输入找回 500 行，另用 Python 核对所有三列和四列投影。六值 [witness.dat](witness.dat) 的人工单行有唯一已知填法，全部 10 个三面键、对调后的 10 次缓存读取、两面检验均保留它。单行阳性没有给出六值五列整表。

## 5　复验

从`slices` 目录运行，主项目只作只读依赖。保留断言。旧探针放在 `tools/scratch`，不要重定向到主项目。

```powershell
$d='../delivery/gate'
$src='../tools/cohere'
foreach ($name in 'gate_run','plan_run','compare','index_replay','project_verify','prefix_probe','positive') {
    & tools/run.ps1 g++ -O2 -std=c++14 -march=native "delivery/$name.cpp" -o "tools/scratch/$name.exe"
}
& tools/run.ps1 g++ -O1 -std=c++14 -march=native -DORDER=6 delivery/batch_probe.cpp -o tools/scratch/probe6.exe
& tools/run.ps1 g++ -O1 -std=c++14 -march=native -DORDER=6 delivery/batch_link.cpp -o tools/scratch/link6.exe
foreach ($n in 5,6) {
    & tools/run.ps1 g++ -O2 -std=c++14 -march=native "-DORDER=$n" "$src/x7q.cpp" -o "tools/scratch/x7q$n.exe"
}
& tools/run.ps1 g++ -O2 -std=c++14 -march=native -DORDER=5 delivery/compare.cpp -o tools/scratch/compare5.exe
& tools/run.ps1 python delivery/gate_check.py
& tools/run.ps1 tools/scratch/gate_run.exe 6 "$d/cross6.in" representatives > tools/scratch/representatives.in
& tools/run.ps1 tools/scratch/plan_run.exe 6 "$d/cross6.in" trace
& tools/run.ps1 tools/scratch/compare.exe cross6 3
& tools/run.ps1 tools/scratch/compare.exe xcheck20 7
& tools/run.ps1 tools/scratch/compare5.exe cross5 50
& tools/run.ps1 tools/scratch/index_replay.exe "$d/cross6.in" "$d/xcheck20.in"
& tools/run.ps1 tools/scratch/index_replay.exe --learn "$d/cross6.in" delivery/double7.dat
& tools/run.ps1 tools/scratch/index_replay.exe --learn "$d/xcheck20.in" delivery/double5.dat
foreach ($suffix in 7,5) {
    $file=if ($suffix -eq 7) {"$d/cross6.in"} else {"$d/xcheck20.in"}
    foreach ($prefix in 'double','project') {
        & tools/run.ps1 tools/scratch/project_verify.exe $file "delivery/$prefix$suffix.dat"
        & tools/run.ps1 python delivery/project_check.py $file "delivery/$prefix$suffix.dat"
    }
}
```

`project_check.py` 使用 Python 3.10 或更新版本。若 PowerShell 版本会将重定向结果转成 UTF-16，请用 `Set-Content -Encoding ascii` 保持输入为 ASCII。用于本次核验的 SHA-256 如下。

|原算法文件|SHA-256|
|---|---|
|`cross6.in`|`0E9C0498EB0664B806BE9589661BB0C837E95FEEF82006E9238B22400FB00EC2`|
|`xcheck20.in`|`07C78D136EAFC4EE4A46627E87177A4D1E67DE961FBA3C371FCE61F79C12A28D`|
|`cross5.in`|`679D951CF06A6BC1CD4F9B02196C12E0A8409138B02F347C3D10BE1D2B478514`|
|`x7q.cpp`|`89F34F1D4F69E4293FE4CA3067610FC18B4254C302CDF1CFF45D4C6AD1AD0004`|
|`kindex.h`|`042DAC313B22C3B98FA587D20D26DCFFAE9E12F0F596CCB9060CB66A11761AEB`|
|`batchK.cpp`|`DBC395B9BF064885EDABEB5B71E5875D6FA42561D7FACAB4CD424E426F9DD08D`|
