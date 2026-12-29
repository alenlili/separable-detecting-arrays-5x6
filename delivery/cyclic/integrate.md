# 循环分类的复验与依赖

## 独立运行

整个交付目录可移至其他位置，运行时不读取兄弟项目。需要 Python 3.10 或更高版本的标准库、支持 GNU 位运算的 C++14 编译器。入口按脚本自身位置定位源码与快照。每次在给定父目录中新建唯一的运行目录，记录编译日志、枚举日志及数据。使用单核并降低子进程优先级。

~~~powershell
python -B replay.py quick ./runs
~~~

| 入口的首个参数 | 检验范围 |
|---|---|
| quick | 五值完整枚举及重标，六值两方计数与 58 条断点，14 份输入的散列和格式，四份目录重标，八阶交叉检验，正则作用抽检。故意复用正解前缀和转换目录，两次都应拒绝写入。 |
| base | 五值完整枚举，两种六值局部限制的完整枚举，输出与保存的切片按文本比对，独立窗口检验及重新标号。 |
| catalogs | 全部 14 份上游原始输入的鉴别、转换和相容性检验。 |
| regular | 正则四阶作用完整枚举及重标，八阶独立检查、剩余四阶类型的单方计数。 |
| full | 依次完成 base、catalogs 和 regular。 |

输出路径均由调用者指定。全部 C++ 生成器使用 [output.h](output.h) 排他创建新文件。候选解没有给定输出前缀时，六值结果会直接打印。程序非零退出、断言失败或计数不符均不能解释为排除。只有 5 值程序在每个新前缀下写出的六条记录与完整汇总一致，才由 [check5.py](check5.py) 执行分类。

## 上游输入

[inputs.tsv](inputs.tsv) 固定 14 份原始数据的相对路径、记录数、逐字节 SHA-256、字段格式、分类文档与生成程序。[upstream.zip](upstream.zip) 仅保留表中 14 份输入的原始字节，生成程序与说明收在仓库的 `delivery/` 目录，压缩包 SHA-256 为

~~~text
3760794EF469AA6EF719F7D1887C18FAD53DCE3C2E5C947E01784FD31A9F858E
~~~

复算时，`catalog.py` 读取压缩包，逐项检查散列、格式、记录数，再转换为 720 位普通切片记录或扭转记录。证明上游清单穷尽性要按 `inputs.tsv` 指出的文档和生成程序另行复算。五值嵌入从 [five.md](../five.md) 接到 [five_slices.md](../five_slices.md)，五对缺值图从 [four_links.md](../four_links.md) 接到 [five_links.md](../five_links.md)。逐行核验与散列不能代替生成过程。

## 结论之间的依赖

| 结论 | 主要材料 | 依赖的上游结论 |
|---|---|---|
| 每个至少出现两次 $`a`$ 的普通行集的纯列群恰为 $`C_5`$ | README 第 1 至 4 节，levels.h、windows.h、output.h、align.cpp、reflection.cpp | 无。fold.dat、mirror.dat、check_windows.py 用于独立核对末层，建议同时保留。 |
| 所有 180 行切片的群在列上的作用忠实，群阶整除 8 | README 的窗口定义，slices.md 第 1 至 3 节，levels.h、windows.h、output.h、reframe.cpp、axis.py | 仅需 brep、dgpair、fixed3、turns_base、twd_slices、c5reps 六份单张分类。不需要其后的平行切片排除。 |
| 群阶整除 4，阶为 4 时只可能是两个不相交换位的群 | 上一项加 regular.md 第 1 至 3 节、regular.cpp | 除上一项外无新增目录。八阶交叉检验和剩余情形的计数分别另用 dihedral.cpp、diagonal.py。 |
| 三重交集至多 174、至少 1,368 种删法留下 435 行 | slices.md 第 4 节及重标程序 | 前者用 intersection30 及一般上界，后者用 q337_rep 和 quartet.md 的计数恒等式。各自独立。 |
| 五值纯循环的 90 张表、四个轨道 | README 的窗口模型和第 5 节，levels.h、windows.h、output.h、model5.cpp、check5.py | 无。 |

另见[重复行唯一性](distinct.md)。`replay.py full` 还会检验重复行重建、边界计数和五值对照。`free` 含额外的六值限额试算，不能用作排除证明。独立运行时请保留 `inputs.tsv` 和 `upstream.zip`。
