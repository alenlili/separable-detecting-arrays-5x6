# 七分量定理的独立移植清单

定理适用于任意两张不交的 48 点表，每张在每条合法线上各取一点。沿合法线把异色点连边，所得图至多七个连通分量，而且这个界可以达到。取等例只给出这两张表的局部构型。

|用途|文件|依赖|
|---|---|---|
|证明和计数核对|[components.md](components.md)|至「复验」小节即可。末尾的独立上界八及其交叉检查 [nine.py](nine.py) 可整体省略。|
|上界穷尽|[components.cpp](components.cpp)|C++14，保留断言，需一个含 4,260 代表的目录文件。|
|下界证书|[seven.dat](seven.dat) 与 [components_check.py](components_check.py)|Python 3 标准库，保留断言。直接验证两表和七分量，按分量数算出 128 个有序翻色。|
|从头生成代表|[catalogue.cpp](catalogue.cpp) 与主项目 [check_order7.cpp](../../delivery/check_order7.cpp)|C++14，保留断言。入口只调用 `Order7::all`，移动文件后调整相对包含路径。可直接沿用原算法已生成的 `tools/scratch/ls7.dat`，但完整性论证仍依赖该生成器。|

不依赖切片枚举、六阶立方目录、`batch.h`、缺口索引或拼接程序。下列命令适用于上述文件放在同一目录、并已把 `catalogue.cpp` 的包含路径改为 `"check_order7.cpp"` 的情况。本工作区内复验按 [components.md](components.md) 的相对路径执行，`tools/run.ps1` 只用于本机资源管理。

```text
g++ -std=c++14 -O2 catalogue.cpp -o catalogue
./catalogue catalogue.dat
g++ -std=c++14 -O2 components.cpp -o components
./components catalogue.dat 8 0 4260
./components catalogue.dat 7 411 412
python components_check.py seven.dat
```

目录 SHA-256 为 `EE7630872CC1CED9D0D0080D89353794525BCB584051FC48061908E37F4AFBCF`。核验上界要检查 8 模式全区间结束且无见证，矩形总数 41,913、小分量总数 214,557，各分支与证明中的表一致。7 模式只搜索六矩形型，该单点区间用于重现下界。两模式找到例子和搜索完毕都可能返回 0，单看退出码不足以判断结果。
