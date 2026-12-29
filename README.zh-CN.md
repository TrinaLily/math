<p align="right"><a href="./README.md">English</a> | <strong>简体中文</strong></p>

# 仿射直线计数的最优单纯形不等式常数

[英文预印本](paper/line-count.pdf) · [LaTeX 源码](paper/line-count.tex) · [Lean 主定理](LineCount.lean) · [验证记录](verification.txt)

把一幅有 $n$ 个点的图复制成 $n$ 份。每份只移动一个点，让每个点都恰好有一次机会移到同一个目标位置。重新数出各图中的直线，重合的直线只算一次。新图的平均直线数，最少能达到原图的几分之几？

**本文求出了精确的最优常数，并完整刻画了所有取等情形。** 两项结论适用于任意点数 $n\ge 2$ 和任意维数 $q\ge 2$，均已用 [Lean 4](LineCount.lean) 形式化证明。

## 从八点反例到最优常数

[aggie7375 仓库中已有的八点反例](https://github.com/aggie7375/solved-conjectures/blob/3d8a324bf03fda28b5eda27a40e60363caba65b5/solutions/kiss-marichal-number-of-lines/PROOF.md) 推翻了 Kiss 与 Marichal 的猜想。在两条相交直线上各放 4 个点，交点留空。把任意一个点移到交点，直线数都从 18 降到 14。所得比例 $7/9$ 略低于猜想给出的 $25/32$。[论文图 1](paper/line-count.pdf#page=2) 标出了消失的四条直线。

这个例子说明，平面上八个点的常数**至少为** $9/56$。本文证明，在任意维数 $q\ge 2$ 下，无论八个点如何排列、目标位置如何选取，取 $9/56$ **就足够了**。对于一般的点数，我们按照各点与目标位置确定的直线分组，再逐步分析计数不等式何时取等。

## [定理 1](paper/line-count.pdf#page=1) · 精确最优常数

设 $X=(x_1,\ldots,x_n)$ 是 $\mathbb{R}^q$ 中的有序点列，允许点重合。用 $D(X)$ 表示由其中任意两个不同位置的点确定的不同仿射直线数。记 $X_i^z$ 为把第 $i$ 个点 $x_i$ 替换为 $z$ 后得到的点列。

[Kiss 与 Marichal 在论文第 6 节第一项中提出的猜想](https://arxiv.org/pdf/2110.06807#page=15) 关注使下式对所有 $X$ 和 $z$ 都成立的最小常数 $K_{n,q}^*$。

$$
D(X) \le K_{n,q}^* \sum_{i=1}^n D(X_i^z).
$$

对任意整数 $n,q\ge 2$，该常数的精确值为

$$
K_{n,q}^* =
\left(n-2+\min\left\lbrace \frac{2}{n},\frac{4}{\lfloor n^2/4\rfloor+2}\right\rbrace\right)^{-1}.
$$

原图至少有一条直线时，最小平均比例为 $1/(nK_{n,q}^*)$。猜想中的常数 $(n-2+2/n)^{-1}$ 恰好在 $2\le n\le 7$ 时最优。当 $n=8$ 时，最优常数比猜想给出的 $4/25$ 大 $1/1400$。

## [定理 4](paper/line-count.pdf#page=4) · 完整等号分类

若 $D(X)>0$，所有能达到等号的配置如下。

- $2\le n\le 7$ 时，各点互不重合，任意三点不共线，目标位置 $z$ 是其中一个点。
- $n\ge 7$ 时，各点互不重合，分布在两条相交于 $z$ 的直线上。交点处没有原始点，两条直线上的点数之差至多为 1。

$n=7$ 时，两类配置都能达到等号。若 $D(X)=0$，则等号成立当且仅当所有点都与 $z$ 重合。

## 验证 Lean 证明

安装 [Elan](https://github.com/leanprover/elan) 和 Git，然后克隆仓库。

```sh
git clone https://github.com/TrinaLily/math.git
cd math
```

在 `lakefile.toml` 所在的目录运行以下命令。

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true LineCount.lean
```

第一条命令下载 Mathlib 的预编译缓存，首次构建需要联网。[lean-toolchain](lean-toolchain) 指定 Lean `4.24.0`，[lakefile.toml](lakefile.toml) 指定 Mathlib `v4.24.0`，[依赖清单](lake-manifest.json) 锁定各项依赖的具体版本。

最后一条命令会列出主要定理依赖的公理。[本地验证记录](verification.txt) 包含编译器版本、从空输出目录开始检查全部项目文件的结果、公理报告和源码哈希。本地检查使用了预编译的依赖库。报告中的定理均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[GitHub Actions 工作流](.github/workflows/lean.yml) 会在推送和提交拉取请求时自动构建项目并检查入口文件。

## 论文与 Lean 源码对照

项目的主命名空间是 `KMLine`。[入口文件](LineCount.lean) 导入全部证明模块。

| 论文内容 | Lean 声明 | 源文件 |
| --- | --- | --- |
| 定理 1，所有可行常数及其最小值 | `optimal_lines`、`optimal_isLeast` | [LineCount](LineCount.lean) |
| 猜想的适用范围与各维度的最优性 | `conjecture_iff`、`euclidean_sharp`、`best_formula` | [Sharp](LineCount/Sharp.lean) |
| 第 2 节，抛物线上的点 | `parabola_sharp`、`small_sharp` | [SmallSharp](LineCount/SmallSharp.lean) |
| 第 2 节，两条坐标轴上的点 | `EightPoints.large_sharp` | [LargeSharp](LineCount/LargeSharp.lean) |
| 图 1，八点反例的精确计数 | `EightPoints.initial_count`、`EightPoints.replaced_count`、`EightPoints.lines_counterexample` | [Counterexample](LineCount/Counterexample.lean) |
| 将平面构造嵌入高维空间 | `euclidean_embedding` | [Embed](LineCount/Embed.lean) |
| 引理 2、引理 3 和一般情形的界 | `radial_hits`、`off_hits`、`cross_bound`、`group_bound`、`line_bound` | [LineBound](LineCount/LineBound.lean) |
| 定理 4，至多七个点 | `Ordinary`、`small_rigidity_iff` | [SmallCases](LineCount/SmallCases.lean) |
| 定理 4，至少八个点 | `balanced_sharp`、`rigidity_iff` | [Rigidity](LineCount/Rigidity.lean) |
| 定理 4 和零直线情形的实数形式 | `Balanced`、`equality_iff`、`zero_equality_iff` | [LineCount](LineCount.lean) |

`lines X` 将点对确定的仿射直线收集为有限集，从而消除同一直线的重复表示。八点反例用点集表示直线，并用精确的截距标识进行计数。`count_agrees` 证明这一计数与仿射子空间的计数一致。自然数除法 `n*n/4` 实现了公式中的向下取整。

一般计数不等式和等号分类适用于任意实向量空间。欧氏空间中构造达到最优值的例子用到了 $q\ge2$ 这一条件。

## 编译论文

准备含有 pdfLaTeX、Latin Modern、AMS 宏包、Microtype、TikZ 和 Hyperref 的 TeX 发行版，然后在仓库根目录运行以下命令。

```sh
cd paper
pdflatex -halt-on-error line-count.tex
pdflatex -halt-on-error line-count.tex
```

插图和参考文献都包含在 LaTeX 源文件中。

## 问题出处与说明

原猜想见 G. Kiss 与 J.-L. Marichal 的 [*Nonstandard n-distances based on certain geometric constructions*](https://doi.org/10.1007/s13366-022-00623-5)，发表于 *Beiträge zur Algebra und Geometrie* 第 **64** 卷（2023 年），第 107–126 页。直线数量猜想位于第 125 页第 6 节第一项。

八点反例及其 [Lean 证明](https://github.com/aggie7375/solved-conjectures/blob/3d8a324bf03fda28b5eda27a40e60363caba65b5/solutions/kiss-marichal-number-of-lines/lean/Lines.lean) 见 aggie7375 的 *Eight points on two axes*，收录于 [solved-conjectures 仓库的提交 3d8a324](https://github.com/aggie7375/solved-conjectures/commit/3d8a324bf03fda28b5eda27a40e60363caba65b5)（2026 年 12 月 18 日）。该证明用每条直线所经过的点的索引集合来区分直线。本仓库用坐标轴截距核验同一反例。

本论文为匿名预印本。数学论证、Lean 证明和论文撰写使用了 OpenAI Codex。Lean 检查确认了形式化命题的证明通过验证。学术优先权和同行评审需要另行确认。
