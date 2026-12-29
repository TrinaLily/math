# The sharp simplex constant for counting affine lines

[Read the anonymous preprint](paper/line-count.pdf) · [LaTeX source](paper/line-count.tex) · [Main Lean statements](LineCount.lean) · [Verification record](verification.txt)

## 中文导读

把原图复制成 $n$ 份，每份只把一个不同的点移到同一个目标位置。重新数直线，重合的直线只算一次。所有新图的平均直线数，最少能达到原图的几成？

Kiss 和 Marichal 猜测，圆周上的点已经能使这个比例降到最低。论文证明，猜想恰好在 $2\le n\le 7$ 时成立。八个点就能给出反例。两条相交直线上各放四个点，交点留空。把任一点移到交点，直线数都从 18 降到 14，平均比例为 $7/9$，低于猜想给出的 $25/32$。

[论文第 2 页](paper/line-count.pdf#page=2) 画出了这个反例。[Lean 主文件](LineCount.lean) 给出了任意维数 $q\ge 2$ 的最优常数和全部等号情形。下方列出验证命令和各定理对应的源文件。

## Main result

For a tuple $X=(x_1,\ldots,x_n)$ in $\mathbb{R}^q$, let $D(X)$ be the number of distinct affine lines spanned by pairs of different points. Entries may repeat. Write $X_i^z$ for the tuple obtained by replacing $x_i$ with the same point $z$ for each choice of $i$.

The [conjecture of Kiss and Marichal, §6, first item](https://arxiv.org/pdf/2110.06807#page=15) asks for the least constant in

$$
D(X) \le K_{n,q}^* \sum_{i=1}^n D(X_i^z).
$$

For all integers $n,q\ge 2$, the sharp value is

$$
K_{n,q}^* =
\left(n-2+\min\left\{\frac{2}{n},\frac{4}{\lfloor n^2/4\rfloor+2}\right\}\right)^{-1}.
$$

The conjectured value $(n-2+2/n)^{-1}$ holds exactly for $2\le n\le 7$. For the first counterexample, take $(k,0)$ and $(0,k)$ for $k=1,2,3,4$ and replace any one point by the origin. The line count drops from $18$ to $14$, giving $18/(8\cdot14)=9/56>4/25$.

## Equality cases

Assume $D(X)>0$. The following list is exhaustive.

- For $2\le n\le 7$, equality holds for distinct points with no three collinear and $z$ one of the points.
- For $n\ge 7$, equality holds for distinct points on two lines meeting at $z$, with $z$ absent and the group sizes differing by at most one.

Both families occur at $n=7$. If $D(X)=0$, equality holds exactly when every entry equals $z$.

## Check the proof

Install [Elan](https://github.com/leanprover/elan) and Git. To obtain a fresh copy, run

```sh
git clone https://github.com/TrinaLily/math.git
cd math
```

From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true LineCount.lean
```

The first command fetches precompiled Mathlib dependencies. A fresh checkout needs network access. The project specifies Lean `4.24.0` in [lean-toolchain](lean-toolchain) and Mathlib `v4.24.0` in [lakefile.toml](lakefile.toml). The [manifest](lake-manifest.json) pins the dependency revisions.

The last command prints the axioms used by the principal theorems. The [local verification record](verification.txt) lists the compiler version, results of checking all project files in an empty output directory, axiom reports and source hashes. It uses precompiled dependencies. Each reported theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The [GitHub Actions workflow](.github/workflows/lean.yml) runs the build and the entry-point check on pushes and pull requests.

## From the paper to Lean

The main namespace is `KMLine`. The [entry point](LineCount.lean) imports every proof module.

| Paper | Lean declarations | Source |
| --- | --- | --- |
| Theorem 1, admissible constants and least value | `optimal_lines`, `optimal_isLeast` | [LineCount](LineCount.lean) |
| Threshold and sharpness in every dimension | `conjecture_iff`, `euclidean_sharp`, `best_formula` | [Sharp](LineCount/Sharp.lean) |
| Section 2, parabola | `parabola_sharp`, `small_sharp` | [SmallSharp](LineCount/SmallSharp.lean) |
| Section 2, two coordinate axes | `EightPoints.large_sharp` | [LargeSharp](LineCount/LargeSharp.lean) |
| Figure 1, exact counts | `EightPoints.initial_count`, `EightPoints.replaced_count`, `EightPoints.lines_counterexample` | [Counterexample](LineCount/Counterexample.lean) |
| Embedding the examples into higher dimensions | `euclidean_embedding` | [Embed](LineCount/Embed.lean) |
| Lemmas 2 and 3 and the common bound | `radial_hits`, `off_hits`, `cross_bound`, `group_bound`, `line_bound` | [LineBound](LineCount/LineBound.lean) |
| Theorem 4, up to seven entries | `Ordinary`, `small_rigidity_iff` | [SmallCases](LineCount/SmallCases.lean) |
| Theorem 4, from eight entries onward | `balanced_sharp`, `rigidity_iff` | [Rigidity](LineCount/Rigidity.lean) |
| Theorem 4 and the zero case, in real-valued form | `Balanced`, `equality_iff`, `zero_equality_iff` | [LineCount](LineCount.lean) |

`lines X` takes a finite set of affine spans, which removes duplicate representations of the same line. The explicit eight-point computation uses sets of points and exact intercept labels. `count_agrees` identifies this count with the affine-subspace count. The natural-number expression `n*n/4` implements the floor in the formula. The general counting argument and the equality classification work in any real vector space. Existence of sharp examples in the Euclidean statement uses $q\ge2$.

## Build the paper

With a TeX distribution containing pdfLaTeX, Latin Modern, AMS packages, Microtype, TikZ and Hyperref, run

```sh
cd paper
pdflatex -halt-on-error line-count.tex
pdflatex -halt-on-error line-count.tex
```

The figure and references are part of the source file.

## Provenance

The question appears in G. Kiss and J.-L. Marichal, [*Nonstandard n-distances based on certain geometric constructions*](https://doi.org/10.1007/s13366-022-00623-5), *Beiträge zur Algebra und Geometrie* **64** (2023), 107–126, §6, p. 125.

This is an anonymous preprint. OpenAI Codex was used to develop the arguments, write the Lean proofs and draft the manuscript. The Lean checks establish the formal statements. They do not establish publication priority or constitute peer review.
