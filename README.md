<p align="right"><strong>English</strong> | <a href="./README.zh-CN.md">简体中文</a></p>

# The sharp simplex constant for counting affine lines

[Read the anonymous preprint](paper/line-count.pdf) · [LaTeX source](paper/line-count.tex) · [Main Lean statements](LineCount.lean) · [Verification record](verification.txt)

Make $n$ copies of a configuration of $n$ points. Move a different point in each copy to the same target, then count the distinct lines in each copy. How small can the average count be as a fraction of the original count?

**This paper determines the exact optimal constant and classifies every equality case** for all point counts $n\ge 2$ and dimensions $q\ge 2$. Both results are formalized in [Lean 4](LineCount.lean).

## From a counterexample to the sharp bound

The [eight-point counterexample recorded by aggie7375](https://github.com/aggie7375/solved-conjectures/blob/3d8a324bf03fda28b5eda27a40e60363caba65b5/solutions/kiss-marichal-number-of-lines/PROOF.md) disproves the conjecture of Kiss and Marichal. Place four points on each of two intersecting lines, leaving the intersection empty. Moving any one point to the intersection reduces the count from 18 to 14. The fraction $7/9$ falls just below the conjectured $25/32$. [Figure 1](paper/line-count.pdf#page=2) shows the four lines that disappear.

This example shows that the planar constant must be **at least** $9/56$. We prove that $9/56$ **suffices** for every eight-point tuple and every target in every dimension $q\ge 2$. The general proof groups the points by the lines they determine with the target and tracks when the counting inequalities become equalities.

## [Theorem 1](paper/line-count.pdf#page=1) · Exact optimal constant

For a tuple $X=(x_1,\ldots,x_n)$ in $\mathbb{R}^q$, let $D(X)$ be the number of distinct affine lines spanned by pairs of different points. Entries may repeat. Write $X_i^z$ for the tuple obtained by replacing $x_i$ with the same point $z$ for each choice of $i$.

The [conjecture of Kiss and Marichal, §6, first item](https://arxiv.org/pdf/2110.06807#page=15) asks for the least constant in

$$
D(X) \le K_{n,q}^* \sum_{i=1}^n D(X_i^z).
$$

For all integers $n,q\ge 2$, the sharp value is

$$
K_{n,q}^* =
\left(n-2+\min\left\lbrace \frac{2}{n},\frac{4}{\lfloor n^2/4\rfloor+2}\right\rbrace\right)^{-1}.
$$

For $D(X)>0$, the minimum average fraction is $1/(nK_{n,q}^*)$. The conjectured constant $(n-2+2/n)^{-1}$ is sharp exactly for $2\le n\le 7$. At $n=8$ the sharp constant exceeds the conjectured $4/25$ by $1/1400$.

## [Theorem 4](paper/line-count.pdf#page=4) · Complete equality classification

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

The earlier counterexample and its [Lean proof](https://github.com/aggie7375/solved-conjectures/blob/3d8a324bf03fda28b5eda27a40e60363caba65b5/solutions/kiss-marichal-number-of-lines/lean/Lines.lean) appear in aggie7375, *Eight points on two axes*, [solved-conjectures, commit 3d8a324](https://github.com/aggie7375/solved-conjectures/commit/3d8a324bf03fda28b5eda27a40e60363caba65b5), 18 December 2026. That proof counts lines by their incident point indices. The check in this repository uses axis intercepts.

This is an anonymous preprint. OpenAI Codex was used to develop the arguments, write the Lean proofs and draft the manuscript. The Lean checks establish the formal statements. They do not establish publication priority or constitute peer review.
