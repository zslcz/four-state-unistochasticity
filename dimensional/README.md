# Star-shapedness by order · 酉随机矩阵的星形性

**[中文合集 · 27 页](unistochastic-zh.pdf) ｜ [English collection · 26 pages](unistochastic-en.pdf)**

zslcz · 18 December 2026 · Preprints for review · 供独立审阅的预印本

| 内容 | 中文 | English | 形式化证明 · Lean |
|---|---|---|---|
| 四阶 · Order four | [论文](papers/four/star4-zh.pdf) · [源码](papers/four/star4-zh.tex) | [Paper](papers/four/star4-en.pdf) · [TeX](papers/four/star4-en.tex) | [FourStateStar.lean](../lean-star/standalone/FourStateStar.lean) · [Log](../lean-star/verification.txt) |
| 五阶起与九阶循环构造 · Higher orders | [论文](papers/counterexamples/counterexamples-zh.pdf) · [源码](papers/counterexamples/counterexamples-zh.tex) | [Paper](papers/counterexamples/counterexamples-en.pdf) · [TeX](papers/counterexamples/counterexamples-en.tex) | [AllDimensions.lean](lean/AllDimensions.lean) · [Log](lean/verification.txt) |

## 结论与量词

给定一个复酉矩阵 $U$，把每个元素的模长平方记为概率表 $B$。均匀表 $J_n$ 的每个元素为 $1/n$。四阶论文用 $t$ 表示 $B$ 的权重，反例论文用 $\lambda=1-t$ 表示 $J_n$ 的权重。两篇论文各自从第 1 页编号。

- 四阶的整条线段都能实现，含两个端点及有零元的表。
- 每个 $n\ge5$ 都存在 $B$ 和 $0<\lambda<1$，使 $(1-\lambda)B+\lambda J_n$ 没有任何同阶酉实现。对 $n\ge3$，任何星心必为均匀表。因此五阶起没有星心。
- 每个 $n\ge5$ 都存在两张酉随机表，其乘积不再酉随机。对 $n=9m$，两个因子还可分别具有循环酉实现。排除乘积的所有实现时没有加循环限制。这里没有证明九是循环反例的最小阶数。
- 反例论文的第 4 节处理五个指标，第 5、6 节处理九循环，第 7 节处理星心与乘积。第 8、9 节是后续解析推论及解释。

## Statements and scope

For $B_{ij}=|U_{ij}|^2$ and $J_{ij}=1/n$, the first paper uses the weight $t$ on $B$. The second uses $\lambda=1-t$ on $J$. Each paper retains its original numbering. The common block estimate controls the extra channels of every possible unitary lift. The proofs quantify over all indicated dimensions and do not depend on sampling.

| Lean declaration | Statement checked |
|---|---|
| `star_matrix_four` | The entire segment is feasible in order four, including both endpoints. |
| `Gap.high_family`, `Gap.failure_ge_five` | The explicit Cayley construction under the stated scale bounds, and existence of a gap for each $n\ge5$. |
| `Gap.order_five`, `Gap.example5` | Order five, including the exact parameters $h=10^{-12}$, $\lambda=5\cdot 10^{-36}$. |
| `Gap.nineFamily`, `Gap.circular_multiples` | For every $n=9m$, $m>0$, two circulant unitary lifts give a product of tables with no unitary lift of any symmetry. |
| `Gap.example9` | The cyclic obstruction at $n=9$ and $\lambda=9\cdot 10^{-60}$. |
| `Gap.unique_center`, `Gap.no_center_ge_five` | A centre must be flat for $n\ge3$. No centre exists for any $n\ge5$. |
| `Gap.product_ge_five` | Multiplication fails to preserve unistochasticity in every order $n\ge5$. |

The files contain proofs over real and complex numbers. The exact values of the mixing weights appear in the two example theorems. The JSON bytes are checked by separate programs. In particular the Lean proof does not assume the output of a script. No claim of minimal cyclic order or publication priority is made.

**Scope.** The four-state audit covers the principal star theorem. The new audit covers the declarations listed above. Low-order background, further geometry in the four-state paper, the final cyclic first-row observation in Section 7, the analytic corollaries and algebraic discussion in Sections 8–9, and numerical table serialization lie outside these Lean claims. Section 8 treats return for sufficiently small parameters, without identifying the first return of the two data files. Formal checking of the stated theorems and external peer review are separate processes.

**验证范围。** 四阶验证覆盖星形主定理，高阶验证覆盖上表所列命题。一至三阶背景、四阶稿的其他几何推论、反例稿第 7 节末的循环首行构造、第 8、9 节关于重新可行、经典操作及代数问题的讨论、JSON 序列化均不计入这些 Lean 定理。原始算例另有精确脚本。未声称已通过外部同行评审。

## Reproduce · 复核

Start in this directory, `dimensional/`. Keep the sibling directory `lean-star/` next to it. 使用解压后的两个同级目录，从本目录运行以下命令。

1. `python -B -X utf8 verify.py` checks the two SHA-256 manifests and the recorded axiom lists using the standard library. 此命令只读文件和已保存日志。
2. `python -B -X utf8 verify.py --tables` also recomputes both exact examples in temporary copies and compares the data. Tested with Python 3.11 and SymPy 1.14.0. 数据与第二种复算方法见 [Exact tables · 精确数表](checks/README.md)。
3. Both Lean projects use Lean 4.8.0 and Mathlib v4.8.0. From a checkout or an extracted archive, install the matching toolchain and run the following commands with Lake available. The first dependency download requires network access. 本地复验采用相同版本的缓存依赖。两个单文件仅导入 Mathlib，彼此无依赖。

```sh
cd ../lean-star
lake update
lake exe cache get
lake env lean -j3 --trust=0 standalone/FourStateStar.lean
cd ../dimensional/lean
lake update
lake exe cache get
lake env lean -j3 --trust=0 AllDimensions.lean
```

With dependencies installed, run `python -B -X utf8 verify.py --lean --tables` from `dimensional/` to repeat both Lean checks and the exact calculations. A successful audit prints only `propext`, `Classical.choice` and `Quot.sound` in each public axiom list. See [the four-state proof guide](../lean-star/Proof.zh.md) and the public statement checks at the end of the new source. The initial “Try this” line in the high-order log is a tactic suggestion.

### Parameters used by the formal proof · 形式化采用的参数

For each construction, $0<h\le u^2$, $\lambda=nh^2u^2$. Each row imposes both bounds simultaneously. These sufficient bounds replace the estimates in earlier exploratory notes and need not be optimal.

| Family | $u$ | $n^2u$ | Data |
|---|---|---|---|
| $n\ge5$ | $0<u\le10^{-6}$ | $\le1/20000$ | [Order five](checks/five/example5.json) |
| $9\mid n$, $n>0$ | $0<u\le10^{-8}$ | $\le1/200000$ | [Order nine](checks/nine/example9.json) |

Both examples use $h=u^2$. Read the fractions exactly. Ordinary double precision rounds $1-\lambda$ to one. 两例的混合权重都极小，不能用普通浮点运算判定。

### Typesetting · 排版

Run XeLaTeX twice on each TeX file from its own directory with CTeX, Fandol and newtx installed. The four-state manuscripts keep the supplied vector figure. The two reading editions can be assembled with `python assemble.py` using ReportLab 4.4.9, pypdf 6.21.4 and CJK TrueType fonts. Set `CJK_REGULAR` and `CJK_BOLD` for fonts outside Windows. Regeneration may change byte hashes, so use a separate copy for typesetting. 合集增加可点击目录并保留各篇的独立页码。重新排版会改变文件哈希，宜在副本中进行。

**Project contributors · 项目贡献者**  zslcz · GPT-6.3Astra · GPT-6.2Astra · Deepseek-V4-Pro. AI systems assisted exploration, drafting and verification. 署名与人工智能辅助说明见论文。
