# Unistochastic matrices in order four and above

**Research contributors** · zslcz · GPT-6.3Astra · GPT-6.2Astra · Deepseek-V4-Pro

## Star-shapedness by order · 四阶证明与高阶反例 · 2026-12-18

**[中文论文合集](dimensional/unistochastic-zh.pdf) · [English collection](dimensional/unistochastic-en.pdf) · [Download the review package](unistochasticity-4-and-higher-2026-12-18.zip) · [Lean statements and reproduction guide](dimensional/README.md)**

In order four, every segment from a unistochastic matrix to the flat table is feasible. In every order from five on, a gap can occur. In fact there is no star centre in any of these higher orders. For multiples of nine we construct two circulant unitary matrices whose probability tables have a product with no unitary realization, even without a symmetry condition on the proposed realization.

四阶的全段结论与五阶起的反例给出了维数分界。九阶另有循环对称的构造，可推广到九的所有正整数倍。两份预印本均附中英版本。复核包包括两个 Lean 工程、精确分数数据和复算脚本。

| Preprint | 中文 | English | Lean 4.8.0 |
|---|---|---|---|
| Order four | [四阶证明](dimensional/papers/four/star4-zh.pdf) | [Order four](dimensional/papers/four/star4-en.pdf) | [Single file](lean-star/standalone/FourStateStar.lean) · [Audit](lean-star/verification.txt) |
| Orders five and above | [五阶及九阶反例](dimensional/papers/counterexamples/counterexamples-zh.pdf) | [Counterexamples](dimensional/papers/counterexamples/counterexamples-en.pdf) | [Single file](dimensional/lean/AllDimensions.lean) · [Audit](dimensional/lean/verification.txt) |

The [verification guide](dimensional/README.md) distinguishes the machine-checked theorems from further analysis and the [exact table checks](dimensional/checks/README.md). These preprints are open for independent review.

## Star-shapedness in order four · 2026-12-15

For every complex unitary matrix $U$ of order four and every real $t$ in $[0,1]$, there exists a unitary $V$ of the same order such that

$$
|V_{ij}|^2=\frac{1-t}{4}+t|U_{ij}|^2\qquad\text{for all }i,j.
$$

The [matrix theorem](lean-star/Audit.lean) uses $U^*U=I$ as its only matrix hypothesis. It covers zero entries and both endpoints. The proof combines a nearest-point argument, a simultaneous Gram realization for two pairs of columns, and three secant inequalities. It does not assume a smooth boundary.

**[Download the Lean project](lean-star-2026-12-15.zip)** · [Single-file proof](lean-star/standalone/FourStateStar.lean) · [Verification record](lean-star/verification.txt) · [中文证明导读](lean-star/Proof.zh.md) · [复核步骤](lean-star/README.md)

### Reproduce the proof

The proof passed local Lean 4.8.0 checks with Mathlib v4.8.0. From a checkout with the matching Lean toolchain, run the following commands.

```sh
cd lean-star
lake update
lake exe cache get
lake env lean --trust=0 standalone/FourStateStar.lean
```

The single file imports only Mathlib. The final axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](lean-star/Replay.lean) uses the same Lean kernel with a fresh environment. A separate DeepSeek Harness review was reported to have found the argument correct without running Lean. Independent reproduction and peer review are welcome.

The [Chinese manuscript, v2](papers/four_state_secants_v2.pdf) ([TeX](papers/four_state_secants_v2.tex)) predates the formalization. The [proof guide](lean-star/Proof.zh.md) explains where the Lean argument uses different steps, including the normal construction and the tangent case.

## Earlier research

The dated notes below describe the results available at each stage.

### Discriminants of critical folds · 2026-12-02

The angular discriminant has total degree at most **18** in the two free edge weights at fixed row masses and reciprocal kernel. The bound is attained. For generic fixed data it factors as $C_3^2 R$ on this plane, with $\deg R\le12$. On a generic kernel fibre the previously reduced discriminant factors as $C_6^2 R_{18}$. The square records secondary rank-two Gram completions. At an ordinary physical contact of this type the two real solutions persist. In the specified hard sector, at most **13 positive intervals per generic fibre** need a representative. A third Hermite minor distinguishes loss of the last pair of roots at a simple interior crossing. This approach left the uniform sign question unresolved. [December research note (PDF)](papers/edge_discriminant.pdf) · [Proofs in Chinese](fold-sign/tangent-kernels.zh.md#edge-discriminant) · [Exact algebraic checks](fold-sign/edge_discriminant.py)

### Critical folds and the star-shapedness conjecture · 2026-12-01

The earlier Theorem 5 reduces the full conjecture to a radial sign at an ordinary double root. The new supplement detects physical residual roots, including endpoints, using two order-four Hermite signatures. A dimension argument shows that any global counterexample has a witness on the nonreal reciprocal-kernel chart. On the entire chart, fixing seven parameters leaves a univariate decision problem. In the specified sign sector an unweighted order-five criterion suffices, with at most 37 algebraic candidates per fibre, or at most 19 positive intervals to check. The December 15 proof bypasses this seven-parameter test. [Chinese summary and proofs](fold-sign/RESULTS.zh.md) · [Research note (PDF)](papers/critical_fibres.pdf) · [2025–2026 literature check](docs/literature-2026-12-01.zh.md)

**[An alternative proof excluding all sixteen open Type I− sectors](docs/type-i-minus.md)** answers the region question asked by Bengtsson, Ericsson, Kuś, Tadej and Życzkowski after Theorem 4 in 2005. Every cell of a four-state unistochastic table belongs to a two-by-two subtable of mass at least one. This version uses complementary minors and adjugates. The same exclusion has a public Lean proof in trureturing. [Original question](https://arxiv.org/pdf/math/0402325) · [Earlier public proof](https://github.com/the-omega-institute/trureturing/commit/eb74f0eb1df0be4abeb82aa4a595d7af416732cc) · [Our Lean theorem](lean/WalshUnitary.lean)

**[中文成果概要](docs/results.zh.md)** · [Comparison with public literature](docs/prior-art.zh.md)

### Other results

Let $J_{ij}=1/4$ and $B_{ij}=|U_{ij}|^2$ for a unitary $U$. The broader star-shapedness conjecture asks whether $J+t(B-J)$ is unistochastic at every radius $0\le t\le1$. The earlier manuscripts establish the following restricted results.

| Question | Manuscripts, proofs and data |
| --- | --- |
| Which structured endpoints can be mixed all the way to $J$? | An [exact two-parameter classification](papers/four_state_s3_section.pdf), the [five-dimensional single-transposition theorem](papers/four_state_transposition.pdf), and a [six-dimensional fixed-column-sum theorem](papers/plucker_walsh.pdf). The known central measurement ray is one line of the two-parameter plane. [GeWu](https://magazine.gewu-lab.ai/images/features/research-b8fe66fa78f6eadc/af61f2b32653b4e9-paper.pdf) |
| Which results hold in nine dimensions? | A [certified box of asymmetric endpoints](papers/research_audit.pdf), a [Walsh-coordinate box and tangent cone](papers/plucker_walsh.pdf), and a [proof that the boxes cover disjoint nonzero directions](papers/radial_sections.pdf). |
| How does the number of feasible phases change with the radius? | A [sharp radial inequality for block intervals](papers/block_gap.pdf), [exact cutoffs on specified rays](papers/radial_sections.pdf), and [generic phase counts, local densities and a double-root criterion](papers/phase_count.pdf). The [formula sheet](docs/fold-notation.zh.md) gives the signed slope ratio at an ordinary fold. |

The [construction supplement](supplements/block_reflection.pdf) treats five-dimensional type-A block tables and classifies real lifts along a Householder family. The radial papers use the published single-table [FourGram criterion](https://github.com/the-omega-institute/trureturing/pull/34076).

### Reproduce the checks

The TeX sources sit beside their PDFs. The [research record](README.txt) maps the manuscripts to their programs and theorems. The original code used Python 3.11, NumPy 1.26.4 and SymPy 1.14.0. From the repository root, install the [pinned requirements](python/requirements.txt) in your Python environment, then run the checks of interest.

~~~sh
python -B checks/verify_fold_notation.py
python -B python/verify_phase_count.py
python -B python/certify_open_set.py
python -B fold-sign/check_release.py
~~~

For the full historical Python suite use **python -B verify.py**. For Lean, run the following from the **lean** directory with the pinned Lean 4.8.0 and mathlib v4.8.0 toolchain.

~~~sh
lake update
lake exe cache get
lake build
lake env lean ../checks/FoldNotation.lean
lake env lean ../fold-sign/GeneralDirection.lean
~~~

The earlier [Lean project](lean/) checks specific claims, including the forbidden-sector theorem, the mixed-symmetry theorem and algebraic steps in the phase count. The analytic branch argument, genericity reduction and global equivalence in the last manuscript have paper proofs. This edition lists BlockGap and PhaseCount explicitly in the Lake build configuration. The historical [verification logs](logs/) and [checksums for the research files](SHA256SUMS.txt) accompany the manuscripts. [RELEASE-SHA256.txt](RELEASE-SHA256.txt) also covers the material prepared for this edition.
