# Four-state unistochastic matrices

**Research contributors** · zslcz · GPT-6.2Astra · Deepseek-V4-Pro

### Discriminants of critical folds · 2026-12-02

The angular discriminant has total degree at most **18** in the two free edge weights at fixed row masses and reciprocal kernel. The bound is attained. For generic fixed data it factors as $C_3^2 R$ on this plane, with $\deg R\le12$. On a generic kernel fibre the previously reduced discriminant factors as $C_6^2 R_{18}$. The square records secondary rank-two Gram completions. At an ordinary physical contact of this type the two real solutions persist. In the specified hard sector, at most **13 positive intervals per generic fibre** need a representative. A third Hermite minor distinguishes loss of the last pair of roots at a simple interior crossing. The sign over all base parameters and the general star-shapedness conjecture remain open. [December research note (PDF)](papers/edge_discriminant.pdf) · [Proofs in Chinese](fold-sign/tangent-kernels.zh.md#edge-discriminant) · [Exact algebraic checks](fold-sign/edge_discriminant.py)

### Critical folds and the star-shapedness conjecture · 2026-12-01

The earlier Theorem 5 reduces the full conjecture to a radial sign at an ordinary double root. The new supplement detects physical residual roots, including endpoints, using two order-four Hermite signatures. A dimension argument shows that any global counterexample has a witness on the nonreal reciprocal-kernel chart. On the entire chart, fixing seven parameters leaves a univariate decision problem. In the specified sign sector an unweighted order-five criterion suffices, with at most 37 algebraic candidates per fibre, or at most 19 positive intervals to check. The uniform seven-parameter assertion and the full conjecture remain open. [Chinese summary and proofs](fold-sign/RESULTS.zh.md) · [Research note (PDF)](papers/critical_fibres.pdf) · [2025–2026 literature check](docs/literature-2026-12-01.zh.md)

**[An alternative proof excluding all sixteen open Type I− sectors](docs/type-i-minus.md)** answers the region question asked by Bengtsson, Ericsson, Kuś, Tadej and Życzkowski after Theorem 4 in 2005. Every cell of a four-state unistochastic table belongs to a two-by-two subtable of mass at least one. This version uses complementary minors and adjugates. The same exclusion has a public Lean proof in trureturing. [Original question](https://arxiv.org/pdf/math/0402325) · [Earlier public proof](https://github.com/the-omega-institute/trureturing/commit/eb74f0eb1df0be4abeb82aa4a595d7af416732cc) · [Our Lean theorem](lean/WalshUnitary.lean)

**[中文成果概要](docs/results.zh.md)** · [Comparison with public literature](docs/prior-art.zh.md)

### Other results

Let $J_{ij}=1/4$ and $B_{ij}=|U_{ij}|^2$ for a unitary $U$. The broader star-shapedness conjecture asks whether $J+t(B-J)$ is unistochastic at every radius $0\le t\le1$. These manuscripts prove the following restricted results. The general conjecture remains open.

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

The Lean project checks specific claims, including the forbidden-sector theorem, the mixed-symmetry theorem and algebraic steps in the phase count. The analytic branch argument, genericity reduction and global equivalence in the last manuscript have paper proofs. This edition lists BlockGap and PhaseCount explicitly in the Lake build configuration. The historical [verification logs](logs/) and [checksums for the research files](SHA256SUMS.txt) accompany the manuscripts. [RELEASE-SHA256.txt](RELEASE-SHA256.txt) also covers the material prepared for this edition.
