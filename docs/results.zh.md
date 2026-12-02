# 四阶酉随机矩阵的研究结果

**研究贡献者** · zslcz · GPT-6.2Astra · Deepseek-V4-Pro

12 月补记给出普通折叠的闭区间 Hermite 判据、整个边权平面上的 18 次判别式界，以及一般核纤维上可能改变根数的 18 次剩余因子。13 个区段是固定一般七参数后在指定硬区内的上界。全参数的符号仍待证明。[临界纤维](../papers/critical_fibres.pdf) · [方向判别式与秩二接触](../papers/edge_discriminant.pdf)

把两个四态正交测量基之间的转移概率写作 $B_{ij}=|U_{ij}|^2$，均匀表写作 $J_{ij}=1/4$。下述结果分别回答了哪些表可以排除、哪些端点能与 $J$ 作任意比例的混合，以及混合时有多少组相位实现。一般星形猜想仍然开放。

### 2005 年的问题：整个负型开区域是否都空？

答案是肯定的。对每张酉随机表，任意指定一格，总能找到经过该格的一个 $2\times2$ 子表，其四项之和至少为 1。取同一参考格时，九个子表质量减 1 正好是九个 Walsh 坐标。重标号遍历全部 16 个严格 $I_-$ 区域。这完整回答了 Bengtsson 等在定理 4 后提出的区域问题。trureturing 已有同结论的公开证明。此处给出以互补子式和伴随矩阵比较为核心的另一证明，Lean 核验直达任意参考格的结论。[原问题](https://arxiv.org/pdf/math/0402325) · [已有证明](https://github.com/the-omega-institute/trureturing/commit/eb74f0eb1df0be4abeb82aa4a595d7af416732cc) · [本仓库的英文证明](type-i-minus.md)

### 哪些端点到均匀表的整段可行？

- **二维截面有完整分类。** 对固定第一态并同时置换后三态的表，令首行后三项为 $b$、右下三阶块的非对角元为 $d$。在双随机参数域内，可实现当且仅当 $(b+3d)^2\le4d$，或同时有 $d\ge b,\ b+3d\le4/3$。两区域都凸且含 $J$。其中 $b+3d=1$ 是已有精确判定的中心方向，GeWu 也研究了这条线。[二维截面](../papers/four_state_s3_section.pdf) · [GeWu](https://magazine.gewu-lab.ai/images/features/research-b8fe66fa78f6eadc/af61f2b32653b4e9-paper.pdf)
- **五维与六维的两种整段定理。** 五维族由一次同步行列对换固定。六维族要求某两列在每一行的和等于 $1/2$。两种情形下，每个可实现端点与 $J$ 的全部混合仍可实现。另有四维的行单对换、列双对换截面，充要条件与整段实现已在 Lean 中从振幅定义证明。[单对换](../papers/four_state_transposition.pdf) · [六维截面，定理 3](../papers/plucker_walsh.pdf) · [四维混合对换的形式证明](../lean/MixedSymmetry.lean)
- **两个九维端点族。** 一族允许非对称有理端点 $B_*$ 的每个条目扰动 $10^{-5}$。另一族在 Walsh 坐标中由三个对角元和六个非对角元的界给出。两族的每一条径向线段都可实现。用 Walsh 条目的最小绝对值与最大绝对值之比，可以证明即使允许重标号，两族生成的非零方向也不相交。[非对称盒的证书](../papers/research_audit.pdf) · [Walsh 盒及其与旧盒的比较](../papers/radial_sections.pdf)

### 可行方向有多少，相位何时消失？

令 $D=WMW^\top$，其中 $W$ 是四阶 Walsh 基中与常向量正交的三列。$J$ 处的切锥恰由 $\max_{\pi\in S_3}\prod_i M_{i,\pi(i)}\ge0$ 刻画。一般方向上若六个排列乘积中有 $k$ 个为正，靠近 $J$ 的两侧分别有 $k,6-k$ 个物理根，每个对应一对共轭的去相位酉实现。因而在以 $J$ 为心的小球中，酉随机表的体积分数趋于 $31/32$。这个比例是局部密度。[切锥定理](../papers/plucker_walsh.pdf) · [相位计数，定理 1](../papers/phase_count.pdf)

沿某条显式射线，同一个 22 次不可约多项式的两个不同实根分别引起 $4\to2$ 和 $2\to0$ 的变化。后者才是真出口。块区间余量 $G$ 给出对所有双随机表成立、且可取等的径向不等式，但仍有真出口使 $G$ 逼近其在 $J$ 的值。相位稿进一步把潜在回返归约为普通双根处的导数符号，加上余四次式在整个物理闭区间上的正性。这个普适符号尚待证明。[指定射线的精确截面](../papers/radial_sections.pdf) · [块不等式与紧性](../papers/block_gap.pdf) · [径向导数的可复算表达式](fold-notation.zh.md)

四阶单表的双平面 Gram 充要判据引用公开的 [FourGram](https://github.com/the-omega-institute/trureturing/pull/34076)。[构造附录](../supplements/block_reflection.pdf)保留 A 型块表的径向证明及 Householder 反射族的实振幅分类。[文献对照](prior-art.zh.md)记录已知先例和检索范围。除已经核对的同结论外，公开稿采用研究手稿表述，发表优先权仍待同行核查。
