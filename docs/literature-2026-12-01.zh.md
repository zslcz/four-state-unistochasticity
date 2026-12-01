# 定理 5、Hermite 判据与径向回返的文献核对

检索日期为 2026 年 12 月 1 日。比较对象是四阶酉随机矩阵关于平坦矩阵的星形性、普通内点双根处的径向回返，以及物理余根与 Hermite 主子式的联系。上一版已公开原始定理 5 和一般射线上的加权迹型。本次在其基础上检索下列具体组合，并将新推论列为本项目的贡献。[上次公开提交](https://github.com/zslcz/four-state-unistochasticity/commit/8f784facc3f297c2cda03bc718e599225c62063b) · [逐项定理与范围](../fold-sign/RESULTS.zh.md)

## 2025–2026 年 arXiv 探索

以下计数来自直接读取 arXiv Atom API 的 `totalResults` 与各条记录。各式外层与 `submittedDate:[202501010000 TO 202612012359]` 取交，按首次提交时间筛选；12 月 1 日仅覆盖检索时已进入索引的记录。`all:` 是 arXiv 的元数据检索字段。本次还核读相关全文并使用网页全文索引交叉检索。[arXiv 官方 API 说明](https://info.arxiv.org/help/api/user-manual.html)

| 检索式 | 命中 | 稿件比对 |
| --- | ---: | --- |
| `all:unistochastic` | 3 | 下列 A、B、C |
| `all:orthostochastic OR all:unistochasticity OR all:"uni-stochastic"` | 5 | A、B、C，另有两篇正交矩阵或机器学习的论文 |
| `(all:"Birkhoff polytope" OR all:bistochastic OR all:"doubly stochastic") AND (all:"star-shaped" OR all:starshaped OR all:"star shaped" OR all:"star-convex")` | 0 | 以多面体、双随机及星形的异拼组合检索 |
| `(all:bistochastic OR all:"Birkhoff polytope" OR all:unistochastic OR all:"unitary moduli") AND (all:"Hermite matrix" OR all:"Hermite form" OR all:"radial derivative" OR all:"phase sextic")` | 0 | 以迹型、径向导数及相位六次式检索 |
| `(all:unistochastic OR all:unistochasticity) AND (all:Hermite OR all:sextic OR all:resultant OR all:"phase count")` | 1 | A，再核对研究对象及全文 |

- A 研究有随机相位扰动的量子 baker 映射及其混合时间。B 研究 Haar 积分推前到酉随机矩阵后的相干态核。C 研究 Born 表示及随机过程的酉随机表示。三篇使用相关概率结构，本次未在其中定位到四阶径向回返、普通双根导数或本稿的主子式归约。[A，arXiv:2609.32067](https://arxiv.org/abs/2609.32067) · [B，arXiv:2609.24483](https://arxiv.org/abs/2609.24483) · [C，arXiv:2608.04354](https://arxiv.org/abs/2608.04354)
- 另两篇分别研究正交群上条目四范数的局部极大，以及由广义正交随机矩阵参数化的模型连接层。[arXiv:2607.12431](https://arxiv.org/abs/2607.12431) · [arXiv:2604.02309](https://arxiv.org/abs/2604.02309)

## 最接近的公开工作

| 来源 | 对象及已定位结果 | 和本稿的关系 |
| --- | --- | --- |
| Bebiano、Nakazato，2025 年 1 月，DMUC 25-03 | 四阶模方映射临界点的雅可比判据，给定双随机表的成员判定算法 | 对象最接近。核对原文的主结论与算法后，未见将从 $J$ 出发的回返归约为 $q>0$ 时的径向导数符号，亦未见倒数核硬区的 $D_5$ 蕴含。[作者预印本](https://www.mat.uc.pt/preprints/ps/p2503.pdf) |
| Rajchel、Gąsiorowski、Życzkowski，2018；Rajchel-Mieldzioć 等，2021/2022 | 四阶星形猜想、置换方向；手链矩阵及四阶循环酉随机截面 | 提供问题出处和已知结构族。2005 年的 $I_-$ 区域问题另有来源与解答。[星形猜想](https://arxiv.org/abs/1804.10715) · [手链及循环类](https://arxiv.org/abs/2101.11288) · [2005 年论文](https://arxiv.org/abs/math/0402325) |
| *Numerical evidence for the almost Hadamard conjecture*，2026 年 11 月，Hexagon | 讨论几乎 Hadamard 猜想，列出酉随机星形猜想及相关已知特例 | 涉及同一猜想。该站记录为 `hexagon:2611.00632v1`；相同数字的 arXiv 条目属于 Hopf 超代数论文。[Hexagon 原稿](https://hexagonmath.org/2611.00632v1) · [arXiv 同号条目](https://arxiv.org/abs/2611.00632) |
| FourGram，公开 Lean 工程 | 用两块平面 Gram 矩阵判定单表，包括边界 | 本项目引用该判据。径向导数、余根的闭区间计数与硬区参数消元是另行证明的步骤。[FourGram](https://github.com/the-omega-institute/trureturing/pull/34076) |
| Hermite–Sylvester 与加权 Hermite 定理 | 迹型计数实根，签名给出权重符号和 | 作为经典引理引用。本文应用于扣除已标记双根后的余四次式及其物理权重。[Nathanson](https://arxiv.org/abs/1911.01745) · [Ayyildiz Akoglu、Szanto](https://arxiv.org/abs/2110.10313) |

截至本次检索，未发现独立公开稿同时给出定理 5 的径向导数归约、硬区的实根与物理根存在性等价，以及由此导出的五阶主子式判据。贡献可表述为“我们给出这组针对四阶星形问题的归约和精确证书”。元数据未收录的正文、异名工作、未公开稿件和检索日后的论文均超出本记录；这次检索不能确立绝对优先权。
