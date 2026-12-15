# 四阶酉随机矩阵关于平坦矩阵的星形性

2026 年 12 月 15 日 · Lean 4.8.0 · Mathlib v4.8.0 · 本地审阅版

令 $J_{ij}=1/4$，$B(U)_{ij}=|U_{ij}|^2$。此工程证明

$$
\forall U\in U(4),\quad\forall t\in[0,1],\quad
\exists V\in U(4),\quad B(V)=(1-t)J+tB(U).
$$

结论包含有零元的矩阵及 $t=0,1$，也不要求选出的 $V$ 随 $t$ 连续。证明使用经典逻辑，给出逐点存在性。工程没有提供计算 $V$ 的数值算法。

## 从陈述开始审阅

1. [Audit.lean](Audit.lean) 的 `star_matrix_four` 只用 Mathlib 的矩阵、共轭转置、单位矩阵、实闭区间和复数范数来陈述。输入 $U^*U=I$，输出 $V^*V=VV^*=I$ 和逐项模平方等式。
2. [Star4.lean](Star4.lean) 的 `four_by_four_star` 展开列正交和 `Complex.normSq`。这两份陈述共用同一条主证明。
3. [Basic.lean](Star4/Basic.lean) 的 `target_iff` 核对逐项陈述与集合星形性等价。[Final.lean](Star4/Final.lean) 是结尾的反证，包含 `Oriented.impossible`、`unistochastic_star` 和 `feasible_star`。
4. [证明导读](Proof.zh.md) 按数学顺序列出实现引理、最近点、全边界不等式、端点包含、割线与最后的符号矛盾。这里也标出了与十二页稿的区别。

## 最短复核方法

[单文件源码](standalone/FourStateStar.lean) 只导入 Mathlib。已有匹配的 Mathlib 工程时，可在该工程根目录用 `lake env lean --trust=0` 加上该文件的路径。无需预先构建本项目的任何模块。

从解压的工程根目录开始，使用 Lean 4.8.0 的 Lake 获取固定版本依赖后，可直接检查单文件。

```sh
lake update
lake exe cache get
lake env lean --trust=0 standalone/FourStateStar.lean
```

也可以按模块构建，另外检查矩阵陈述和内核重放。

```sh
lake build Star4
lake env lean -o .lake/build/lib/Audit.olean Audit.lean
lake env lean --run Replay.lean
lake env lean Trace.lean
```

上述命令分行运行，任一步失败就应先查看报错。首次获取依赖一般需要网络。单文件和模块版是两种检查入口，请分别运行，避免在同一 Lean 环境重复声明。

## 怎么看结果

- `#check` 打出完整类型。`#print axioms` 对三个入口给出的集合均为 `propext`、`Classical.choice`、`Quot.sound`。不应出现 `sorryAx`、自定义公理或编译器求值公理。
- [Replay.lean](Replay.lean) 使用 Lean 自带的 `Environment.replay`。它读取本地编译产物中的声明，只导入外部依赖，在信任级别 0 的环境中重新加入本项目所有安全、非 partial 的声明，拒绝本地安全公理并检查三个目标在重放后都存在。
- [Trace.lean](Trace.lean) 从 `star_matrix_four` 的类型与证明项追踪本地依赖。[路径输出](dependencies.txt) 中 `Witness.inclusion` 没有作为单独引理被引用。包含关系已在 `Sym.orient` 里构造为 `Ordered.last`，`Witness.inclusion` 只是取出该字段的推论。推导三个弱不等式时，主证明直接使用 `Sym.from_order`。
- [本次复核记录](verification.txt) 给出实际运行环境、输出与核对范围。这里使用同一套 Lean 内核和预编译 Mathlib。独立团队复现、论文同行评审与优先权核查均不在本次检查内。
- [flatten.py](flatten.py) 可用 Python 3 从模块重新生成合并稿。它只调整导入、文件顺序和作用域。平时修改模块源码，重新合并后需再运行 Lean。
- [SHA256SUMS](SHA256SUMS) 覆盖本包中除校验表自身之外的文件。压缩包不带机器路径、缓存或编译产物。
