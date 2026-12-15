# 从假想缺口到一对矛盾不等式

[矩阵版定理](Audit.lean) · [主证明的最后一页](Star4/Final.lean) · [运行方法](README.md)

建议先读 `Star4.Oriented.impossible`。它的输入包含接触表、残差、形状坐标和一个不可行区间。往前追 [oriented_failure](Star4/Orient.lean) 就能检查这些条件如何从原命题的否定得到。往后追 [finish](Star4/Terminal.lean) 可以看到最终用到的每一个严格号。

## 四处几何归约

| 原稿中的审阅点 | Lean 位置 | 检查内容 |
| --- | --- | --- |
| 两列到两组 Gram | [Realization](Star4/Realization.lean) 的 `realization`，以及 [Bridge](Star4/Bridge.lean) 的 `realization_scaled` | 必要性与充分性。两组数据由同一个酉矩阵实现，配对收缩也保留这个等价 |
| 朝向中心的外法向 | [Normal](Star4/Normal.lean) 的 `gap_contact` 和 [Frobenius](Star4/Frobenius.lean) 的 `Contact.excludes` | 直接从全局距离比较取得残差及严格方向，允许最近点不唯一、边界不光滑 |
| 式 (7) 的整个边界 | [Cut](Star4/Cut.lean) 的 `Body.propagate`、`Cut.with_anchor`，以及 [Witness](Star4/Witness.lean) 的 `Witness.boundary` | 对完整域的每个边界点证明 $0\le F<G$，配对方向统一 |
| $Y_1\subseteq X_1$ | [Separation](Star4/Separation.lean) 的 `orient`、`separation` 和 [Witness](Star4/Witness.lean) 的 `Witness.inclusion` | 同一方向下，先证 $a<u<1$ 的包含，再用闭性得到 $u=1$。终步另用更强的行列式符号结论 |

## 1. 最近点不需要光滑性

若星形性失败，[Density](Star4/Density.lean) 利用不可行集的开性，在酉矩阵上逐个消去零元，保留一条有缺口的射线。于是可取严格正的可实现表 $A$ 及不可实现的 $A_a=J+a(A-J)$。这一步从任意反例出发。

写 $A_t=J+t(A-J)$。在紧集 $[a,1]\times\mathcal U_4$ 上最小化

$$
\|A_t-B\|_F^2+c\,t .
$$

$c>0$ 选得小于 $A_a$ 到可实现集的距离平方，同时足够小以保证最近表各项严格正。与 $(1,A)$ 比较得最优点 $t>a$。固定 $B$，向左比较 $t$ 与 $t-h$，得到 $\langle R,A-J\rangle<0$，其中 $R=A_t-B$。于是

$$
\eta=\langle R,J-B\rangle=\|R\|_F^2-t\langle R,A-J\rangle>0.
$$

固定 $t$ 则 $B$ 是全局最近表。若 $\langle R,D\rangle>0$，直接展开距离平方就知所有充分小的 $h>0$ 都使 $B+hD$ 不可实现。这个结论针对整张表的所有酉实现。

[Pair](Star4/Pair.lean) 中，三种把两对列分别向均值移动的方向之和为 $2(J-B)$。至少一种方向与 $R$ 的内积 $\gamma$ 为正。重排列后，存在 $a_0<1$，对每个 $a_0<u<1$，将两对列差分别乘以 $u$ 得到的表都不可实现。这里 $a_0$ 与原射线参数 $a$ 扮演不同角色。

## 2. 同一个酉实现

用从 1 开始的下标，取 $w_i=B_{i1}+B_{i2}$，$\Delta_i=B_{i1}-B_{i2}$，$\Delta'_i=B_{i3}-B_{i4}$。对 $j=2,3,4$ 记

$$
d_{j-1}=w_1+w_j-1,\qquad f_{j-1}=\Delta_1+\Delta_j,\qquad
g_{j-1}=\Delta'_1+\Delta'_j.
$$

固定 $z=(x,y)$，令 $z_3=1-x-y$。$A_+(z)$ 对角元为 $z_i+d_i^2$，非对角元为 $d_i d_j+d_k$，其中 $i,j,k$ 两两不同。以 $-d$ 替换 $d$ 得到 $A_-(z)$。两个行列式相等。令

$$
X_u(z)=A_+(z)-u^2ff^\top,\qquad
Y_u(z)=A_-(z)-u^2gg^\top .
$$

[Shape](Star4/Shape.lean) 和 [Born](Star4/Born.lean) 给出必要性。充分性最容易遗漏两列之间的相容性。[Planar](Star4/Planar.lean) 先从半正定奇异矩阵恢复平面 Gram 数据。[Realization](Star4/Realization.lean) 先实现前两列并补全为酉矩阵，再用互补列的 Gram 恒等式、[Align](Star4/Align.lean) 的等距对齐与 [Spin](Star4/Spin.lean) 的酉变换，仅调整后两列，使列差和逐项概率都符合目标。结论是收缩表可实现当且仅当存在同一个 $z$ 使 $X_u,Y_u$ 同时半正定且奇异。

## 3. 全边界与端点包含

选取 $u=1$ 的共同实现，把相应形状平移到原点。记 $\Omega$ 为未扣除秩一项的共同半正定域。以下用 $\mathcal X_u,\mathcal Y_u$ 表示 $X_u,Y_u$ 的半正定域。令 $P=\det A_\pm$，$F=f^\top\operatorname{adj}(A_+)f$，$G=g^\top\operatorname{adj}(A_-)g$，则残余行列式分别为 $P-u^2F,P-u^2G$。

对 $a_0<u<1$，[Pencil](Star4/Pencil.lean) 建立相应的正定性和内部判据。$K_u=\mathcal X_u\cap\mathcal Y_u$ 是原点在内部的紧凸集。若 $F-G$ 在 $\partial K_u$ 为零，则两块同时奇异，违反不可行性。由 [Body](Star4/Body.lean) 的边界连通性可取统一符号。

关键是把符号推出去。任意过原点的直线上，差为 $Q(t)=t(\ell+ht)$。若两端 $t_-<0<t_+$ 都有 $Q<0$，则 $\ell+ht_->0>\ell+ht_+$，故 $h<0$，而且两端向外都保持 $Q<0$。由此可在整个 $K_u$ 内部的补集控制符号。取 $\partial\Omega$ 上一个固定点可使各个 $u$ 选择同一边。必要时交换列对。由伴随矩阵的半正定性得

$$
0\le F<G\quad\text{于 }\partial\Omega .
$$

同一符号还迫使 $\mathcal Y_u\subseteq\mathcal X_u$。若某点属于前者而落在后者外，沿其射线到达 $\partial K_u$ 时仍在 $\mathcal Y_u$ 内部，且 $F<G$ 又使它在 $\mathcal X_u$ 内部，矛盾。固定 $\mathcal Y_1$ 的任意一点，令 $u\uparrow1$，由半正定闭性得到 $\mathcal Y_1\subseteq\mathcal X_1$。

## 4. 三条割线与同号条件

将 $A=A_+(0)$、$M=A_-(0)$ 理解为平移后的值。二者正定，存在 $r,v$ 使
$Ar=f,\ Mv=g,\ r^\top Ar=v^\top Mv=1$。[Kernel](Star4/Kernel.lean) 还给出
$\operatorname{adj}(A-ff^\top)=\det(A)\,rr^\top$ 和另一侧的对应式。

全边界结论保证 $g^\top\operatorname{adj}(A_-)g>0$。[Arc](Star4/Arc.lean)、[ArcSign](Star4/ArcSign.lean)、[Product](Star4/Product.lean) 利用边界上的弧、三次循环和质量界排除 $d_1d_2d_3\le0$。[Orient](Star4/Orient.lean) 再用行置换和两组列的方向选择得到三个正的 $d_i$，同时保留前面的严格顺序。

[Secant](Star4/Secant.lean) 固定一个对角元 $E=M_{ii}$，另两个对角元按 $+t,-t$ 移动。在两端都使用余子式恒等式。选定的伴随矩阵乘 $g$ 的一个分量在完整边界上连续、非零，因而两端同号。端点关系由 `Sym.endpoint` 和 `GeometryAudit.secant_on_boundary` 给出，毋须假设两端核向量的朝向。对任一循环排列 $(i,j,k)$，记 $a=d_i,b=d_j,c=d_k$，得到

$$
(b+c)^2<E<(1-a)^2,
$$
$$
(E-(b-c)^2)((1+a)^2-E)(v_j-v_k)^2
<
(E-(b+c)^2)((1-a)^2-E)(v_j+v_k)^2 .
$$

此式对 $v$ 乘上任意非零实数仍成立。

## 5. 用显式变形求导

[Jet](Star4/Jet.lean) 对变化的正定块 $A(\tau)$ 取列差倍率

$$
u(\tau)=\sqrt{\frac{\det A(\tau)}
 {f^\top\operatorname{adj}(A(\tau))f}} .
$$

分母在零点等于正的 $\det A(0)$。这个选择精确保持秩下降，半正定性在零点附近也有证明。对另一块独立取倍率，再由 [Variation](Star4/Variation.lean) 和 [Balance](Star4/Balance.lean) 把两者放回**同一张表**。这样可以直接对最近点距离求导，无须选取随参数光滑变化的酉实现。

记 $\beta$ 为法向与第一对列平均方向的内积，$\gamma$ 为法向与两对同步平均方向的内积。写
$\ell_r(n)=r_1^2 n_1+r_2^2 n_2-r_3^2(n_1+n_2)$。
形状变分给出 $\beta\ell_r=(\beta-\gamma)\ell_v$。

[Model](Star4/Model.lean) 利用整个不可行区间，证明对任意形状位移 $w$ 都有
$$
\det X_1(w)\le\det Y_1(w)\ \Longrightarrow\ 0\le\det X_1(w).
$$
理由是前件等价于 $F(w)\ge G(w)$，而第 3 节的严格顺序已覆盖每个 $K_u$ 内部的补集。由此 $w$ 落在各 $K_u$ 内部，取极限即可。[Gradient](Star4/Gradient.lean) 从这个结论、三条割线和表项严格正推出 $\beta>0$。置 $\alpha=(\beta-\gamma)/\beta<1$。

再沿形状直线 $w=tn$ 展开两行列式之差
$$
\det Y_1(tn)-\det X_1(tn)=t(D(n)-tH(n)).
$$
完整域边界在直线的两端给出负号，故非零方向有 $H(n)>0$。在 $D(n)\ne0$ 时，代入第二个交点 $t=D(n)/H(n)$，公共行列式非负。清去正因子得到连续的方向不等式。[Direction](Star4/Direction.lean) 证明存在一个 $D$ 非零的方向，再沿它逼近每个 $D=0$ 的方向。由 $(0,1),(1,0),(1,-1)$ 三个方向得到
$$
(X_1)_{ii}\le\alpha(Y_1)_{ii}.
$$
如果 $\alpha\le0$，则 $X_1$ 的三个对角元全为零，由半正定性与伴随矩阵公式可得 $r=0$，违反归一化。因此 $0<\alpha<1$。

## 6. 最后一个矛盾

令 $s=\sqrt{\alpha}\,v$，形状变分给出 $r_i^2-s_i^2=\mu$ 与 $i$ 无关。写
$$
L=\sum_{\rm cyc} d_i(r_jr_k+s_js_k).
$$
[Normalize](Star4/Normalize.lean) 利用两次归一化得到
$1-\alpha=\mu+2L+(d\cdot r)^2-(d\cdot s)^2$。
[Compare](Star4/Compare.lean) 把径向变分化简为
$$
\boxed{\beta(\mu+L)=\eta>0.}
$$

另一方面，令 $y_i=(1+d_i^2-M_{ii})/(2d_i)$ 和 $p_i=r_jr_k+s_js_k+y_i\mu$。[Terminal](Star4/Terminal.lean) 中的 `index_sign` 将每条严格割线不等式与对应坐标的弱不等式合并，给出
$$
r_jr_k\ge0\ \Longrightarrow\ \mu<0,\qquad
\mu<0\ \Longrightarrow\ p_i\le0 .
$$
三个实数中必有一对乘积非负。因此 $\mu<0$ 且每个 $p_i\le0$。又因 $\operatorname{tr}M=1+\|d\|^2$，有 $\sum_i d_i y_i=1$，所以
$$
\boxed{\mu+L=\sum_i d_i p_i\le0.}
$$
这与 $\beta>0$ 和径向等式矛盾。[Final](Star4/Final.lean) 由此排除任意原始反例。

## 复核边界

这里形式化的是通向主定理的完整论证。十二页稿中的其他备选推导与早期研究路线未逐句翻译。旧文件 [BoundarySecants](Star4/BoundarySecants.lean) 和 [GeometryAudit](Star4/GeometryAudit.lean) 的开头注释描述它们各自的局部范围。新工程在其上补齐几何前提并证明了原始矩阵命题。
