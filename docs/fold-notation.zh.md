# 普通双根处怎样从概率表算出两套边权和三个标量

原稿的定义在[《相位根计数》第 2、6、10 页](../papers/phase_count.pdf)、[《射线何时真正出界》第 3 页](../papers/radial_sections.pdf)和[《禁区、切锥与六维星形截面》第 2 页](../papers/plucker_walsh.pdf)。下文统一把四列写成 $a,b,c,d$，行号从 1 起。在《禁区》原稿中，第四列写作 $e$。

## 1. 哪个子式给哪条边

令 $B_{ij}=|U_{ij}|^2$，$s_i=a_i+b_i$，$v_i=U_{i1}\overline{U_{i2}}$，$v'_i=U_{i3}\overline{U_{i4}}$。在四个行号构成的图上，对 $i<j$ 令

$$
p_{ij}=\left|\det U_{\{i,j\},\{1,2\}}\right|^2
=a_i b_j+a_j b_i-2\operatorname{Re}(v_i\overline{v_j}).
$$

这里固定前两列，任取两行。如果要写成主子式，取秩二正交投影 $P=U_{:,\{1,2\}}U_{:,\{1,2\}}^*$，便有 $p_{ij}=\det P_{\{i,j\},\{i,j\}}$。令 $\{k,l\}=\{1,2,3,4\}\setminus\{i,j\}$。酉矩阵互补子式模相等，故 $|\det U_{\{i,j\},\{3,4\}}|^2=p_{kl}$。第一张图的边 $ij$ 权为 $p_{ij}/4$，第二张图的同一边权为 $p_{kl}/4$。

两张图先取完整加权 Laplace 矩阵，再删去第四行和第四列。保留对角元中连向第四个顶点的权重。由 $\sum_{j\ne i}p_{ij}=s_i$ 及后两列的对应恒等式得到

$$
4L=\begin{pmatrix}
s_1&-p_{12}&-p_{13}\\
-p_{12}&s_2&-p_{23}\\
-p_{13}&-p_{23}&s_3
\end{pmatrix},
\qquad
4L'=\begin{pmatrix}
1-s_1&-p_{34}&-p_{24}\\
-p_{34}&1-s_2&-p_{14}\\
-p_{24}&-p_{14}&1-s_3
\end{pmatrix}.
$$

给定前三行 Gram 块 $X$，以 $\sum_i v_i=0$ 补出第四行、列，即可用上式恢复六条边。在同一张 $B$ 存在不同相位分支时，$X$ 还须指定。下文给出普通横截双根的分支选择。

## 2. $\xi,u,\lambda$ 与相位的对应

记 $\ell_i=a_ib_i$、$h_i=c_id_i$、$\delta_{ij}=(a_i a_j+b_i b_j-c_i c_j-d_i d_j)/2$。在共根 $(\xi,\eta)$ 上有

$$
\xi=|v_1+v_2|^2,\qquad \eta=\operatorname{Re}(v_1\overline{v_3}),\qquad
u=|v'_1+v'_2|^2=\xi+h_1+h_2-\ell_1-\ell_2+2\delta_{12}.
$$

对变量 $x,y$，置 $z=(x-\ell_1-\ell_2)/2$、$w=(\ell_4-\ell_1-\ell_2-\ell_3)/2-z-y$，再置 $Z=z+\delta_{12}$、$V=y+\delta_{13}$、$W=w+\delta_{23}$。双随机约束保证 $Z+V+W=(h_4-h_1-h_2-h_3)/2$。手稿中的两个行列式为

$$
G(x,y)=\det\underbrace{\begin{pmatrix}\ell_1&z&y\\z&\ell_2&w\\y&w&\ell_3\end{pmatrix}}_{X},
\qquad
K(x,y)=\det\underbrace{\begin{pmatrix}h_1&Z&V\\Z&h_2&W\\V&W&h_3\end{pmatrix}}_{Y}.
$$

在 $(x,y)=(\xi,\eta)$ 代值，对 $y$ 求偏导时 $w_y=W_y=-1$。因此式 (12)、(13) 的系数可以直接写为

$$
g=2[(z+\ell_1)w-(z+\ell_2)y],\qquad
k=2[(Z+h_1)W-(Z+h_2)V],\qquad \lambda=k/g\quad(g\ne0).
$$

令 $A=\operatorname{tr}(\operatorname{adj}X\,L)$、$C=\operatorname{tr}(\operatorname{adj}Y\,L')$。固定 $f_B=\operatorname{Res}_y(G,K)$ 的手稿符号，径向导数是

$$
(\mathcal E f_B)(\xi)=(\xi k-ug)(kA-gC).
$$

普通可实现横截点有 $\xi,A,C>0$。$g=0$ 时原式给 $\xi A k^2$。$g\ne0$ 时符号由 $(\lambda-u/\xi)(\lambda-C/A)$ 决定。判定末对物理根是否重入，还要验证 $f_B(x)/(x-\xi)^2$ 在物理闭区间上严格为正。

## 3. 只有表 $B$ 时的有理恢复

以下写开了《相位根计数》第 6、10 页的子结式与一次式。在六次式有唯一普通双根、其余根简单时，写

$$
\operatorname{Sres}_1(f_B,\partial_x f_B)=r_1x+r_0,\qquad \xi=-r_0/r_1.
$$

此处 $r_1\ne0$。在 $x=\xi$ 代入 $z,Z$ 并置

$$
m=(\ell_4-\ell_1-\ell_2-\ell_3)/2-z,\quad
m'=(h_4-h_1-h_2-h_3)/2-Z,\quad e=\delta_{13}.
$$

定义下表中的四个系数。它们来自上一节两个三阶行列式按 $y$ 展开。

| 系数 | 表达式 |
| --- | --- |
| $b_G$ | $2(z+\ell_1)m$ |
| $c_G$ | $\ell_1\ell_2\ell_3-\ell_1m^2-\ell_3z^2$ |
| $b_K$ | $2(Z+h_1)m'-2ue$ |
| $c_K$ | $h_1h_2h_3-h_1(m')^2-h_3Z^2+2(Z+h_1)m'e-ue^2$ |

于是 $G=-\xi y^2+b_Gy+c_G$，$K=-uy^2+b_Ky+c_K$。手稿用一次式 $\xi K-uG$ 选出公共的 $y$。在普通横截点，$\xi b_K-u b_G=\xi k-ug\ne0$，故

$$
\eta=\frac{u c_G-\xi c_K}{\xi b_K-u b_G},\qquad
g=b_G-2\xi\eta,\qquad k=b_K-2u\eta.
$$

这样 $L,L',\xi,u,\lambda$（当 $g\ne0$）都能在同一分支从表恢复，计算不需要预先知道酉提升。若一次子结式消失，或一次式的斜率为零，这些除法没有选根的效力。

## 4. $n_1,n_2$ 的两种可能含义

**手稿实际使用的 $n_i$。** 《禁区》第 2 页对每个行号 $i$ 定义实三维向量

$$
n_i=(2\operatorname{Re}v_i,2\operatorname{Im}v_i,a_i-b_i),\qquad
n'_i=(2\operatorname{Re}v'_i,2\operatorname{Im}v'_i,c_i-d_i).
$$

取 $i=1,2$ 即得题中的前两行。若希望直接用 $B,\xi$ 写出，普通物理内点有 $\ell_1>0$、$\ell_1\ell_2-z^2>0$。令 $v_1=\sqrt{\ell_1}$ 以固定平面转动，两种共轭取向给出

$$
n_1=(2\sqrt{\ell_1},0,a_1-b_1),\qquad
n_2=\left(\frac{2z}{\sqrt{\ell_1}},\,
\frac{\pm2\sqrt{\ell_1\ell_2-z^2}}{\sqrt{\ell_1}},\ a_2-b_2\right).
$$

例如 $p_{12}=(s_1s_2-n_1\cdot n_2)/2$。由此可见，取向的正负对边权没有影响。

**若指两个秩二 Gram 块的核法向。** 《相位根计数》第 10 页直接用伴随矩阵。把核向量显式化是同一公式的展开。设 $D_X=\ell_1\ell_2-z^2>0$，取

$$
r_X=(zw-\ell_2y,\;zy-\ell_1w,\;D_X)^\top,\qquad
\operatorname{adj}X=r_Xr_X^\top/D_X,\qquad
A=r_X^\top Lr_X/D_X.
$$

对 $Y$ 把 $(\ell_1,\ell_2,z,y,w)$ 换成 $(h_1,h_2,Z,V,W)$。若 $h_1h_2-Z^2=0$，用 $\operatorname{adj}Y$ 任意正对角元 $d_j$ 及其第 $j$ 列 $r$ 即得 $C=r^\top L'r/d_j$。这些核向量的记号是此处为说明而加的。

## 5. 一组精确读数

使用原稿的折叠例 $C_{\rm f}$，列顺序取 $(1,3,2,4)$。从双根和一次式恢复的读数为

$$
\xi=\frac{903268}{13286025},\qquad \eta=-\frac{43064}{13286025},\qquad
\lambda=\frac{16}{7},\qquad \frac u\xi=\frac{418212}{225817},\qquad
\frac CA=\frac{976388}{572133}.
$$

两项差均为正，径向导数为正。在这个例子余四次式还有两个物理根，重数跨越是 $2\to4$。[原始复算程序](../python/verify_phase_count.py)直接将两个因子的乘积与原始结式的导数相比较。[记号复核](../checks/verify_fold_notation.py)还从 $B,\xi$ 计算 $\eta,g,k,L,L'$，并与实际酉提升逐项比较。

## 6. 一个推论：有符号的 $\lambda$ 可以绕过 $\eta$

《射线何时真正出界》第 6 页已经给出两个 $y$ 分支的平方根公式。与本稿的式 (12) 联用，可以把斜率比写成只含 $B,\xi$ 的有理式。记

$$
T(x,a,b)=4xa-(x+a-b)^2,\qquad
S=T(\xi,\ell_1,\ell_2)\,T(\xi,\ell_3,\ell_4),\quad
R=T(u,h_1,h_2)\,T(u,h_3,h_4),\quad m_0=\xi b_K-u b_G.
$$

在两个行列式的共根上 $S=4g^2$，$R=4k^2$。例如把 $G=-\xi y^2+b_Gy+c_G$ 的导数平方展开，就有恒等式 $4G_y^2+16\xi G=S$。对后两列作相同展开，平移 $y$ 不影响导数。又有 $m_0=\xi k-ug$，故在 $\xi>0,\ u>0,\ g\ne0$ 时

$$
\boxed{\displaystyle
\lambda=\frac{\xi^2 R+u^2 S-4m_0^2}{2\xi u S}.}
$$

分母严格为正。在手稿讨论的可实现普通横截点上，$u>0$ 其实自动成立。否则 $v'_2=-v'_1$ 给出 $h_2=h_1$ 和 $Z=-h_1$。代入第 2 节即得 $k=0$，与 $\xi k-ug\ne0$ 矛盾。这个推论仍允许退化点出现 $u=0$。

还能直接使用《射线何时真正出界》第 3 页的 $E$。记 $P_\ell=(\xi+\ell_1-\ell_2)(\xi+\ell_3-\ell_4)$、$P_h=(u+h_1-h_2)(u+h_3-h_4)$，则

$$
E=-uP_\ell+\xi P_h+4\xi u\delta_{13},\qquad
b_G=-P_\ell/2,\quad b_K=-P_h/2-2u\delta_{13},\quad 2m_0=-E .
$$

于是上框公式中 $4m_0^2$ 可直接换成 $E^2$。若 $E^2\ge\xi^2R+u^2S$，便有 $\lambda\le0$，此时两个因子 $\lambda-u/\xi$ 与 $\lambda-C/A$ 均为负，排除负的径向导数。这给出一次只作有理运算的筛选。相反的严格不等式仍须与 $C/A$ 等量联用。上述平方恒等式、有符号的商及 $E$ 的系数关系在 [Lean 验证文件](../checks/FoldNotation.lean)中证明。
