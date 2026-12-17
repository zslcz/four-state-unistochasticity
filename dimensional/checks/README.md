# Exact tables and a second check · 精确数表与另一种复核

Read each fraction as a rational number. Binary64 rounds $1-\lambda$ to one for both examples. The source tables, the mixed tables and all testing programs are local to this directory. Run the programs in the order described in the [review guide](../README.md). The programs retain some stronger finite bounds from the exploratory calculations. The papers and Lean use a common, simpler bound in Section 3. The scripts do not supply hypotheses to Lean.

两例中的 $1-\lambda$ 都会被双精度浮点数舍入为一。请按分数读取数据。脚本保留了早期计算中的部分更精细常数。论文和 Lean 使用第 3 节的统一界，不调用脚本，也不把脚本的输出当作假设。

## Order five · 五阶

The data in [example5.json](five/example5.json) specify $H$, the real and imaginary parts of $U$, and the full matrices $B,C$. The table-only calculation in [table_certificate.py](five/table_certificate.py) uses a second decomposition. The symbols below are local to this check. For a hypothetical lift $V$ of $C$ with nonnegative real diagonal put

五阶文件保存模板、酉矩阵的实部和虚部以及两张完整概率表。仅用目标表的复核另取一组局部记号。设 $V$ 为 $C$ 的假想酉实现，调整行相位至对角元非负，令

$$
K=\frac{V-V^*}{2ih},\qquad L=\frac{2I-V-V^*}{2h^2},\qquad T=\frac{\sum_{i\ne j} C_{ij}}{h^2}.
$$

Then $K,L$ are commuting Hermitian matrices, $L$ is positive semidefinite, and $2L=K^2+h^2L^2$. Hence $\|L\|_{\rm op}\le\operatorname{tr}L\le T$ by $1-V_{ii}\le1-V_{ii}^2$, and $\|K\|_{\rm op}\le\sqrt{2T}<7$. For $i\ne j$ we have

此时 $K,L$ 为可交换的厄米矩阵，$L$ 半正定，且 $2L=K^2+h^2L^2$。由 $1-V_{ii}\le1-V_{ii}^2$ 得 $L$ 的算子范数至多为其迹，进而至多为 $T$，故 $K$ 的算子范数至多为 $\sqrt{2T}<7$。对非对角元有

$$
\frac{C_{ij}+C_{ji}}{2h^2}=|K_{ij}|^2+h^2|L_{ij}|^2,\qquad
\frac{C_{ij}-C_{ji}}{2h^3}=2\operatorname{Im}(K_{ij}L_{ji}).
$$

The first identity bounds the error in each length after division by the positive target length. The second differs from $q_{ij}(K)$ by at most $7h^2T^2$. In a product of three terms of target moduli $r_a$ and errors at most $e_a$, a bound for the change in the product is $\prod_a(r_a+e_a)-\prod_a r_a$ when the phases are retained. The program checks that all five resulting errors are below $u/10000$, inside the $u/100$ tolerance of Section 4.

第一式给出模长平方的区间，除以正的目标模长即可界定模长误差。第二式与 $q_{ij}(K)$ 的差至多为 $7h^2T^2$。保持相位、把三条边的模长调整至目标值 $r_a$，每项误差至多为 $e_a$ 时，乘积变化至多为 $\prod_a(r_a+e_a)-\prod_a r_a$。五个总误差都小于 $u/10000$，落在第 4 节的 $u/100$ 容许范围内。

## Order nine · 九阶

[example9.json](nine/example9.json) uses the convention $M_{jk}=M_{0,(k-j)\bmod 9}$. For the second lift the stored parameters give $W=I+(\omega-1)J_9$, where the imaginary part of $\omega$ is the positive square root of the stored square. This is the formula of Section 7 with $z=(\omega-1)/9$. The factorization, exact data, all 36 local expansions and the 72 strict row and column polygon tests are checked by [verify_nine.py](nine/verify_nine.py).

九阶文件按上式由首行恢复每张表。第二个酉矩阵为 $W=I+(\omega-1)J_9$，$\omega$ 的虚部取文件所存平方值的正平方根，与第 7 节的 $z=(\omega-1)/9$ 一致。脚本核查两个因子、精确数据、36 个局部展开式与 72 对行列的严格多边形检验。
