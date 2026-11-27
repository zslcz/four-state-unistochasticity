# An alternative proof excluding all sixteen open Type I− sectors

**Research contributors** · zslcz · GPT-6.2Astra · Deepseek-V4-Pro

Bengtsson, Ericsson, Kuś, Tadej and Życzkowski determined the central rays of the order-four Type I sectors and asked immediately after Theorem 4 whether the entire negative sectors contain any unistochastic tables. **All sixteen open negative sectors are empty of unistochastic tables.** The same paragraph also asks whether the entire unistochastic set is star-shaped. That question remains open in these notes. A public Lean proof of the exclusion was committed by trureturing on 24 November 2026. The proof below uses complementary minors and a comparison of adjugates. [Original question, §IV](https://arxiv.org/pdf/math/0402325) · [Public proof by trureturing](https://github.com/the-omega-institute/trureturing/commit/eb74f0eb1df0be4abeb82aa4a595d7af416732cc)

## A statement directly in the probabilities

Let $B_{ij}=|U_{ij}|^2$ for a $4\times4$ unitary $U$. For every cell $(r,c)$ there exist $i\ne r$ and $j\ne c$ with

$$B_{rc}+B_{rj}+B_{ic}+B_{ij}\ge 1.$$

The constant is attained at the uniform table. Fix the reference cell $(1,1)$. Let $W$ be the matrix with rows $(+++),(+--),(-+-),(--+)$, using $+$ and $-$ for $1/2$ and $-1/2$. Since $B$ is doubly stochastic, $M=W^\top BW$ has entries $M_{ij}=B_{11}+B_{1,j+1}+B_{i+1,1}+B_{i+1,j+1}-1$. Thus the statement for this cell excludes the open all-negative sector. Relabeling the reference row and column gives its sixteen Type I− images. Vanishing Walsh coordinates are allowed at the boundary. [Derivation and sign classification, pp. 2–3](../papers/plucker_walsh.pdf)

## Where the contradiction comes from

Write $M=[d\ x\ y]$. Suppose all its entries are negative, so $q=-d,\ h=-x,\ k=-y$ are entrywise positive. Let $p_{ij}$ be the squared modulus of the minor of $U$ in rows $i,j$ and columns 1,2. For the complementary pair of rows $\{r,s\}$, the corresponding minor in columns 3,4 has squared modulus $p_{rs}$. Set $z_j=1-2(p_{1,j+1}+p_{\overline{1,j+1}})$, where the bar takes the complementary row pair, and $D=\operatorname{diag}(z)$. Since $\sum_{i<j}p_{ij}=1$, one has $\operatorname{tr}D=1$.

Let $Z(q)$ have zero diagonal, with $Z(q)_{ij}=q_l$ for distinct $i,j,l$. From the row vectors of each pair of columns form the Bloch vectors of the two-component rows and add them in pairs $(1,j+1)$. Their respective real Gram matrices are

$$A=D+qq^\top-Z(q),\qquad C=D+qq^\top+Z(q).$$

The third coordinates of these two triples are $-(h+k)$ and $-(h-k)$. Deleting that coordinate gives planar triples, hence

$$\det(A-(h+k)(h+k)^\top)=\det(C-(h-k)(h-k)^\top)=0.$$

Expanding the determinants gives $\det A-\det C=4q_1q_2q_3(\operatorname{tr}D-1)=0$. Put $\Delta=\operatorname{adj}A$ and $\Gamma=\operatorname{adj}C$. Their diagonal entries satisfy $\Delta_{ii}=\Gamma_{ii}+4q_1q_2q_3>\Gamma_{ii}\ge0$. For $i\ne j$ the off-diagonal entries are $L+R$ and $L-R$, respectively, with

$$L=q_iq_j(1-z_l),\qquad R=q_l(z_l+q_l^2-q_i^2-q_j^2).$$

Both are nonnegative. Indeed, applying triangle and reverse triangle inequalities to each pair of Bloch vectors and its complementary pair gives $(q_i+q_j)^2\le z_l+q_l^2\le(1-q_l)^2$. Thus $\Delta_{ij}\ge|\Gamma_{ij}|$. Since $h+k>|h-k|$ componentwise, comparing the quadratic forms term by term gives

$$(h+k)^\top\Delta(h+k)>(h-k)^\top\Gamma(h-k).$$

But the rank-one determinant identity and the two zero determinants above make these expressions equal. This contradiction excludes the sector, including configurations with singular $A$ or $C$.

The full derivation of the Bloch Gram matrices is on pages 2–3 of the manuscript. The Lean theorem **typeIMinusEmpty** starts from a unitary realization. **blockThroughEveryCell** proves the displayed probability statement for an arbitrary reference cell. [Manuscript](../papers/plucker_walsh.pdf) · [Lean proof](../lean/WalshUnitary.lean) · [Algebraic lemmas](../lean/PluckerWalsh.lean) · [Kernel-check log](../logs/lean_plucker.txt)
