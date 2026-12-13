# 共享随机性的几何成本与超度量判据

**Geometric Costs of Shared Randomness and an Ultrametric Criterion**

[主论文 PDF](GeometricEntropy.pdf) · [LaTeX 源文件](GeometricEntropy.tex) · [论文插图](ising-entropy.png) · [一键复验](verify_all.py) · [完整核验记录](full-verification.txt)

一份随机比特可以送给哪些站点？假设每份源独立，各站点只对收到的源作确定性计算，私有随机性也计费。把一份随机源 $Y$ 交给集合 $S$，账单为 $(1+\lambda L(S))H(Y)$。论文研究在整块总变差趋于零时，生成给定联合分布的最低渐近费用。

## 核心结果

对有限站点、有限字母表，设 $L$ 非负、按包含关系单调，在空集和单点上为零，$\lambda\ge0$。四层几何费用满足

$$
H\le\mathcal B\le\mathcal E\le\mathcal E^{\rm nest}\le\Phi_L
=K_{\rm tv}\le K_{\rm ex}\le K_1 .
$$

- **单样本公式**　一次精确实现中，令 $U_r$ 为所有长度至少为 $r$ 的源。对同一套实现沿尺度积分，再对所有实现取下确界，得到 $\Phi_L(P)=H(P)+\lambda\inf\int_0^{L(V)}I(X;U_r)\,dr$。该值在包括边界的整个单纯形上连续，对逐站配对的独立系统严格可加。
- **线性律**　有限域均匀线性律的最优费用由最低成本基给出，允许任意非线性竞争者。即使所有子集的香农熵一致，费用仍可不同。
- **两道间隙**　重复观测的三结果例给出 $\mathcal E=3<\mathcal E^{\rm nest}=\log_2 9$。不等边三角形上，逻辑与的真实价格比嵌套价格高出 $[1.140059157833,1.140059157834]$。第 7 节还把两个例子置于同一几何下，使从 $H$ 到 $\Phi_L$ 的四步同时严格。
- **分类定理**　若不同点对长度为正且 $\lambda>0$，嵌套价格对一切分布精确，当且仅当 $L$ 是超度量直径。等价条件是相交集合的并取两者长度之大者。任意违规可用只有四种联合输出的偏置逻辑与检测。按最小包含球半径定价的有限 $p$ 进构型满足判据。
- **适用边界**　双自旋精确解表明，任意正空间费率下普通次可加性都可能失败。这里测量空间关联态的形成费用，满足细致平衡的松弛过程可以使它和吉布斯熵反向变化。

## 论文与核验范围

主论文自含证明。附录 A 按定理列出 Lean、Python 与文字论证的分工。下表保留各阶段研究笔记，阅读主文无需依次打开它们。

| 主文 | 专题笔记 | 可直接核查的材料 |
| --- | --- | --- |
| 第 1–4 节，模型与单样本公式 | [几何熵](GeometricEntropy.md) · [可见源公式](VisibleCost.md) | [账单与下界](Entropy.lean) · [积分夹逼](Bridge.lean) · [免费族封闭](FreeClosure.lean) · [嵌套可加性](Nested.lean) |
| 第 5 节，线性律 | [最低成本基与熵向量](GeometricEntropy.md) | [列交换](LinearCost.lean) · [三角形](Triangle.lean) · [综合定理](GeneralizedEntropy.lean) |
| 第 6 节，重复观测 | [两尺度冲突](TwoScale.md) · [嵌套公式](NestedEntropy.md) | [总变差下界](GapTV.lean) · [原始网络修复](Repair.lean) |
| 第 7 节，接收者限制 | [不等边三角形](ScaleneValue.md) | [块分离](Scalene.lean) · [有理区间证书](check_scalene.py) |
| 第 8 节，超度量判据 | [四结果判据](TreeCriterion.md) | [几何](TreeGeometry.lean) · [分裂](TreeSplit.lean) · [分支界](TreeGate.lean) · [见证](TreeWitness.lean) · [归约](TreeRouting.lean) · [长度表穷举](check_tree.py) |
| 第 9 节，解释边界 | [双自旋与自由能](Thermodynamics.md) | [数值核对](check_ising.py) · [双自旋图](ising-entropy.png) |

多码本软覆盖、支撑压缩、一般长块公式与整棵树的递归实现采用解析证明。Lean 覆盖其中列明的有限模型与关键归约。三角形脚本使用有理数区间，树脚本穷举 3082 张三、四点长度表，双自旋脚本用浮点数核对 199 个有符号相关值及端点。后两项不代替一般证明。

## 一键复验

需要 Python 3.10+、Git、[elan](https://github.com/leanprover/elan) 和 Tectonic 或带 xeCJK 的 XeLaTeX。数学脚本只用 Python 标准库。项目固定 Lean 4.19.0 和 [mathlib 提交](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b)。首次在仓库根目录联网初始化依赖。

~~~sh
lake update
lake exe cache get Mathlib.Analysis.SpecialFunctions.Integrals Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FinCases
~~~

随后运行一条命令。

~~~sh
python verify_all.py
~~~

脚本比对 Lake 目标与全部 Lean 源文件，在空临时目录按依赖顺序重建项目模块，检查指定声明的公理依赖，再执行四个 Python 检查并刷新 [full-verification.txt](full-verification.txt)。随稿记录含 25 个模块、342 条 theorem 声明及 111 项 #print axioms 报告。编译与核对论文时使用临时输出目录，检查引用、项目内 Markdown 链接、缺字及排版溢出，保留随稿 PDF。已有本地工具缓存时可直接使用缓存。

~~~sh
python verify_all.py --proofs-only
python verify_all.py --paper-only
~~~

单独执行上述任一命令可分组核查。需要重新生成根目录 PDF 时，把 [ising-entropy.png](ising-entropy.png) 和源文件放在同一目录，运行 `tectonic GeometricEntropy.tex`。也可使用 XeLaTeX 连续编译三遍。随稿版本用宋体、黑体，缺少时尝试 Fandol，分页可能随字体变化。

## 历史附录

早期的 [平面切割积分 PDF](GeoMI.pdf) · [源文件](GeoMI.tex) · [Lean](GeoMI.lean) 给出二部切割松弛。[Masked](Masked.md) 和 [Fixed](Fixed.md) 保留为历史旁支，包含 [Masked.lean](Masked.lean)、[Fixed.lean](Fixed.lean) 与 [fixed_demo.py](fixed_demo.py)。两个早期 ZIP 只对应当时的阶段快照。

分阶段的检查记录仍可查阅 [切割](verification.txt) · [Masked](masked-verification.txt) · [Fixed](fixed-verification.txt) · [熵与线性律](entropy-verification.txt) · [两尺度](gap-verification.txt) · [嵌套与块下界](nested-verification.txt) · [树判据](tree-verification.txt)。
