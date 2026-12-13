# 几何成本与广义熵

## 研究备忘录　几何熵与统计物理的自由能

[阅读备忘录](Thermodynamics.md) · [双自旋曲线](ising-entropy.png) · [数值复验](check_ising.py)

几何熵超出吉布斯熵的部分，乘以温度后可以写成跨尺度条件自由能增量的加权积分。两个自旋发生微弱关联时，吉布斯熵的损失从 $\rho^2$ 开始，几何修正从 $|\rho|$ 开始。备忘录还给出一个满足细致平衡的松弛过程，其中吉布斯熵增加，几何熵下降。文中区分了自由能恒等式与实际制备功，采用解析推导和数值核对。

## 最新结果　四种输出就能识别超度量几何

[普遍精确性的充要条件](TreeCriterion.md) · [几何判据](TreeGeometry.lean) · [分支递推](TreeSplit.lean) · [反例证书](TreeWitness.lean) · [原始源归约](TreeRouting.lean) · [核验记录](tree-verification.txt)

**何时尺度嵌套对所有有限联合分布都给出真实的渐近费用？** 对非负单调长度表，要求空集和单点长度为零、不同两点有正长度、空间费率为正。此时答案是一个纯几何条件。

$$
\bigl[\ \forall P,\ \mathcal E^{\rm nest}_L(P)=\Phi_L(P)=K_{\rm tv}(P)\ \bigr]
\ \Longleftrightarrow\
\bigl[\ S\cap T\ne\varnothing\ \Longrightarrow\
 L(S\cup T)=\max\{L(S),L(T)\}\ \text{对所有 }S,T\ \bigr].
$$

等价地，两点价格构成超度量，每个集合按直径计费。树上的真实费用由一个递推给出。只要几何条件失效，两个独立偏置比特和它们的逻辑与就能构造严格间隙。任意多个站点只需四种联合输出。即使每个真子集都通过所有分布的检验，全集仍可能失败。

五个 Lean 模块共 49 条定理声明和 20 项公理审计，覆盖几何判据、单次分裂、偏置逻辑与的分离证书和原始源归约。整树递归实现、阈值积分与归约账单的比较及长块生成定理采用解析证明。[一般变分公式](VisibleCost.md)也已补齐支撑、连续性、软覆盖和两种极限定义等价的细节。

## 尺度嵌套与接收者的可见性

[嵌套链与第二个间隙](NestedEntropy.md) · [真实生成费用的变分公式](VisibleCost.md) · [三角形求值](ScaleneValue.md) · [Lean 核验记录](nested-verification.txt)

同一组相关性需要跨越哪些距离？每个站点能看见哪些信息？在独立有限随机源、局部确定性输出、全部随机性收费的模型中，这两个问题会给出不同的价格。

$$
H(P)\le\mathcal E(P)\le\mathcal E^{\rm nest}(P)\le K_{\rm tv}(P)=\Phi_L(P).
$$

- 对重复观测 $(A,A,C)$，一条嵌套链就能得到真实渐近费用。原来的逐尺度优化可能严格低估。
- 取 $B,C$ 为独立公平比特，$A=B\land C$，三条边 $AB,AC,BC$ 长度为 $2,3,9/2$。单位费率下，[Lean](Scalene.lean) 证明 $\mathcal E^{\rm nest}\le6<13/2\le K_{\rm tv}$。进一步的[解析证书](ScaleneValue.md)将两种价格分别定位在 $5.820671522869$ 和 $6.960730680702$ 附近，差约 $1.140059$。
- [一般公式](VisibleCost.md)在精确单样本实现中按费用由高到低揭示各份源，每次对新增的输出互信息收费。这给出允许总变差趋零时的操作价格，并推出独立乘积可加性。推导包括支撑压缩、连续性和多码本可达性，采用文字证明。

新增 6 个 Lean 模块，共 67 条定理声明和 23 项公理审计。[FreeClosure](FreeClosure.lean) 和 [Nested](Nested.lean) 证明实际源模型的乘积、边缘封闭性及任意有限嵌套层的可加性。[Repair](Repair.lean) 把任意三站点块生成器接入第一个间隙的渐近下界。[Visibility](Visibility.lean)、[CutBound](CutBound.lean) 和 [Scalene](Scalene.lean) 证明第二个间隙。两个分离下界均不依赖一般公式的解析证明。

## 第二篇　逐尺度最优与共同生成的差距

[阅读后续论文](TwoScale.md) · [有限优化证明](Gap.lean) · [分块下界证明](GapTV.lean) · [核验记录](gap-verification.txt)

**原积分可以严格低估渐近生成费用。** 三个二元站点，三个可能结果。对单位费率和位置 $0,1,2$，当 $000,110,001$ 的概率分别为 $1/3,1/2,1/6$ 时，原积分为 $3$，最小渐近费用为 $\log_2 9$。论文还求出了任意有限重复观测 $(A,A,C)$ 的费用和取等条件。

后续论文新增 4 个 Lean 模块、71 个定理声明，14 项公理审计。已验证原积分、联合优化和修复后块模型在总变差误差趋零时的严格下界。从任意生成器到该模型的归约现已由 [Repair.lean](Repair.lean) 补齐，渐近上界采用文字证明。

## 第一篇　从共享随机性的几何成本到广义熵

[阅读论文](GeometricEntropy.md) · [Lean 总入口](GeneralizedEntropy.lean) · [复验脚本](verify_entropy.py) · [验证记录](entropy-verification.txt)

制造一比特需要一份随机性，把它交给相隔很远的站点还需要付出空间费用。哪些信息必须跨越给定的空间尺度？本文把这个问题写成分布生成的变分问题，用逐尺度的公共信息定义广义熵。

**核心结果**　在有限域线性空间的均匀分布上，几何费用等于最低成本基的费用，任意非线性局部生成器都无法更便宜。三个站点可以有完全相同的全部子集熵，几何费用却相差 $\lambda(a+b-c)/2$，其中 $c$ 是三角形最长边。单位等边三角形、单位费率下，两套系统的成本分别为 6 和 6.5。

第一篇新增 7 个 Lean 文件，含 65 个定理声明与 17 项公理审计。已形式化有限精确生成的上下界、最低成本基定理和三站点分离。渐近误差、连续性和混合律等采用文字证明，详见[论文第 7 节](GeometricEntropy.md)。文中没有声称一般非线性分布的最优渐近费用已经解出。

## 前期工作　平面切割互信息的几何分解与可辨识性

固定布局反演是该支线的最后一篇。新论文使用 GeoMI 的有限概率与平面几何定义，不依赖 Masked 或 Fixed。

[阅读全文](GeoMI.pdf) · [论文源文件](GeoMI.tex) · [Lean 证明](GeoMI.lean) · [复验记录](verification.txt)

[单点遮挡研究](Masked.md) · [补充证明](Masked.lean) · [补充验证记录](masked-verification.txt)

[固定布局反演](Fixed.md) · [固定布局证明](Fixed.lean) · [Python 数值实验](fixed_demo.py) · [复验记录](fixed-verification.txt)

**研究问题**　如果用直线把一组站点分开，两侧共享的信息能告诉我们多少关于整个系统的事？主论文给出几何分解，并找到了无法区分的副本与异或系统。补充研究证明，在可自由布置站点的前提下，恢复所有子集的总相关量所需的单点遮挡名单最少包含 $n-2$ 个站点（$n\ge 2$）。这个阈值只计算名单中的站点数。

如果站点固定且两两不重合，改变参与观测的站点组合，也能恢复所有子集的总相关量。只关心至多三点的相互作用时，只需观测所有二点和三点子集。固定布局下，逐个遮去一个站点可能不够，见[正方形反例](Fixed.md)。

这是一份中文研究札记。它讨论有限离散变量在平面上的关联，使用真实积分和任意有限类型。本文未做文献优先权认定，也未经过同行评议。引用的两篇 OpenAI 手稿只提供问题背景。

## 前期结果与覆盖范围

| 论文 | 证明入口，命名空间为 GeoMI |
|---|---|
| 定理 1／有符号分解 | cumulative、reconstruct、signed_formula、shannon_formula |
| 定理 2／独立源 | mass_pos、entropy_indep、source_profile、independent_formula、uniform_entropy |
| 定理 3／最优界 | read_cut、probe_width、sharp_bound、distinguish |
| 定理 4／三站点反例 | Example.count_copy、Example.count_parity、Example.same_G、Example.different_H |
| 非负性与加法 | ratio_bound、entropy_subadd、cut_nonneg、G_nonneg、G_add |
| 几何标定 | strip、strip_integral、abs_sine、edge_integral、pair_width、triangle、polygon、boundary |

- 每个样本有正概率，零概率样本先从有限空间移除。观测以等价关系编码。独立源的输入条件是所有子族的观测类概率乘积分解。一般分布的公式无独立性假设。所有对数以自然对数除以 ln 2 转成比特。
- 读数采用实际的勒贝格积分和角度区间积分。有限和、积分交换所需的可积性和连续性均有证明。反例从四个样本出发，以内核可归约的 decide 核对纤维大小，没有数值积分或浮点判等。
- 宽度是主定理使用的几何量。三点半周长无附加假设。对于任意多边形，boundary 接受切边计数条件，polygon 接受投影变差条件。把一个任意平面点集自动变成满足这些条件的凸包边表，属于文中引用的经典几何步骤，未在本项目中形式化。没有验证一般张量谱、算术近似下界、物理熵或开放猜想。
- 前期三个证明文件合计 90 个 theorem 声明，主论文、单点遮挡和固定布局分别为 47、18 和 25 个。主论文文件末尾对 19 项代表性结论用 #print axioms 检查传递依赖，详见 verification.txt。数学库为 mathlib v4.19.0，提交 c44e0c8ee63ca166450922a373c7409c5d26b00b。

## 本地复验

广义熵部分的复验脚本使用 Python 3.10 以上的标准库。运行 `python verify_entropy.py --tree` 核验树判据和四结果测试，生成 `tree-verification.txt`。运行 `python check_tree.py` 穷举三、四站点的三档长度表。运行 `python verify_entropy.py --nested` 核验嵌套可加性和两个间隙的块下界，运行 `python verify_entropy.py --gap` 单独核验第二篇的原始模块，运行 `python verify_entropy.py` 核验第一篇。脚本检查所需的模块、Lean 版本、mathlib 提交及公理依赖，分别生成 `nested-verification.txt`、`gap-verification.txt` 和 `entropy-verification.txt`。三角形的有理区间可单独运行 `python check_scalene.py` 复验。已有本地缓存时会在临时目录重新构建，否则使用下方已初始化的 Lake 环境。

已配置好依赖后，可以在 PowerShell 7 中复验主论文。verify.ps1 优先使用本地 .tools 下的缓存，否则使用已初始化的 Lake 项目。检查成功会刷新 verification.txt，并写入证明文件的 SHA-256。

```powershell
./verify.ps1
```

## 在其他电脑上复验

克隆仓库或解压后，在项目根目录运行下列命令。需要安装 Lean 官方的 elan 与 Git。首次运行需要网络，Lean 版本由 lean-toolchain 确定。Lake 会读取 lakefile.toml 中的 mathlib 版本。

```sh
lake update
lake exe cache get Mathlib.Analysis.SpecialFunctions.Integrals Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FinCases
lake build
lake env lean GeoMI.lean
lake env lean Masked.lean
lake env lean Fixed.lean
python verify_entropy.py
python verify_entropy.py --gap
python verify_entropy.py --nested
python verify_entropy.py --tree
python check_tree.py
python check_scalene.py
python check_ising.py
```

数值实验单独运行 `python fixed_demo.py`（Python 3.10 以上，无第三方依赖）。GeoMI-v1.zip 与 GeoMI-Masked.zip 是早期快照，最新的完整工作可从仓库的 Code 菜单下载。

以每个 Lean 命令退出码 0 且审计记录中只有 propext、Classical.choice、Quot.sound 为成功标准。也可在初始化依赖后使用 PowerShell 脚本。实际本地检测走已下载工具链分支。没有在第二台电脑上重装。

## 重排论文

使用 Tectonic 编译 GeoMI.tex，或用 XeLaTeX 连续编译两遍。当前 PDF 使用 Windows 的宋体与黑体。没有这两种字体时源文件尝试用 Fandol，换字体后分页可能变化。

```sh
tectonic GeoMI.tex
```
