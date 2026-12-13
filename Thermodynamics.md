# 几何熵与统计物理的自由能

研究备忘录 · 2026 年 12 月 13 日 · [几何熵的定义](VisibleCost.md) · [双自旋复算脚本](check_ising.py)

两个自旋各自都像一枚公平硬币。现在让它们以略高于一半的概率同向。系统失去了多少不确定性？相隔一段距离的两个站点要生成这样的关联，又需要多付出多少共享随机性？

这两个问题在独立点附近给出不同阶数的答案。若自旋关联为 $\rho$，吉布斯熵的损失从 $\rho^2$ 开始，几何成本的增量却从 $|\rho|$ 开始。两者通过一个自由能恒等式相连。这个恒等式也帮助我们判断，几何熵能在多大程度上承担热力学熵的角色。

## 1　同一份分布，两种计量

设 $X=(X_v)_{v\in V}$ 是有限经典系统的完整微观状态，联合律为 $P$。记 $H_2$ 为以比特计的香农熵，$\ln$ 为自然对数。吉布斯熵为

$$
S_{\rm G}(P)=-k_B\sum_x P(x)\ln P(x)=k_B\ln 2\,H_2(P).
$$

若 $\Omega$ 个微观状态等概率，这给出玻尔兹曼公式 $S_{\rm G}=k_B\ln\Omega$。如果 $X$ 只记录宏观读数，以上公式只计算这些读数的熵，读数内部的微观简并度须另行计入。

沿用[独立源生成模型](VisibleCost.md)。每份有限随机源 $Y_i$ 只交给接收集合 $S_i$。源相互独立，站点用收到的源作确定性计算。每份随机性按 $(1+\lambda L(S_i))H_2(Y_i)$ 收费，包括站点的私有随机性。记 $\mathcal Y\to P$ 为这样一套精确生成 $P$ 的单样本方案。$L$ 是非负单调长度，单点长度为零，$D=L(V)$，$\lambda\ge0$ 的单位为长度的倒数。记

$$
U_r^{\mathcal Y}=(Y_i:L(S_i)\ge r).
$$

将几何熵从比特换算到物理熵单位，定义

$$
\begin{aligned}
S_{\rm geo}(P;L,\lambda)
&= k_B\ln 2\,\Phi_L(P)\\
&= S_{\rm G}(P)+\lambda k_B\ln 2
   \inf_{\mathcal Y\to P}\int_0^D I_2(X;U_r^{\mathcal Y})\,dr.
\end{aligned}
\tag{1}
$$

$I_2$ 表示以比特计的互信息。同一个方案必须适用于所有尺度，下确界放在积分外。单站点、所有站点重合、$\lambda=0$ 或各站点独立时，空间项消失。仅有等概率条件仍可能留下空间项，例如两个相距 $d$ 的站点共享同一公平比特时，$S_{\rm geo}=(1+\lambda d)k_B\ln 2$。

## 2　自由能恒等式

固定温度 $T>0$ 和哈密顿量 $E(x)$。对任意分布 $Q$，定义非平衡自由能

$$
F_T(Q)=\sum_x Q(x)E(x)-T S_{\rm G}(Q).
$$

对与 $X$ 联合分布的任意有限变量 $U$，只在正概率分支上定义 $P_u=P_{X\mid U=u}$。所有分支使用同一个 $E$ 和 $T$。因为 $\sum_u p(u)P_u=P$，平均能量项恰好相消，得到

$$
\begin{aligned}
\Delta F_T(X;U)
&:=\sum_u p(u)F_T(P_u)-F_T(P)\\
&=T\left[S_{\rm G}(P)-\sum_u p(u)S_{\rm G}(P_u)\right]\\
&=k_BT\ln 2\,I_2(X;U).
\end{aligned}
\tag{2}
$$

这是信息热力学中的标准关系，参见 [Parrondo、Horowitz 与 Sagawa 的综述，第 4 式](https://sites.lsa.umich.edu/horowitz-lab-new/wp-content/uploads/sites/1181/2018/06/natureInfo.pdf#page=4)。这里直接使用条件分布，未假定真的有观测装置读取 $U$。

把式 (2) 逐尺度代入式 (1)，得到本备忘录的核心恒等式

$$
\boxed{
T\bigl(S_{\rm geo}-S_{\rm G}\bigr)
=\lambda\inf_{\mathcal Y\to P}
  \int_0^D \Delta F_T(X;U_r^{\mathcal Y})\,dr .
}
\tag{3}
$$

若 $P$ 恰为正则平衡律 $\pi_T(x)=e^{-E(x)/(k_BT)}/Z$，则 $F_T(Q)-F_T(\pi_T)=k_BT\,D_{\rm KL}(Q\Vert\pi_T)$，其中 $Z$ 为配分函数，相对熵用自然对数。此时每一层的增量就是各条件态相对平衡态的平均超额自由能。

**物理解释的边界。** 式 (3) 两边都有能量单位。固定 $P$ 时，式 (2) 中的哈密顿量完全消去，所以单凭这个恒等式无法推断输运、制备或擦除所需的实际功。各尺度的标签还可能重复包含同一份信息。积分按长度给这份信息计价，不能把各层自由能增量视作一次循环中可分别提取的功。

## 3　双自旋可以精确求解

取 $\sigma_1,\sigma_2\in\{-1,+1\}$，两站点相距 $d$，无外场，$E=-J\sigma_1\sigma_2$。记 $\beta=1/(k_BT)$，$\alpha=\lambda d$。直接对四个状态求和可得

$$
Z=4\cosh(\beta J),\qquad
\rho=\langle\sigma_1\sigma_2\rangle=\tanh(\beta J),\qquad
P_\rho(x,y)=\frac{1+\rho xy}{4}.
$$

两个边缘始终均匀。定义以自然对数计的函数

$$
s(t)=-\sum_{\pm}\frac{1\pm\sqrt t}{2}\ln\frac{1\pm\sqrt t}{2},
\qquad 0\le t\le1,
$$

约定 $0\ln0=0$。由同向与反向的概率可得 $S_{\rm G}/k_B=\ln2+s(\rho^2)$。

在两站点，给定共享源后，两个端点只剩独立私有源。反向，给定使两端条件独立的有限标签，也可以在各端用私有随机性采样。因此[两站点几何费用](GeometricEntropy.md)的空间项只需最小化 Wyner 公共信息。以下用自然对数计量它，记为 $C_W^{(e)}$。经典对称二元源公式见 [Lapidoth 与 Wigger，例 2](https://perso.telecom-paristech.fr/wigger/lapidothwigger_ISIT2016.pdf#page=3)。

$$
\begin{aligned}
C_W^{(e)}(\rho)
&=\min_{\sigma_1\perp\sigma_2\mid U} I_e(\sigma_1,\sigma_2;U)
=\ln2+s(\rho^2)-2s(|\rho|),\\
\frac{S_{\rm geo}}{k_B}
&=\ln2+s(\rho^2)+\alpha C_W^{(e)}(\rho).
\end{aligned}
\tag{4}
$$

### 为什么出现平方根

给定 $U=u$，设两个自旋的条件均值为 $m_u,n_u$。条件独立给出 $\mathbb E[m_Un_U]=\rho$。函数

$$
s(t)=\ln2-\sum_{k=1}^{\infty}\frac{t^k}{2k(2k-1)}
$$

在 $[0,1]$ 上递减且凹，端点由连续性得到。由 Jensen 不等式和 $2|mn|\le m^2+n^2$，

$$
\mathbb E[s(m_U^2)+s(n_U^2)]
\le 2s\!\left(\frac{\mathbb E[m_U^2+n_U^2]}2\right)
\le 2s(|\rho|).
$$

取公平符号 $U=\pm1$，给定它以后独立抽取两端，条件均值分别取 $U\sqrt{|\rho|}$ 和 $\operatorname{sgn}(\rho)U\sqrt{|\rho|}$。这样恰好还原 $P_\rho$，并使两步不等式取等。用联合熵减去最大条件熵即得式 (4)。

## 4　独立点的尖角

![两自旋系统的吉布斯熵与几何熵。左图为完整关联区间，右图为各自相对独立点的熵变。](ising-entropy.png)

图中固定 $\lambda d=1/2$。左图的水平虚线是四个微观状态等概率时的吉布斯熵。右图将两条曲线分别减去共同的独立点取值 $2k_B\ln2$。

固定 $\alpha$，在 $\rho=0$ 附近展开式 (4) 得

$$
\begin{aligned}
S_{\rm G}/k_B&=2\ln2-\tfrac12\rho^2+O(\rho^4),\\
C_W^{(e)}(\rho)&=|\rho|-\tfrac13\rho^2+O(|\rho|^3),\\
S_{\rm geo}/k_B&=2\ln2+\alpha|\rho|
-\left(\tfrac12+\tfrac{\alpha}{3}\right)\rho^2+O(|\rho|^3).
\end{aligned}
\tag{5}
$$

因此只要 $\alpha>0$，足够弱的非零关联就能使几何熵超过 $2k_B\ln2$。还有一个直接推论。由于 $P_0=(P_\rho+P_{-\rho})/2$，而两端的几何熵相等且大于中点，**几何熵对无标签混合一般不凹**。这与[全体站点都能读出分支标签时的混合律](VisibleCost.md)相容。

这个尖角在只有两个自旋时就存在。有限温度下的配分函数在 $J=0$ 附近解析，尖角来自公共信息最优化，不能据此判定热力学相变。对固定 $J\ne0$，高温极限两种熵都趋于 $2k_B\ln2$。无外场正则系综的低温极限保留两个等概率基态，吉布斯熵趋于 $k_B\ln2$，几何熵趋于 $(1+\alpha)k_B\ln2$。

## 5　松弛过程中两种熵可以反向变化

另取恒为零的哈密顿量。以 $P_{\rho_0}$ 为初态，让两个自旋各以速率 $\gamma>0$ 独立翻转。正反跃迁率相等，均匀分布满足细致平衡。每次翻转使自旋乘积变号，两端合计速率为 $2\gamma$，故

$$
\dot\rho=-4\gamma\rho,\qquad \rho(t)=\rho_0 e^{-4\gamma t}.
$$

此处 $P_{\rho(t)}$ 描述零哈密顿量下的非平衡态。对于 $\alpha>0$ 和足够小的 $\rho_0>0$，式 (5) 表明，随系统趋于平衡，吉布斯熵增加，几何熵下降。取 $\alpha=1/2$，直接代入式 (4) 得

| 关联 $\rho$ | $S_{\rm G}/k_B$ | $C_W^{(e)}$ | $S_{\rm geo}/k_B$ |
|---:|---:|---:|---:|
| 0.10 | 1.3812860 | 0.0967288 | 1.4296504 |
| 0.01 | 1.3862444 | 0.0099667 | 1.3912277 |
| 0 | 1.3862944 | 0 | 1.3862944 |

关联消失时，生成它所需的共享随机性也随之减少。这说明即便在满足细致平衡的简单模型中，也不能直接用几何熵替换通常熵增命题中的吉布斯熵。

## 6　下一步需要怎样的物理模型

最先需要确定的是**距离如何进入实验账单**。可以从两个与同一热浴接触的端点出发，指定局部控制、信道、存储器复位和可用的共享随机性，固定任务的初态、终态与容许误差，然后分别测算平均功、热耗散和通信量。若无法从物理过程推导出 $\lambda$，式 (3) 就只提供信息成本的自由能表示。

另一个可检验的问题是在格点区域 $\Lambda$ 上考察 $S_{\rm geo}(P_\Lambda)/|\Lambda|$ 的极限。研究临界行为前，需要分开有限系统已有的优化尖角与随系统尺寸增长才出现的奇异性。本文未证明热力学极限、临界指数或几何版本的 Landauer 原理。

**复验说明。** [check_ising.py](check_ising.py) 用标准库在 199 个有符号关联值上，分别由玻尔兹曼权重和共享符号方案构造分布，比较条件自由能与式 (4)，另检验两个端点、弱关联展开和松弛方向。绘图选项另需 Matplotlib 和中文字体。

~~~sh
python check_ising.py
python check_ising.py --plot
~~~

本备忘录采用解析推导与数值核对，未作 Lean 形式化或文献优先权认定。
