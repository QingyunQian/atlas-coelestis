# Mohar 中位特征值猜想与谱推广

> 中文译本，对应英文 [`Conjectures/Mohar/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

本目录包含一套完整、经内核验证的 Lean 4 形式化（`Conjecture-Mohar-MedianEigenvalues`，域 `Structure`，状态 `proved`），在一般情形下解决了 Mohar（2015）的中位特征值猜想，并对谱图论与 Hückel 分子轨道理论中的几个后续问题给出反例、定量谱间隙定理与结构界。

> **验证状态（`Lean 4.36.0` / `Mathlib v4.36.0`）：** **52 个 Lean 4 模块**，其中 **8 个模块**在 [`formalization.yaml`](../../formalization.yaml) 中共登记 **64 条内核验证声明**，以 **零 `sorry`**、**零 `native_decide`**、**`standard_only` 公理**（`{propext, Classical.choice, Quot.sound}`）编译通过。

---

## 已形式化的结论

对顶点数 $n = |V| \ge 1$ 的非空有限简单图 $G = (V, E)$，设邻接特征值为 $\lambda_1(G) \ge \lambda_2(G) \ge \cdots \ge \lambda_n(G)$，$\lambda_h(G)$ 与 $\lambda_\ell(G)$ 分别表示 $1$ 起算下标 $h = \lfloor (n+1)/2 \rfloor$ 与 $\ell = \lceil (n+1)/2 \rceil$ 处的上、下中位特征值（对应 Mathlib `Matrix.IsHermitian.eigenvalues₀` 中 $0$ 起算的下标 $\lfloor (n-1)/2 \rfloor$ 与 $\lfloor n/2 \rfloor$）。

1. **对所有 $d \ge 2$ 完整解决 Mohar（2015）猜想**（`D4/` 与 `General/`，47 个模块）
   - 对每个整数 $d \ge 2$ 及每个最大度 $\Delta(G) \le d$ 的非空有限简单图 $G$，两个中位特征值都满足
     $$-\sqrt{d-1} \le \lambda_\ell(G) \le \lambda_h(G) \le \sqrt{d-1}, \qquad |\lambda_h(G)|, |\lambda_\ell(G)| \le \sqrt{d-1}.$$
   - 主要证明模块：[`General/MoharAllD.lean`](General/MoharAllD.lean)、[`General/MoharTheorem.lean`](General/MoharTheorem.lean)、[`General/LargeD.lean`](General/LargeD.lean) 与 [`D4/Main.lean`](D4/Main.lean)（$d = 4$ 下中位的独立证书）。
   - 论证组合了：对所有 $d \ge 40$ 的一致五区间解析证明、完全平方情形 $d = k^2 + 1$、针对 $d \in \{3, 7\}$ 的奇度邻域楔形矩不等式、对 $40$ 以下有限非平方度数的纯内核反射 Sylvester 结式整性证书，以及针对 $d = 2$ 的独立四次证明。

2. **反驳 Acharya–Jiang–Zhang（`arXiv:2603.27434`）猜想 6.4**（`Extensions/Conjecture64Disproof.lean`、`Extensions/Conjecture64Connected.lean`）
   - 反驳平均度松弛 $\bar{d}(G) \le d \implies |\lambda_h(G)|, |\lambda_\ell(G)| \le \sqrt{d-1}$，连通与非连通图皆给出反例：
     - **非连通反例：** $\mathrm{Petersen} \sqcup (K_4 \square K_4)$（$26$ 个顶点、$63$ 条边、$\bar{d} = 63/13$，Lean 中证明的是 $\lambda_\ell \le -2$），在 $d \in [63/13, 5)$ 上反驳猜想 6.4（`MoharExtensions.conjecture64_disproved`、`not_conjecture64`）。
     - **连通反例：** 一个显式的 $16$ 顶点、$39$ 边连通 $E_8$-根图（$\bar{d} = 39/8$，Lean 中证明的是 $\lambda_\ell = -2$），在 $d \in [39/8, 5)$ 上反驳连通版本（`MoharExtensions.conjecture64_connected_disproved`、`not_conjecture64_connected`）。

3. **非射影平面度数与 $d = 4$ 下严格低于 $\sqrt{d-1}$ 的定量间隙**（`Extensions/NonProjectivePlaneGaps.lean`）
   - **无条件的 $d = 7$ 间隙：** 通过对 $6$ 阶的自足有理 Bruck–Ryser 证明（`MoharGeneral.bruck_ryser_order_six`、`not_hasProjectivePlane_six`），每个 $\Delta(G) \le 7$ 的图满足
     $$\lambda_h(G) < \sqrt{6} - \frac{1}{47{,}752{,}317{,}312},$$
     且若 $\operatorname{tr}(A_G^3) = 0$ 则 $\lambda_\ell(G) > -\sqrt{6} + 1/47{,}752{,}317{,}312$。
   - **有条件的 $d = 11$ 间隙：** 在显式前提 `¬ HasProjectivePlane 10`（Lam–Thiel–Swiercz，1989）下，每个 $\Delta(G) \le 11$ 的图满足
     $$\lambda_h(G) < \sqrt{10} - \frac{1}{4{,}572{,}158{,}008{,}704},$$
     并对无三角形图给出相应的下中位间隙（`mohar_d11_upper_gap`、`mohar_d11_triangle_free_lower_gap`）。
   - **无条件的 $d = 4$ 连通非二分图上间隙：** 每个 $\Delta(G) \le 4$ 的连通非二分图满足
     $$\lambda_h(G) < \sqrt{3} - \frac{1}{166{,}723{,}584}$$
     （`mohar_d4_connected_nonbipartite_upper_gap`）。

4. **面向猜想 6.2（$d = 4$、$\pm\sqrt{2}$）的结构定理与矩障碍**（`Extensions/Conjecture62Girth.lean`、`Extensions/Conjecture62Extensions.lean`）
   以下两条界均要求 $\Delta(G) \le 4$。
   - **围长 $\ge 7$：** $|\lambda_h(G)|, |\lambda_\ell(G)| \le 5/4 < \sqrt{2}$（`mohar_d4_girth7_median_abs_le_five_fourths`、`mohar_d4_girth7_median_abs_le_sqrt_two`）。
   - **满足五阶与六阶迹预算 `hbudget` 的无三角形图：** $|\lambda_h(G)|, |\lambda_\ell(G)| \le 7/5 < \sqrt{2}$（`mohar_d4_tf_sparse_cycles_le_seven_fifths`）。
   - **三次线图：** 对每个满足 $\operatorname{tr}(A_H^4) \le \frac{63}{4}|V(H)|$ 的 $3$-正则图 $H$（覆盖所有无 $C_4$ 的三次根图），其线图 $L(H)$ 满足 $|\lambda_h(L(H))|, |\lambda_\ell(L(H))| \le 7/5$（`lineGraph_median_abs_le_seven_fifths`、`lineGraph_squareFree_cubic_median_abs_le_seven_fifths`）。
   - **严格多数 $\{K_1, K_2, P_3\}$ 与子空间判据：** 二次型尾部界、诱导子图 $\{K_1, K_2, P_3\}$ 的路径/团判据，以及交叉邻域平衡划分判据（`median_abs_le_sqrt_two_of_induced_paths`、`median_abs_le_sqrt_two_of_cross_neighbor_difference`）。
   - **围长 $6$ 处至多八次多项式的矩障碍定理：** 对一组存储的矩——配套手稿将其归于一个含 $78$ 个顶点、围长为 $6$ 的图——$\pm\sqrt{2}$ 外侧任一严格尾部均存在质量大于 $1/2$ 的正有理匹配测度；且在 $(-4,4]$ 内的有理点上逐点支配所选尾部指示函数的任意至多八次实系数多项式，其谱矩加权值均大于 $1/2$（`degreeEight_moment_matching_tail_obstruction`、`no_degreeEight_tail_majorant`）。两条都关于该示例的谱矩；后一条的证明用到了前一条给出的匹配测度，因此不是围长 $6$ 处的一般性障碍。

---

## 目录结构

本套件包含 **52 个 Lean 4 模块**（其中 **8 个条目模块**导出 **64 条验证声明**，登记于 [`formalization.yaml`](../../formalization.yaml)），另附配套 LaTeX 手稿：

| 路径 | 内容 | Lean 模块数 | 登记条目模块 / 声明数 |
|---|---|---:|---|
| [`D4/`](D4/) | $d = 4$ 下中位的独立证书（多项式界、矩、代数整性、主定理） | 6 | `D4.Main`（4） |
| [`General/`](General/) | 对所有 $d \ge 2$ 的 Mohar 猜想完整证明：`LargeD.lean`、`UpperAndSquare.lean`、`SmallDegreesAll.lean`、`SmallDegrees/` 下 29 份限度证书、`MoharTheorem.lean`、`MoharAllD.lean` | 41 | `General.MoharTheorem`（5）、`General.MoharAllD`（2） |
| [`Extensions/`](Extensions/) | 猜想 6.4 的反驳（非连通与连通）、非射影平面与 $d = 4$ 的定量谱间隙、猜想 6.2 的结构界，以及至多八次多项式的矩障碍定理 | 5 | `Extensions.Conjecture64Disproof`（9）、`Extensions.Conjecture64Connected`（8）、`Extensions.Conjecture62Girth`（5）、`Extensions.Conjecture62Extensions`（21）、`Extensions.NonProjectivePlaneGaps`（10） |
| [`paper/`](paper/) | 配套手稿（[`main.tex`](paper/main.tex)）与参考文献（[`references.bib`](paper/references.bib)） | — | — |
| **合计** | | **52** | **8 个条目模块 / 64 条验证声明** |

---

## 配套手稿

[`paper/main.tex`](paper/main.tex) 与 [`paper/references.bib`](paper/references.bib) 是详述证明、构造与精确有理证书的配套手稿。手稿中引用的 Lean 命名空间 `MoharD4`、`MoharGeneral` 与 `MoharExtensions` 与 FormalChem 模块路径一一对应：

| 手稿前缀 / 命名空间 | FormalChem 模块路径 |
|---|---|
| `MoharD4.*` | `Conjectures/Mohar/D4/`（`Conjectures.Mohar.D4.*`） |
| `MoharGeneral.*` | `Conjectures/Mohar/General/` 与 `Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean` |
| `MoharExtensions.*` | `Conjectures/Mohar/Extensions/`（`Conjectures.Mohar.Extensions.*`） |

---

## 复现与验证

在 `FormalChem` 仓库根目录（由 `elan` 选中 `leanprover/lean4:v4.36.0`，并经 `lake exe cache get` 取得预编译的 Mathlib `v4.36.0` oleans）执行：

```bash
# 构建全部 Conjectures 模块（含 Conjectures/Mohar）
lake build Conjectures

# 构建整个 FormalChem 仓库
bash scripts/build_all.sh

# 运行完整的目录同步、静态卫生检查与 Lean 4 内核公理验证
python3 -B scripts/check_repo.py
```

---

## 参考文献

- B. Mohar, *Median eigenvalues and the HOMO–LUMO index of graphs*, J. Combin. Theory Ser. B **112** (2015), 78–92 ([arXiv:1401.1865](https://arxiv.org/abs/1401.1865))。
- B. Mohar 与 B. Tayfeh-Rezaie, *Median eigenvalues of bipartite graphs*, J. Algebraic Combin. **41** (2015), 899–909 ([arXiv:1312.2613](https://arxiv.org/abs/1312.2613))。
- P. W. Fowler 与 T. Pisanski, *HOMO–LUMO maps for chemical graphs*, MATCH Commun. Math. Comput. Chem. **64** (2010), 373–390。
- C. W. H. Lam, L. Thiel 与 S. Swiercz, *The non-existence of finite projective planes of order 10*, Canad. J. Math. **41** (1989), 1117–1123。
- H. Acharya, Z. Jiang 与 S. Zhang, *Bounds on median eigenvalues of graphs of bounded degree*, [arXiv:2603.27434](https://arxiv.org/abs/2603.27434)（2026）。

## 许可

作为 `FormalChem` 的一部分，以 [Apache-2.0](../../LICENSE) 许可发布。
