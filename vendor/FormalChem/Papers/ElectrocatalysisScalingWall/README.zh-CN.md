# 四电子 OER/ORR 的普适标度墙

> 中文译本，对应英文 [`Papers/ElectrocatalysisScalingWall/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

形式化线性标度关系对四电子析氧/氧还原循环施加的热力学下界，以及该下界被精确取到的条件。

**来源。** 本套件形式化一个标准模型，而非转写某一篇文献：四电子 OER/ORR 循环，以及两种吸附中间体形成能之间的线性关系。循环、步骤族与标度假设在 `Defs.lean` 中固定。

**目录条目。** `M4-A4` —— `proved`、`standard_only`、21 条定理。

## 定理映射

| 结论 | Lean 声明 |
|---|---|
| 平衡电位 $U$ 下四个步骤能量之和为 $4U$ | `oerSteps_sum` |
| 满足标度关系的步骤向量都落在参数化族中 | `oerScalingFamily_eq_oerSteps` |
| 第 2、3 步之和为 $c$，第 1、4 步之和为 $4U - c$ | `oerScalingFamily_pairSum`、`oerScalingFamily_complementSum` |
| 若两个分量之和为 $c$，则 $c/2$ 不超过上确界、不小于下确界 | `pair_le_sup`、`inf_le_pair` |
| 标度墙：$\max(c/2,\, 2U - c/2)$ 是四个步骤自由能最大值的下界 | `oer_scaling_wall_lower` |
| OER 与 ORR 的过电位下界 | `oer_overpotential_lower`、`orr_overpotential_lower` |
| 界是锐的：显式参数族分别取到两个界 | `oer_sharp`、`orr_sharp` |
| OER 过电位分别等于 $c/2 - U$ 或 $U - c/2$ 的条件 | `oer_wall_eq_iff`、`oer_wall_eq_iff_lower` |
| 数值见证：*OH、*O 与 *OOH 的形成能取 $(0.86, 2.46, 4.06)$ eV、$U = 1.23$ V 时，OER 过电位为 $0.37$ | `oer_wall_value_3_2` |
| 标度截距为 $2U$ 的见证处标度墙为零；结合过电位下界，这是它唯一能消失的情形 | `oer_wall_zero_at_c_eq_two_U` |
| $U > 0$ 且截距不等于 $2U$ 时给出精确破缺见证 | `wall_breaking_witness` |
| 平坦面刻画：在步骤能量均值为 $U$ 时，过电位为零当且仅当每个步骤能量都等于 $U$ | `flat_face_sup_iff`、`flat_face_overpotential_iff` |
| 以键为指标的步骤族的链式版本，含锐性与基数陈述 | `chain_wall`、`chain_sharp`、`chain_card` |

全部声明位于 `Papers.ElectrocatalysisScalingWall.Statement`。

## 假设

- **标度关系。** `ModelAssumptions` 只有一个字段 `scaling : dG_OOH = dG_OH + c`。这是模型的全部经验内容，其余都是循环上的代数。
- **循环闭合。** 第四步闭合循环，因此其能量由另外三步与平衡电位决定。定理对所有可行步骤向量量化，而不是对某条拟合曲线。
- **单位。** 步骤能量以电子伏特计，过电位是能量之差，因此证明内部不做单位换算与量纲检查。
- **被界定的是什么。** 结论界定最高步骤自由能与理论过电位；不建模动力学、能垒、覆盖度依赖或中间体溶剂化。

## 文件布局

| 文件 | 作用 |
|---|---|
| `Defs.lean` | 循环、步骤族、标度假设、过电位、见证族 |
| `ScalingWall.lean` | 对和界、标度墙、锐性、等号条件、链式版本 |
| `Statement.lean` | 公开定理陈述 |

## 验证

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.ElectrocatalysisScalingWall.Statement \
  Papers.ElectrocatalysisScalingWall.oer_scaling_wall_lower \
  Papers.ElectrocatalysisScalingWall.oer_overpotential_lower \
  Papers.ElectrocatalysisScalingWall.orr_overpotential_lower \
  Papers.ElectrocatalysisScalingWall.oer_sharp \
  Papers.ElectrocatalysisScalingWall.orr_sharp \
  Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff \
  Papers.ElectrocatalysisScalingWall.oer_wall_zero_at_c_eq_two_U \
  Papers.ElectrocatalysisScalingWall.wall_breaking_witness \
  Papers.ElectrocatalysisScalingWall.chain_wall \
  Papers.ElectrocatalysisScalingWall.chain_sharp
```

## 未形式化

动力学过电位、电位依赖的覆盖度、显式溶剂与界面场效应，以及标度关系的微观来源，均不在本套件内。该陈述文件在 `scripts/statement_hashes.json` 中被哈希锁定；改动它需要在同一受审提交内更新锁。
