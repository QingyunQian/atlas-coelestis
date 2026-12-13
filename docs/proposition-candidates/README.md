# Proposition index · 命题编目与审核

The [catalogue](../../catalog/) owns the permanent IDs. The three survey files below preserve the original candidate evidence. Match by parent ID and exact Lean name. Draft numbers, source suggestions and checker flags in the survey are historical.

首轮清查涉及 **218 条理论、430 条上游声明**。其中 QM-03.1、SM-13.1、KN-04.1 和 QI-08.1 已在目录中，本轮新增 **426 个编号**。加上原有的两个本库声明，首次合并后共有 **219 条理论、432 个子编号**。当前统计见[项目首页](../../README.zh-CN.md#evidence)。原始记录中的临时编号和来源建议仅供追溯。

[Scientific pre-review · 命题科学预审](../proposition-review/) covers the subsequent catalogue snapshot, including 12 additional anchored declarations. 预审底稿按子编号记录假设、结论与母理论范围，另附重点文献对读。

## Reading the evidence · 怎样理解这些记录

| Evidence | What it establishes | 边界 |
|---|---|---|
| Candidate · 候选 | A source and possible parent were proposed | 候选编号不占用永久编号 |
| Indexed · 编目 | A permanent ID identifies a declaration under a theory | 编号可供引用。父条目的覆盖程度与子命题的审核分开记录 |
| Declaration audit · 声明核验 | Lean reports the defining module, declaration kind and allowed transitive axioms in a compiled environment | 仅适用于该次运行所用的编译产物。不能替代干净重编、比较器准入或科学审核 |
| Reviewed · 人工审核 | A named reviewer checked the claim, hypotheses and scope against the scientific source | 每个子命题分别记录 `reviewed`。缺失表示待审，不能继承父条目的审核 |

An indexed theorem may be conditional, a witness, or one direction of an equivalence. `kind = "statement"` marks an explicit Prop definition under an upstream statement-only entry. It supplies no proof. Scientific review and machine checks are independent.

以 [QI-04.1](../../catalog/46_QuantumInformation.toml) 为例，声明直接给出有符号的上界 S ≤ 2。绝对值形式还需要另一侧的界。PS-03.1 与 PS-04.1 只是命题定义。没有从父理论连线推断任何命题依赖。

## Repeat the audit · 复核流程

Run from the project root with Python 3.11. The second command needs Lake and the surveyed modules already built. Keep the output outside the tracked catalogue.

```sh
python3.11 scripts/audit_propositions.py --out /tmp/atlas-review-queue.json
python3.11 scripts/audit_propositions.py --lean --out /tmp/atlas-checked-queue.json
```

第一条命令按父编号与完整 Lean 名去重，统一三份候选的字段，核对目录记录与调查时的源文件、声明类型和行号。输出中 `id` 为空表示待编目，`reviewed` 为空表示无人签署。第二条命令另查已编译模块，只有成功执行才写出 `declaration_checked = true`。升级上游后行号可能变化，需重新对照来源。编目时以当前目录为准。

For human review, compare the complete declaration and definitions with the source, especially quantifiers, units, model assumptions and what remains unproved. Record the reviewer and date on that proposition only. Record a prerequisite only when independently established. Preserve withdrawn IDs as tombstones. See [the contribution rules](../../CONTRIBUTING.md).

| Directions | Draft records | Theorem or lemma declarations | Proposition-valued definitions |
| --- | ---: | ---: | ---: |
| [01–20](directions-01-20.json) | 185 | 185 | 0 |
| [21–40](directions-21-40.json) | 180 | 180 | 0 |
| [41–55](directions-41-55.json) | 65 | 63 | 2 |
| Total | 430 | 428 | 2 |

## Declaration audit

All 430 paths and declaration lines were found in the local checkout.
Lean 4.37.0-rc2 resolved each fully qualified name in the imported compiled
environment and identified its defining module as the one recorded in the
draft. The transitive axiom check found only dependencies on
`propext`, `Quot.sound` and `Classical.choice`. The two definitions are
`SpinodalCriterion` (PS-03.1) and `NienhuisSquareLatticeScaling` (PS-04.1).
Both are recorded as statements.

This audit used existing compiled modules. It did not rebuild the imported
libraries, compare the Lean claims to original publications, or review the
fit of every declaration to its parent theory. Lean verifies the formal
claims in the specified environment. Admission requires a separate review of
whether those claims express the intended theories under the stated assumptions.

## Source mapping · 来源定位

The catalogue uses library-relative `file` paths for declarations inside directory sources. QI-01, QI-05 and BS-01 retain their original anchored sources and also name the enclosing module for sibling propositions. AC-14.2 uses the separate BigBang module. The six historical parent notes in the first survey were outside the 430 declaration records and require separate follow-up.

## Scope checks

- **DF-09.** The Slater-family declaration bounds single-spin exchange by
  a factor of at most 1.20 times the polarized LDA constant. Its companion
  declaration supplies the tighter constant 1.1991668.
- **QD-08.** `globalStepError` gives an error bound that grows linearly in
  the number of repeated contractive steps. Both the approximate and exact
  steps are assumed contractive.
- **EC-03 and EC-06.** The two Tafel declarations cover four specified
  apparent transfer coefficients and a constructed Volmer–Heyrovsky
  pair. The Nernst–Planck declaration supplies a unit-cell non-vacuity
  witness for the separate general equilibrium statement.
- **AC-11.1 and AC-14.2.** The Schwarzschild interior declaration gives a
  geometric compactness equivalence. Its companion lemma connects it to
  central pressure. The FLRW declaration bounds the time elapsed from a
  specified interval endpoint under the second Friedmann equation and
  explicit expansion and energy assumptions.
