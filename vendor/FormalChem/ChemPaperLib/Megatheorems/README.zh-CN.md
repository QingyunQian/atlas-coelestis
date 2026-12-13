# Megatheorem 注册表与政策

> 中文译本，对应英文 [`ChemPaperLib/Megatheorems/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

`ChemPaperLib/Megatheorems/` 是仓库中唯一允许出现 `axiom` 的位置。它隔离固定版 Mathlib 中缺失的既有上游定理，使化学形式化可以推进，同时每个临时依赖都可见并被追踪到消解。

> **当前状态：** 零条登记公理（`registry.yaml` 为 `megatheorems: []`）。目录登记的每个定理都只依赖 `propext`、`Classical.choice` 与 `Quot.sound`。内核审计覆盖 `formalization.yaml` 具名的声明，而不是树内每一条引理。

本页是 megatheorem 政策的权威表述，其他文档链接到这里而不复述。

## 准入条件

一条 `axiom` **只有在**同时满足下列各项时才可准入：

1. **既有上游结果。** 来自标准数学或数学物理的广泛接受定理——经典 ODE 理论、凸分析、谱理论、泛函分析——其证明与目标化学无关。
2. **固定版 Mathlib 中缺失。** 在 `v4.36.0` 中确实不存在，包括直接的推论。
3. **不得是论文专属或新引理。** 目标论文的新引理、主结果与领域内部中间命题一律禁止作为公理。
4. **不得是物理建模假设。** 经验近似——理想溶液行为、QSSA、Born–Oppenheimer 分离、平均场侧向相互作用——永不公理化，它们是定理的假设。
5. **严格模块位置。** 仓库中任何 `axiom` 都位于 `ChemPaperLib/Megatheorems/` 下，模块前缀为 `ChemPaperLib.Megatheorems.`。
6. **不得施加全局自动化属性。** 登记公理永不打 `@[simp]`、`@[grind]`、`@[aesop]` 或作为 typeclass `instance`。每个下游证明都必须显式引用 megatheorem，使公理无法通过战术搜索渗入无关结论。

## 注册表 schema

```yaml
schema_version: 1
allowed_standard_axioms:
  - propext
  - Classical.choice
  - Quot.sound
megatheorems: []
```

未来每个 `megatheorems` 条目必须提供全部六个字段：

| 字段 | 要求 |
|---|---|
| `axiom_name` | 完全限定 Lean 名，如 `ChemPaperLib.Megatheorems.ODE.laSalleInvariance` |
| `module` | 定义模块，必须以 `ChemPaperLib.Megatheorems.` 开头 |
| `reference` | 权威教科书、专著或同行评议引文，含确切定理或章节号 |
| `justification` | 下游化学为何需要它，固定 Mathlib 为何缺它 |
| `discharge_status` | `open`、`in_progress` 或 `discharged` |
| `review_record` | 独立数学与语义审查批准的 PR 号、commit SHA 或审查日志标识 |

## 执行

CI 在两个层面执行政策。

**源码层（`scripts/check_repo.py`）。**

- `registry.yaml` 必须把 `allowed_standard_axioms` 声明为恰好三条标准公理。
- `ChemPaperLib/Megatheorems/` 之外的任何 `axiom` 都被拒绝，与 `unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]`、`@[extern]` 并列。`sorry` 与 `admit` 在每个 core、vendored 以及支撑 `proved` 条目的文件中被拒绝；该规则按文件适用，因此不在这三类集合内的文件不受这一条约束。
- megatheorem 命名空间内公理上的全局自动化属性被拒绝，无论用 `@[...]` 内联还是独立 `attribute [...]` 命令施加。该扫描解析声明名与种类，但不构建别名图，因此指向公理的别名属于审查时需要留意的缺口。

**内核层（`scripts/verify_axioms.sh`）。**

- `standard_only` 条目只能依赖 `propext`、`Classical.choice` 与 `Quot.sound`。
- `megatheorems` 条目可额外依赖注册表中 `axiom_name` **与**定义模块都匹配的活跃条目。
- `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler` 在任何档位下都被拒绝。
- 消解状态会被尊重：标记为 `discharged` 的公理不再属于允许集合，因此退役证明与更新注册表是必须一致的两步。
- 档位是允许集合，不是精确要求：`standard_only` 定理可以只用其中两条公理。
- 用于纯陈述目标的 `--check-statement` 模式只检查存在性与定义模块归属；上述定理种类与公理查询只在证明模式下运行。

## 消解流程

Megatheorem 是临时依赖，目的是被退役：

1. **证明或上游化。** 用 `ChemPaperLib/` 中的零 `sorry` 定理替换该 `axiom`，或在升级 Mathlib 后导入等价定理，然后删除公理。
2. **核验消减。** 运行 `bash scripts/build_all.sh` 与 `python3 -B scripts/check_repo.py`，在 Lean 内核中确认原公理不再出现在传递公理集里。
3. **更新记录。** 在 [`registry.yaml`](registry.yaml) 中标记 `discharge_status: discharged`，或在无任何依赖后退役该条目；并在依赖完全消除后，把 [`formalization.yaml`](../../formalization.yaml) 中受影响的条目从 `megatheorems` 降回 `standard_only`。

审计验证的是"依赖落在声明的允许集合内"，而不是"足迹恰好等于该集合"。因此放宽档位不会让检查失败，消解只有在注册表条目与受影响条目的配置都更新后才算完成。

## 与其他文档的关系

- 层次边界与目录 schema： [`docs/zh-CN/architecture.md`](../../docs/zh-CN/architecture.md)
- 内核审计确立什么： [`docs/zh-CN/verification.md`](../../docs/zh-CN/verification.md)
- 任何贡献者的完整性要求： [`AI-POLICY.md`](../../AI-POLICY.zh-CN.md)
