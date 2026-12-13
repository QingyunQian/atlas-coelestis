# 命题科学预审 · Scientific pre-review

这是 AI 对照 Lean 声明、相关定义与目录设定写成的工作底稿。截至 2026 年 12 月 13 日，当前目录包含 **1,227 条**预审记录，并为每条记录提供了[标题评级](titles.json)。这些记录不是领域专家的独立科学审核，也不表示已逐篇对照原始文献。

As of 13 December 2026, these working notes cover **1,227 propositions**, comparing each indexed Lean declaration with the scope of its catalogue entry. They are preliminary and carry no human sign-off. Only the [selected literature comparisons](comparisons.md) cite external sources. Each proposition title is rated against its own Lean declaration in [titles.json](titles.json).

| 方向 | 子命题 | 工作底稿 |
|---|---:|---|
| 01–20 | 485 | [量子基础、多体、电子结构、统计力学与动力学等](directions-01-20.json) |
| 21–40 | 383 | [化学基础、电化学、光谱、经典与现代物理等](directions-21-40.json) |
| 41–55 | 359 | [统计物理、量子信息、天体物理与材料等](directions-41-55.json) |

**建议先读[重点命题的文献对读与反例](comparisons.md)**。其中对 QM-14、DF-15 等条目标明了参考版本。对读分为论文正文、摘要和参照材料。未列出的命题按目录及本地源码预审，涉及一般理论的比较仍须回到相应版本的原始文献核对。

## 每条记录怎样读

- `id` 和 `lean` 对应[正式目录](../../catalog/)。`evidence` 指向本地检出的 Lean 文件和声明首行。完整前提可能还来自文件上方的变量、类型类和结构体字段。
- `assumptions` 记录适用条件，`conclusion` 记录该声明直接给出的数学结论。阅读时特别注意量词、定义域和零分母。
- `gap` 只比较本条与母理论的范围。单条未覆盖的内容可能已由同库其他定理证明。
- `role` 是阅读分组。理论结果及其特例统一记为 `result`，依赖额外模型或证书的推论为 `conditional`，辅助步骤和具体实例为 `supporting`，仅定义命题为 `statement`。分组不评定标题准确性，亦不表示证明强弱。若有待辨析的条目，可以标为 `uncertain`。

例如 QM-16.1、MB-10.1、QM-14.1 都是具体结果。分别只限 3j、单粒子两模式、无置换约束的固定核模型，这些差异写在各自的 `gap` 中。标题是否准确描述了这些具体结果，留给下一轮单独判断。

## 标题评级与最终校验

第二轮由 Claude 完成。每条记录都由一个子代理对照声明及其非 Mathlib 定义重读，评定标题并修正记录。随后另取 40 条做盲审，发现约 7% 的问题被漏判，于是对其余被判为无误的 364 条再做一次独立复核。凡被标出的条目都由主审对照源码确认后才写入。

- [titles.json](titles.json) 为每条子命题给出一个评级：`accurate`（标题准确）、`broad`（标题说得比声明多）、`narrow`（标题明显低估声明）或 `wrong`（标题描述的是另一结论）。非 `accurate` 的条目记录评定时的标题 `name`、建议标题 `suggested_name` 和理由 `reason`。目录已采用全部 32 个建议标题，这些记录保留原标题与理由备查。
- 471 条中 439 条准确，22 条偏宽，9 条偏窄，1 条不符。偏宽的常见原因是略去关键前提（如 KN-06.1 的弱可逆性）、把单向结论写成刻画（RS-06.2）、只覆盖内部密度（DF-03.1、DF-06.1），或标题称“极大/极小”而声明只给出取等条件，最值本身由同文件另一引理证明（AN-01.4、AN-03.1、AN-03.3、NR-01.1、KN-11.2）。
- 复核中发现同库已有更贴近母理论的声明，补登记为 SY-13.2–13.3（热与光化学电环化规则）、KN-09.2（由逐步细致平衡推出的 Haldane 关系）和 EC-06.2（零通量 Boltzmann 剖面的 Prop 陈述）。四条标题均评为准确。
- 工作底稿中 60 余处字段被修正，多为措辞不通或指代缺失，少数是实质错误。例如 EG-01.1 的坐标顺序，RS-07.3 关于 t≤0 取值的说法，MD-05.2 关于核归一化的说法，ES-08.1 与 QF-10.2 漏列的前提。
- `role` 只在明显不符上述定义时才改动：QM-16.1、QD-08.2 改为 `supporting`，FD-04.2 改为 `result`。EC-03.3、EC-04.5、SF-04.2、SP-03.3 等两可的分组保持原样。
- KN-07.1（复平衡网络的全局吸引子定理）结论很强，已另行用 `#print axioms` 确认它只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

## 历史记录：一批新增的 12 个声明

原有 432 个编号保持不变。按同一母条目下的实际文件与声明行匹配 `from` 中的具名锚点。DF-14.1 已经通过目录中的具体文件定位到同一声明，保留原映射。

| 编号 | 新增内容 |
|---|---|
| QM-04.2、QM-15.1 | 可微归一化本征向量分支下的 Hellmann–Feynman 公式，固定核库仑哈密顿算符的本质自伴性 |
| MB-04.2、.3 | 准自由算符的行列式恒等式与自由 Gibbs 态的配对公式 |
| MB-10.2–.4 | 至多七轨道、任意有限维双粒子与双空穴的占据数判据 |
| DF-06.2 | 有限格点内部密度的基态系综可表性 |
| RS-07.2、.3 | 热 f 求和规则与正时间推迟响应的能隙展开 |
| CG-02.3 | 开链多项式的余弦根分解 |
| GR-02.2 | Einstein–Hilbert 临界性与张量对称部分为零的等价关系 |

## 下一轮交接

1. 新增子命题时同时在 [titles.json](titles.json) 中评定标题。
2. 对照原文补齐未查证的版本差异。建议先看 DF-13.1 的模型实例、AC-14.1 的端点可延拓性、EC-06.1 的见证和一般命题、MF-02 的极小化与驻点问题。
3. 使用 Python 3.11 和已检出的 Lean 依赖执行下列命令。结构检查核对编号、批次、声明名、行号、具名锚点和 Prop 分类，无法判断自然语言是否忠实。若更新上游，即使声明行号未变也需重读签名与定义。

```sh
python3.11 scripts/check_proposition_review.py --html build/proposition-review.html
python3.11 scripts/check_proposition_history.py --base HEAD
bash scripts/check.sh
```

[候选核验工具](../proposition-candidates/)只重放最初 430 条上游调查记录。上表的 12 个锚点和本库 QM-02 两条没有补写进这份历史调查；当前的预审记录与机器构建结果应分别查看，均不替代人工科学审核。
