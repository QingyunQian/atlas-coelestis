<div align="center">

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/frontispiece.jpg">
  <img src="docs/assets/scroll.svg" width="100%" alt="Atlas Coelestis · 宇宙，是一场尚未完成的证明。">
</picture>

*献给我爱的世界，与我爱的人们。*

<details>
<summary>✉　来自开发者的一封信</summary>

<p align="center">☙　☾　❧</p>

<div align="left">

**给翻开这本书的你**

不知道你有没有在一本课本的某一页，遇见过这样一句话。

<p align="center"><em>「显然可得……」</em></p>

从上一行到下一行，印在纸上不过半寸。有时候，我们却要走上很远。

我想把这段路画下来。沿着它往回走，也许会遇见一位在暗室里等底片显影的人，一位为同一个问题写下另一种证明的人。再往前，纸上还有大片空白。

如果哪天，你也在这里停了很久，就在页边留一个问号吧。也许下一位读者，恰好带着你在等的那一行。

<em>在一个由物质构成的宇宙里，<br>我依然相信思想可以抵达群星。</em>

</div>

<p align="right"><em>Sherry Cheng<br>
一个唯心的理科生，<br>也是天穹图谱的第一位读者。</em></p>

</details>

# 天穹图谱 · 面向物质科学研究与教育的形式化知识图谱

由 [Lixue Cheng](https://github.com/sherrylixuecheng) 个人发起的开放科学项目

[![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-455d83)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.0--rc2-455d83)](lakefile.toml)
[![Python](https://img.shields.io/badge/Python-3.11%2B-4b6f8a)](docs/setup.md)
[![CI](https://github.com/sherrylixuecheng/atlas-coelestis/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/sherrylixuecheng/atlas-coelestis/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-Apache--2.0-b59661)](LICENSE)
[![Test coverage](https://img.shields.io/badge/test_coverage-not_measured-777777)](docs/setup.md)

<h3>✦ <a href="https://atlas-coelestis.stream/?lang=zh">进入交互式天穹星图 — atlas-coelestis.stream</a> ✦</h3>

<a href="https://atlas-coelestis.stream/?lang=zh&guide=1">四步新手引导 (SS-01)</a>　·　<a href="https://atlas-coelestis.stream/?lang=zh&star=QM-02">瑞利–里兹手稿 (QM-02)</a>　·　<a href="https://atlas-coelestis.stream/?lang=zh&space=almanac">星河年鉴</a>

<br>

[English](README.md)　·　[完整用户手册](docs/guides/user-manual.zh-CN.md)　·　[从一粒盐出发](#first-visit)　·　[本地运行](#launch)　·　[VR 计划](#vr)　·　[读懂证明](#proof)　·　[星河年鉴](#almanac)　·　[核对状态](#evidence)　·　[参与编纂](#build)

</div>

> *omnis ut est igitur per se natura duabus*<br>
> *constitit in rebus; nam corpora sunt et inane …*<br>
> ——卢克莱修，[《物性论》第一卷，第 419–420 行](https://la.wikisource.org/wiki/De_rerum_natura_%28Titus_Lucretius_Carus%29/Liber_I)

在我们写下第一个方程以前，群星已循其轨道运行了数十亿年。

极远之渊，引力聚尘埃而成恒星；近在案头，盐水于玻璃皿中静静干涸，遗下一簇微小的立方。人们竟敢凭纸上寥寥数个符号，去推读一颗星辰的宿命，或一粒盐的构造。

将那粒盐举向一束 X 射线。凡散射之波同相会合处，底片上便生出一点微芒。仅凭这点微芒现身的角度，我们能窥见多少深藏于晶体之中的几何秩序？

**天穹图谱**将物质科学中的理论与原始文献、已有的 **Lean 4** 证明相连。星图上的每颗星都代表一条理论。循着命题编号，你可以找到将它写成形式化证明的人，读懂推导所依赖的假设，再追问一句：如果改变其中一个条件，结论还能成立吗？

**观看中文短片** · 2 分 08 秒

https://github.com/user-attachments/assets/73a9ab70-5497-4265-b8f4-4284b62aab5d

### 我们想回答的两个问题

> **当 AI 已经能够攻克人类数学研究的前沿难题，我们如何让物质科学也具备同样严谨、可验证、可继承的知识基础？**
>
> **又如何保证下一代科学家仍然能够理解和创造这些知识？**

### 五个核心愿景

- **传承**——汇集先贤留下的物理、化学与材料科学理论及既有的形式化遗珠，令每一份心血的出处与作者皆有可考。
- **形式化**——以 Lean 4 逐一重述物质科学之定理，令每一条前提纤毫毕现，每一个证明皆经内核检验。
- **开拓**——循已证之线索跨越学科疆界，窥见隐微之关联，立下猜想，亦证出前人未及之新理。
- **连接**——构筑一座可溯源、可勘验的知识星图，使每条命题的依归与边界皆明晰可辨。
- **教育**——为后来者留下一卷可读之天图，使人得以研习、疑难旧说，并在页边写下自己的发现。

### 当 AI 写完了下一行

**当机器已能顷刻写出一段无懈可击的推导，一个初入格致之门的年轻人，又该去何处学会怀疑其中的一环？**

我们希望，翻开星图的你，偶或会在一段看似天衣无缝的论证前驻足，圈出一个词，试着亲手构造一个反例。或许你为这部图谱写下的第一笔，便是页边寥寥数语：「此处尚欠一条假设。」

[一个年轻人怎样学会做研究？](docs/vision.md#learning-zh)

**我们的征途是星辰大海。**　[来路与远方 · 项目愿景](docs/vision.md)

<!-- database-summary -->

**55 个研究方向 · 659 条理论 · 673 条目录关系**<br>
其中 [**301 条在所列范围内已有 Lean 证明**](#evidence)，上游完整覆盖 161 条，本库证明 140 条（含 1 条封装）。<br>
**379 条理论**下已[编号 1230 条子命题](docs/proposition-candidates/)，其中 0 条有独立人工审核记录。

<!-- /database-summary -->

> **编纂与审阅进度**
>
> 星图中的 Lean 证明仍在持续增加。我们尚未组织领域专家对这些形式化命题逐条进行独立的科学审阅。
>
> Lean 内核可以检查证明能否从给定的前提推出结论。至于这些前提、模型和适用范围是否忠实于原来的科学问题，还需要专家逐项核对。我们预计会先从理论化学和物理学开始，逐步扩展到其他方向。逐条读过原始文献、对照定义与推导，需要一些时间。

这里的「上游原项目」指我们引用或收录代码的原始 Lean 项目。上游证明的作者、版本和许可可沿条目中的来源链接查阅。

<img src="docs/assets/chapter-1.svg" width="100%" alt="">

## 卷一　星图

<a href="https://atlas-coelestis.stream/?lang=zh">
<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/sky-zh.jpg">
  <img src="docs/assets/tour-zh.webp" width="100%" alt="转动星盘，打开 QM-02 手稿并翻页">
</picture>
</a>

[**前往在线星图 atlas-coelestis.stream**](https://atlas-coelestis.stream/?lang=zh)　·　[静态星图](docs/assets/sky-zh.jpg)　·　[本地运行](#launch)

<a id="first-visit"></a>
### 从一粒盐出发

先在这里做一次纸上实验。两束 X 射线从相邻晶面反射，光程差为 $2d\sin\theta$。取晶面间距 $d=1$ Å、波长 $\lambda=1$ Å，角度从晶面量起。**30° 和 60°，哪个角度满足一阶布拉格条件？**

<details>
<summary>展开计算，看看两种写法是否给出同一个答案</summary>

一阶要求光程差恰好等于一个波长。换到倒空间，同一条件写成 $q=2\pi/d$，其中 $q=4\pi\sin\theta/\lambda$。

| 掠射角 | 光程差（Å） | 散射矢量的模（Å⁻¹） | 一阶条件 |
|---|---:|---:|---|
| 30° | 1 | $2\pi$ | 满足 |
| 60° | $\sqrt{3}$ | $2\sqrt{3}\pi$ | 不满足 |

打开 [FormalChem 的原证明](vendor/FormalChem/ChemPaperLib/MaterialsAndSolidState/Crystallography.lean#L88-L94)，找出两式之间的 `↔`。在所列假设下，把光程差等式两边同乘 $2\pi/(d\lambda)$ 就得到倒空间的等式。Lean 的 `Real.sin` 用弧度，30° 对应 $\pi/6$。

这个等价式精确刻画了两种条件何时一致。但布拉格定律只管相长干涉的几何条件；某一晶体在特定角度能否真正出现亮斑（抑或因系统消光而隐去），还取决于结构因子与具体的散射物理。

</details>

<a id="launch"></a>

### 在自己的电脑上转动星盘

在仓库根目录运行下面的命令。只需 Python 3，数据已随仓库附上。

```bash
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

保持终端开启，打开[四步新手引导](http://127.0.0.1:8731/?lang=zh&guide=1)，从搜索 `SS-01` 到查看完整 Lean 证明。结束时按 Ctrl+C。

<details>
<summary>第一次使用？从下载仓库到点亮公式中的 λ</summary>

下载并解压仓库，或克隆到本地。在含有 `site/` 的根目录打开终端，运行上方的命令。

若端口已占用，请把命令和本地链接中的 `8731` 一起换成空闲端口。

1. 打开[天穹星图](http://127.0.0.1:8731/?lang=zh)，搜索 `SS-01`，或直接翻开[布拉格衍射手稿](http://127.0.0.1:8731/?lang=zh&star=SS-01)。
2. 点「数学实验室」，保持晶面间距为 1 Å，把入射角从 30° 拖到 60°。看图下方的等号变成不等号。
3. 点「公式与 Lean」，点选 λ，找出 Lean 里的 `lam`。浏览器只做数值演示，Lean 证明可在[本地构建](#build)时检查。

</details>

<details>
<summary>同一颗星，四种读法 · 星图、年鉴、藏书阁与私人书房</summary>

点弦月或手稿上的「观象台」，选中的条目会随你进入下一处。**星图搜索理论，观象台搜索工具。** 遇到陌生的名字，把鼠标停在上面，或按 Tab 移到按钮上。手机上点 **?**，可按空间查阅说明。

| 你想知道什么 | 从哪里开始 |
|---|---|
| 哪些理论用到了它？ | [天穹星图](https://atlas-coelestis.stream/?lang=zh&space=atlas&star=SS-01) → 理论涟漪，沿目录中的依赖逐层往后读。 |
| 引用的文章是哪一年出版的？ | [星河年鉴](https://atlas-coelestis.stream/?lang=zh&space=almanac&star=SS-01) → 选年份，再点标题带走这条理论。 |
| 谁证明了什么，条件写在哪里？ | [藏书阁](https://atlas-coelestis.stream/?lang=zh&space=library&star=SS-01) → 点摊开的手稿，进入 Lean 证明室。 |
| 我上次读到哪里？ | [私人书房](https://atlas-coelestis.stream/?lang=zh&space=study&star=SS-01) → 点手稿回看足迹，点羽毛笔写批注。批注保存在当前浏览器，可以导出。 |

| 藏书阁　·　书架、手稿、月窗与浑天仪 | 私人书房　·　给今天的问题留一页纸 |
|:---:|:---:|
| [![藏书阁长廊，四个星标对应四处入口](docs/assets/shelves-zh.jpg)](docs/assets/shelves-zh.jpg) | [![私人书房的案头物件与手记](docs/assets/study-zh.jpg)](docs/assets/study-zh.jpg) |

[如何读年份](#almanac)　·　[查看弦月导航](docs/assets/hall-zh.jpg)　·　[读懂图例和工具名](site/README.md#guide)　·　[旧入口去哪了](docs/design/navigation-review.md)　·　[研究方向与路线图](ROADMAP.md)

</details>

### 为思考留一页空白

在部分定理的手稿中，可以选择「阅览」「探寻」或「重构」，先写下自己的推导，再逐步展开提示与答案。数学实验室邀请读者先猜测改变假设的后果。星图里的「暗星探索」区分尚未收录形式化与尚未解决的科学问题。

私人书房的研究手记保存在当前浏览器，可以记录猜想、失败的证明和反例，也可导出与导入备份。浏览器数据可能被清除，重要记录请及时导出。详细使用方式见[用户手册](docs/guides/user-manual.zh-CN.md)，星河年鉴收录两条历史学习路径，部分手稿也有可导出到本机检查的 Lean 练习。网页暂不运行 Lean，也未接入 AI 导师。详细规划见[探索设计](docs/design/discovery-experience.md)。

<a id="vr"></a>

### 天穹剧场 · Theatrum Coeleste · VR 扩展计划

想象一下，把那一粒盐带进观象台。抬起头，晶体的衍射斑点如陌生的星座洒满穹顶；伸手轻触其中一点，低头时，案上的手稿恰好翻到布拉格定律那一页。

二维星图已经接入[共用的空间接口](docs/design/spatial-extension.md)。下一步计划先在桌面端试验三维星图，再制作可坐姿使用的 WebXR 原型。最初的试读从一条简单的检验开始：戴上头显，能否顺畅地翻到它的 Lean 源码、读清每个假设，再抬头寻回方才来时的那颗星？

**目前尚未开放头显体验。** 现在可以先在[二维星图](#launch)上走一遍这条路。

<a id="proof"></a>

<img src="docs/assets/chapter-2.svg" width="100%" alt="">

## 卷二　一页证明

光影照出晶体的点阵，而点阵背后，是维系化学键的量子力学。追问一个体系的能量能低到何处，便从几何学步入了变分分析。

**瑞利–里兹变分原理**　对有限维厄米矩阵 $H$，任取一个非零试探态 $\psi$，它给出的能量期望都不会低于基态能量；并且必有某个单位态恰好取到这个下界。

$$
\lambda_{\min}(H) \leq
\frac{\mathrm{Re}\langle\psi,H\psi\rangle}{\lVert\psi\rVert^2}
$$

[阅读 Lean 证明](Coelestis/QuantumFoundations/Variational.lean#L26-L41) · `QM-02` 在本库封装了 FormalChem 的结果。

同一页手稿里，有两个值得分开追问的问题。[`QM-02.1`](Coelestis/QuantumFoundations/Variational.lean#L26) 给出变分下界，[`QM-02.2`](Coelestis/QuantumFoundations/Variational.lean#L33) 证明该下界可达到。命题审核仍待完成。

<details>
<summary>循着一个概念，或循着一行证明</summary>

翻到 [`QM-02`](https://atlas-coelestis.stream/?lang=zh&star=QM-02)，展开「旁注与概念 → 相关概念」。沿着「基态能量」去读 `DF-05.1`，看看同一个物理量在另一篇手稿里如何出现。概念定义与讲解各自标明审核状态。

若想知道一条命题后来被谁用过，打开 [`MB-05.1`](https://atlas-coelestis.stream/?lang=zh&star=MB-05.1)，点「查引用 → 直接引用它的已编号证明」，就能找到自然轨道的证明 `MB-06.1`。这里的连线来自 Lean 证明项。星图上的前置关系则由编者标注，供读者安排阅读次序。

</details>

<details>
<summary>翻开手稿，核对命题、测试与上游证明</summary>

![瑞利–里兹变分原理手稿，左页为公式与批注，右页为 Lean 源码](docs/assets/folio-zh.jpg)

这就是瑞利–里兹变分原理的有限维版本。对照[命题](CoelestisStatements/QuantumFoundations/Variational.lean)、[测试](CoelestisTest/QuantumFoundations/Variational.lean)和[证明](Coelestis/QuantumFoundations/Variational.lean)，可以看到本库如何把 [FormalChem](vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean) 的最小特征值写成下确界，复用上游证明。这个例子在目录中标为 `wrapper`。

[氢分子离子的分子轨道](catalog/11_Bonding.toml)和 [Hartree–Fock 方程](catalog/03_MeanField.toml)有什么共同之处？在「天穹星图 → 双星对读」选好 `CB-01` 和 `MF-02`，先并排读两篇手稿，再切到[知识血缘](docs/assets/pair-zh.jpg)。沿着目录标注的两条前置关系往回走，会遇到同一条不等式，`QM-02`。

</details>

<details>
<summary>本征值不变，瑞利商还能低于最小本征值吗？</summary>

在 [`QM-02` 手稿](https://atlas-coelestis.stream/?lang=zh&star=QM-02)的「数学实验室」里把试探角调到 45°。切到「假设的边界」，让「厄米性」处于未勾选状态，保留非零试探态。

固定单位向量 $\psi=(1,1)/\sqrt{2}$。对角矩阵 $H=\mathrm{diag}(0,1)$ 给出 $H\psi=(0,1)/\sqrt{2}$，瑞利商为 ½。把右上角的 0 改成 −2，矩阵仍是上三角矩阵，本征值仍为 0 和 1。此时 $H\psi=(-2,1)/\sqrt{2}$，瑞利商变成 −½。

在 [`rayleigh_ritz`](Coelestis/QuantumFoundations/Variational.lean#L26-L31) 中，`hψ` 要求试探态非零，`hH` 要求矩阵厄米。第二个矩阵不满足 `hH`。这个例子说明，直接删去厄米性，原来的下界就可能失效。

再读下一条 [`rayleigh_ritz_attained`](Coelestis/QuantumFoundations/Variational.lean#L33-L41)。第一条对每个非零态给出界，第二条证明存在达到这个界的单位向量。

</details>

<a id="almanac"></a>

<img src="docs/assets/chapter-3.svg" width="100%" alt="">

## 卷三　星河年鉴

在[理论谱系](docs/assets/annual-zh.jpg)里，有些光点会逆流而上。星辰的年份取自所引文献中最早的出版年，而光流则从逻辑前置指向依赖它的后继理论。科学史很少严格按公理顺序展开：一本系统梳理基础原理的教材，往往比率先应用它的论文晚出版数十年。星河年鉴让你把历史的时间长河与逻辑的依赖图谱并置同观。

<details>
<summary>展开年鉴图版，沿时间长河读懂 1913 年与星图连线</summary>

![星河年鉴将 SS-01 定位在所引文献的出版年 1913 年](docs/assets/river-zh.jpg)

从 [`SS-01` 的 1913 年](https://atlas-coelestis.stream/?lang=zh&star=SS-01&space=almanac)出发，试试两种读法。沿河望去，横轴上相同的距离代表相同的年数。点「按年播放」，每个有文献记录的年份会停留同样久，稀疏的早年也有了细读的时间。

如果想知道一条理论何时被收入星图，打开[项目历史](docs/assets/history-zh.jpg)。「双重纪年」并列文献出版与目录记录，「星图版次」可以逐版查看变化、导出图版。

[目录](catalog/)由人工标注依赖、推广、近似和等价关系。[图谱工具](scripts/graph.py)可以沿这些关系查找前置与后续理论。「藏书阁 → Lean 证明室」里的[证明的内部星空](site/README.md#at-the-desk)另有一套连线。[离线脚本](scripts/export_interior.py)从选读的 Lean 证明项中提取定理和公理的引用，最多展示两层。

</details>

<a id="evidence"></a>

<img src="docs/assets/chapter-4.svg" width="100%" alt="">

## 卷四　编纂进度

<!-- catalogue-counts -->

![已编目 659，有审核记录 0，本库证明 140，上游证明 161](docs/assets/progress-zh.svg)

<details>
<summary>展开数据库明细与计数方法</summary>

| 已编目条目 | 本库理论陈述已审 | 本库证明¹ | 上游证明² |
|:---:|:---:|:---:|:---:|
| **659** | **0** | **140** | **161** |

| 其余条目的状态 | 条目数 |
|---|---:|
| 上游部分覆盖 | 74 |
| 仅有命题（含上游） | 9 |
| 待形式化 | 275 |
| 存疑 | 0 |

每个目录编号只计一次。本库 `proved` 条目列出 **749 个不同的 Lean 定理名**。一个条目可对应多条声明，也可引用多个库。上游有些来源只定位到文件或模块，因此无法据此统计全部独立定理。

目录引用了 **772 条按引用键去重的[文献记录](catalog/refs/)**。每条依赖、推广、近似或等价记录计作一条目录关系。[双语讲解](catalog/explain/)已写 **392 篇**，其中 **0 篇**有讲解审核记录。讲解和命题分别审核。

子编号按声明映射计数，含 **1227 条定理或引理**和 **3 条仅陈述的 Prop 定义**。同一理论可有多条子命题。条件性结论和局部结果也可编目，编号不代表整条理论已有证明。

[证明快照](site/README.md#proof-snapshot)收录 **1227 个不同的已编号 Lean 声明**，其中有 **462 条直接引用**连接这些声明。每对引用方和被引用方只计一次。[双语概念库](concepts/)收录 **8 个概念**，其中 **0 个**有独立审核记录。

</details>

<!-- /catalogue-counts -->

每颗星都有一个永久稳定的[目录编号](catalog/)，对应某一明确设定下的理论或结果。证明覆盖度按该设定统计，人工对命题原意的审核则另行记录。

<details>
<summary>怎么看统计数字、证明状态与星图连线？</summary>

在[固体物理目录](catalog/48_SolidState.toml#L10-L13)里，`SS-04` 把 `SS-01` 列为前置，但自己的状态仍是 `todo`。沿线可以找到阅读线索。判断证明覆盖到哪一步，要读条目本身。

| `status` | 下一步看什么 |
|---|---|
| `todo` · `stated` | 待形式化或已有命题。命题文件里的 `sorry` 是占位符。 |
| `imported-statement` · `imported-partial` | 沿 `from` 核对上游只给出了命题，还是证明了部分结论。 |
| `imported` | 在上游证明中核对假设和结论是否适合你要用的情形。 |
| `proved` | 查 `contribution` 和 `by`，区分直接证明、推导、封装和早期工作。 |
| `disputed` | 先读 `note` 里的争议。 |

Lean 内核保证所写证明能够严格推出形式化命题；而这条命题是否忠实表达了物理原意，则是一份科学判断——须回到原始文献，并查看 `reviewed` 中的人工审核记录。

各盘以编目总数为满刻度，按条目计数，几项可以重叠。「有审核记录」统计已陈述或已证明且填写了 `reviewed` 的条目。¹ 本库 `proved` 包括封装与沿用的证明。² 上游仅计 `imported`，不含部分覆盖和仅有陈述的条目。运行 `bash scripts/check.sh` 可更新两版读数。详见[来源说明](docs/provenance.md)、[形式化工作普查](docs/census.md)和[库清单](docs/libraries.md)。

</details>

### Lean 开源库 · 翻阅完整书架

**[查看 Lean 项目完整大表](docs/libraries.md)**，包括原始仓库链接、许可证、版本和覆盖方向。下方图表列出已收录或正在使用的库。

<details>
<summary>展开已引入库的图表与清单</summary>

本库所依托的 Lean 库。每条柱表示该库为目录提供的条目数；横线下方是已普查、尚未导入的库。移植中的每处修改见[导入说明](docs/imports.md)。

<!-- library-shelf -->

![28 个库已导入或移植中；尚未导入：下一批 4，之后 25，选择性或参考 40，待许可 26](docs/assets/libraries-zh.svg)

| 库 | 方式 | 上游已证 | 部分 | 仅命题 | 领域 |
|:--|:--|--:|--:|--:|--:|
| [FormalChem](https://github.com/FormalChem/FormalChem) | 已收录 | 92 | 9 | 10 | 24 |
| [lean_dft](https://github.com/hyllios/lean_dft) | 已收录 | 40 | 21 | 0 | 18 |
| [physlib](https://github.com/leanprover-community/physlib) | 已收录 | 19 | 31 | 0 | 11 |
| [stoodfast-lean](https://github.com/mark-hallam/stoodfast-lean) | 已收录 | 6 | 10 | 0 | 12 |
| [Lightlike](https://github.com/LightLikeProject/lightlike) | 已收录 | 11 | 1 | 0 | 2 |
| [fqchem](https://github.com/the-matter-lab/fqchem) | 已收录 | 2 | 5 | 0 | 8 |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Lake 依赖 | 4 | 3 | 0 | 8 |
| [openmaterials-ai](https://github.com/openmaterials-ai/openmaterials-ai) | 已收录 | 4 | 3 | 0 | 4 |
| [crnt-lean](https://github.com/marpaia/crnt-lean) | 已收录 | 3 | 0 | 0 | 1 |
| [CrooksJarzynskiLean](https://github.com/kiyo-e/CrooksJarzynskiLean) | 已收录 | 3 | 0 | 0 | 1 |
| [hilbert6](https://github.com/hilbert6/hilbert6) | 已收录 | 1 | 2 | 0 | 2 |
| [axiomatic-qft](https://github.com/P3r0o0/axiomatic-qft-lean) | 已收录 | 0 | 2 | 0 | 2 |
| [AxQMLib](https://github.com/Axiomatic-AI/AxQMLib) | 已收录 | 1 | 1 | 0 | 2 |
| [gleason-theorem](https://github.com/markkasaurus/gleason-theorem-lean) | 已收录 | 2 | 0 | 0 | 1 |
| [GRLab](https://github.com/BrandonMYates/grlab) | 已收录 | 0 | 2 | 0 | 1 |
| [lean-mechanics](https://github.com/raphos-com/lean-mechanics) | 已收录 | 0 | 2 | 0 | 2 |
| [PhotoLean](https://github.com/JGong-CatenaryGong/photolean) | 已收录 | 0 | 2 | 0 | 2 |
| [tang-kiang-lean](https://github.com/libinchen-research/tang-kiang-lean) | 已收录 | 0 | 2 | 0 | 1 |
| [biocore-lean](https://github.com/BogdanDidenko/biocore-lean) | 已收录 | 0 | 1 | 0 | 1 |
| [BosonicLean](https://github.com/etjoa002/BosonicLean) | 已收录 | 0 | 1 | 0 | 1 |
| [crystallographic-restriction](https://github.com/JD-Jones-ASES/crystallographic-restriction-lean) | 已收录 | 1 | 0 | 0 | 1 |
| [Englib](https://github.com/englib-community/Englib) | 已收录 | 0 | 1 | 0 | 1 |
| [Lean-QECert](https://github.com/QudeLeap/Lean-QECert) | 已收录 | 1 | 0 | 0 | 1 |
| [Lean-QIT](https://github.com/QuAIR/Lean-QIT) | 已收录 | 0 | 1 | 0 | 1 |
| [LeanCondensedMatter](https://github.com/naoki-cpp/LeanCondensedMatter) | 已收录 | 0 | 1 | 0 | 1 |
| [Ripple](https://github.com/zinan-huang/Ripple) | 已收录 | 1 | 0 | 0 | 1 |
| [stereolib](https://github.com/graviterra/stereolib) | 已收录 | 0 | 1 | 0 | 1 |
| [wallpaper-groups](https://github.com/txyyss/wallpaper-groups) | 已收录 | 1 | 0 | 0 | 1 |

尚未导入: 下一批 4，之后 25，选择性或参考 40，待许可 26

<!-- /library-shelf -->

</details>

> *我是一个唯心的理科生。*<br>
> 我相信美，相信秩序，也相信那些尚未被写下的联系。<br>
> —— Lixue Cheng，天穹图谱发起人

## 致意

没有一座观象台建在孤岛之上。天穹图谱得益于许多开放项目——感谢那些愿意把数学、代码与耐心一并交付给陌生人的作者。

[Mathlib](https://github.com/leanprover-community/mathlib4) 赋予了这张图谱共同的数学语言；[FormalChem](vendor/FormalChem/)、[lean_dft](vendor/lean_dft/)、[Physlib](vendor/physlib/) 以及众多姊妹库早已形式化了大量成果，使我们得以将它们串联、对照与照亮。将「经审阅的命题」与「机器核查的证明」分而治之的体例，亦受 [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) 与 Lean comparator 的启发。

[形式化工作普查](docs/libraries.md)是一份向近邻海岸眺望的邀请。无论是[引入说明](docs/imports.md)还是各条目录，都完整保留了上游版本、许可证与移植改动——循着这些注记，总能找回每条定理背后的人。

<a id="build"></a>

## 构建与参与

图谱的生长有赖于细致的手笔。澄清一条假设、核对一条文献、发掘已有的形式化工作、对照原论文审核一条命题，或亲手补全一个 `sorry`——每一份贡献都在让星图更明晰。

欢迎阅读[共建指南](docs/guides/CONTRIBUTING.zh-CN.md)，或从[文档索引](docs/README.md)寻找适合自己的入口。

<details>
<summary>配置环境、构建 Lean 与检查目录</summary>

项目使用 Lean 和 Mathlib `v4.37.0-rc2`，脚本需要 Python 3.11 或更高版本。环境要求见[安装说明](docs/setup.md)。

```bash
lake exe cache get
lake build
python3 scripts/check_catalog.py
python3 scripts/graph.py ready
```

首次构建 Lean 项目可能需要较长时间。[贡献指南](docs/guides/CONTRIBUTING.zh-CN.md)介绍命题审核、证明准入和各类改动所需的检查。[引入说明](docs/imports.md)记录第三方工作的来源及许可证。

</details>

## 许可证

项目采用 [Apache-2.0](LICENSE) 许可证。纳入的第三方项目保留各自的许可证和署名。

<p align="center">
  <img src="docs/assets/ex-libris.svg" width="440" alt="Ex Libris · Atlas Coelestis">
</p>
