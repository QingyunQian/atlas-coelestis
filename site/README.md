# The interactive sky · 交互星图

The checked-in sky is ready to browse. From the project root, run the command below and open [the English chart](http://127.0.0.1:8731/?lang=en). To refresh the underlying data after a catalogue change, run `python3.11 scripts/export_sky.py` first.

仓库已附浏览数据。在仓库根目录运行下方命令，打开[中文星图](http://127.0.0.1:8731/?lang=zh)。只有在更新目录后需要刷新星图数据时，才需先运行 `python3.11 scripts/export_sky.py`。

```bash
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

## Discover and reflect · 探寻与思考

Selected folios offer Read, Explore, Reconstruct and Lean practice with local drafts and prewritten hints. The site does not execute Lean or provide live AI. In the laboratory, **The limits of assumptions** asks for a conjecture before a curated result, while **Uncharted stars** explain gaps in the catalogue. The Almanac offers historical paths. In My Atlas, readers can record reasons between stops and compare them with catalogue relations. The private study keeps research entries locally and supports JSON backup and import. Share links include reasons only when explicitly selected. See the [user manual](../docs/guides/user-manual.md) and [discovery design](../docs/design/discovery-experience.md).

部分手稿提供阅览、探寻、重构与 Lean 草稿练习，提示由编辑预先写好。网页不运行 Lean，也没有接入实时 AI。数学实验室的「假设的边界」邀请读者先记录猜想，「暗星探索」说明目录空缺。星河年鉴提供历史学习路径，私人星图可记录连线理由并对照已有目录关系。私人书房的研究手记保存在本地，支持 JSON 备份与导入。分享链接仅在主动勾选时包含连线理由。详见[用户手册](../docs/guides/user-manual.zh-CN.md)与[探索设计](../docs/design/discovery-experience.md)。

<a id="guide"></a>
## What does this do? · 这是什么？

On a first visit, **A first reading** walks through search, the folio, λ in **Formula & Lean**, and the full Lean proof. Use `?lang=en&guide=1` to replay on a return visit. Skip it at any step or replay it from **? → Start the SS-01 guide**. Links with `star` or `space` go straight to the requested destination. See the [illustrated tasks](../docs/guides/user-manual.md#task-1).

首次打开时，「第一次读星」带读者搜索 `SS-01`、读手稿、点选 λ 并查看完整证明。回访时可用 `?lang=zh&guide=1` 重播。可以中途跳过，也可从 **? → 开始 SS-01 引导** 重读。带 `star` 或 `space` 的链接直接到达目的地。详见[图解操作](../docs/guides/user-manual.zh-CN.md#task-1)。

Hover over the crescent, a room, a painted object or a tool to read its gloss. Tab focuses controls without activating them. Press Escape to dismiss a visible gloss. Click **?** on the chart, a folio or the Observatory to look up tools without opening them. On a touchscreen the first tap on an object still opens it. Tap **?** first to browse explanations. The **?** key also opens the guide outside text fields on the chart and in the Observatory.

鼠标停在弦月、空间名、画中入口或工具按钮上，可以读到短注。用 Tab 也能逐项查看，Esc 先收起显示中的短注。星图、手稿和观象台都设有 **?**，可按空间翻阅工具说明。触屏上点物件会直接打开，想先了解用途就点 **?**。在星图或观象台，离开输入框后也能按键盘上的 **?**。

| I want to… · 我想… | Look for · 找这里 | What it means · 读法 |
|---|---|---|
| Find a theory · 找理论 | Chart search · 星图搜索 | Try `SS-01`, `SS-01.2`, a title, author or Lean declaration. 可输入理论或子命题编号、名称、作者或 Lean 声明名。 |
| Find a tool · 找工具 | Crescent → Observatory · 弦月 → 观象台 | Search labels or descriptions in either language. 试搜「引理」「批注」或 `Lean`。 |
| Compare two stars · 比较两颗星 | Gemini → Genealogy · 双星对读 → 知识血缘 | Gemini shows both entries and direct prerequisites. Genealogy traces farther back and checks shared Lean references. 前者并排读内容与直接前置，后者追溯更早的共同前提与共享引理。 |
| Understand a line · 读懂连线 | Ripples / Within a proof · 理论涟漪 / 证明的内部星空 | Ripples follows curated dependencies. Within a proof follows recorded Lean references. 前者沿人工标注的依赖，后者沿编译后的证明引用。星座轮廓仅供辨认。 |
| Find unfinished work · 找待补条目 | Terra Incognita / Open ground · 知识疆界 / 未明之地 | Sort by unfinished dependents or inspect prerequisite coverage. 前者看有多少后续工作，后者看前置是否已覆盖。 |
| Check a date · 核对年份 | Almanac → Project history · 星河年鉴 → 项目历史 | Compare publication and catalogue dates. 所引文献出版、理论首创、目录收录可能发生在不同年份。 |
| Revisit my notes · 找回手记 | Study → quill · 私人书房 → 羽毛笔 | Export Markdown before clearing browser data. 换设备或清空站点数据前先导出 Markdown。 |

**Spatial interface · 空间接口**　[Theatrum Coeleste · 天穹剧场](../docs/design/spatial-extension.md) documents the shared scene API and the proposed 3D and VR extension. 当前二维星图已接入空间接口，三维与 VR 属于后续计划。

**Direct links · 直接定位**　[Open the library at SS-01](http://127.0.0.1:8731/?lang=en&space=library&star=SS-01) · [带着 SS-01 进入藏书阁](http://127.0.0.1:8731/?lang=zh&space=library&star=SS-01)。`star` accepts a theory ID, a numbered proposition such as [QM-02.2](http://127.0.0.1:8731/?lang=en&star=QM-02.2), or a unique Lean name recorded for a proposition. 可按理论编号、子命题编号或已登记且唯一的 Lean 声明名定位。 `space` accepts `observatory`, `atlas`, `almanac`, `library` or `study`. Omit it to stay on the chart. `lang=en` or `lang=zh` sets the opening language. 省略 `space` 停留在星盘，省略 `lang` 沿用浏览器内保存的选择。这些参数不会携带私人笔记。

## Across the atlas · 循星而读

在「天穹星图」中切换原图与自然星云，或开启星夜漫游。夜曲、晨曦、暮色与古图只改变配色。沿宇宙尺度可以从全图走到单条理论，再查看可用的 Lean 引用。

In The Celestial Atlas, switch between Charted and Organic layouts or start Guided drift. Nocturne, Aurora, Vesper and Charta change the palette. Cosmic scales leads from the sky to an entry and its available Lean references.

「藏书阁 → 实验室」的万象符号志按物理含义串联公式。同一室的假设图谱和理论极限帮助核对条件。数值演示与 Lean 已证明的结论分别标示。

In Bibliotheca, the laboratory links symbols by physical meaning. There you can explore hypotheses and limiting cases. Numerical illustrations and Lean results have separate labels.

「星河年鉴」的群贤星座按所引版本的署名关联人物与条目。同一条目引用两位作者的作品，不代表两人合著。肖像为 AI 艺术重绘，可保存为 SVG 藏书票。

Scholars in The Celestial Almanac follows the author credits of cited editions. Shared entries and coauthored works are labelled separately. The AI-illustrated portraits can be saved as SVG bookplates.

## Observing modes · 观察模式

| Mode · 模式 | What to try | 操作 |
|---|---|---|
| Atlas · 星图 | Rotate the rim, zoom in and select a star. Click the crescent, then Bookplate for Lucretius. | 拖动盘沿，放大后选星。点弦月，再选卷首语，读卢克莱修。 |
| Genesis · 溯源 | Start at `QM-05`. Expand the next layer to reach `QM-01` through `QM-04`. Arrows point toward dependents. | 从 `QM-05` 点「＋ 上溯」，经 `QM-04` 找到 `QM-01`。箭头指向依赖它的理论。 |
| Chronos · 文献年代 | Drag the year slider to light up dated entries through that year. Playback is available when reduced motion is off. | 拖动年份，点亮截至该年已有所引文献的条目。关闭减少动态效果后也可播放。 |
| The Celestial Almanac · 星河年鉴 | Read one family of theories in date order, or jump to a year across the whole catalogue. | 按年阅读一组相关理论，或在全部条目间跳转年份。 |
| Veritas · 证明 | **All** shows the entire catalogue. **All with proofs incl. partial** combines local and upstream results, including partial coverage. **Show all** clears the filter. | 默认显示「全部」条目。「全部有证明的条目（含部分）」合并本库与上游成果，包括部分覆盖。点「查看全部」清除筛选。 |

### The Celestial Almanac · 星河年鉴

The full-screen Almanac plots citation years. Open **Theory families** for the dependency view described here. The chart’s observation menu also opens this view directly. Light flows from a direct prerequisite (blue) to the focus and from the focus to its direct dependents (gold). **Branches** centres another entry. **All entries** restores the full chronology without dependency branches. Select a title to open the manuscript. Pause the light with Ⅱ, or press Escape to return to the previous view.

全屏年鉴按文献年份排星。点「理论谱系」进入下述分支视图，也可以从星图的观察模式菜单直接进入该视图。蓝色流光从直接前置汇入本篇，金色流光从本篇流向直接后续。点「看分支」换一条理论，选「全部条目」则收起分支，按年通览全目录。点标题打开手稿，Ⅱ 暂停流光，Escape 返回上一层。

Both views use the earliest publication year among the references cited for an entry. Entries without a dated reference appear at the end of the almanac and stay dim in Chronos. A textbook may be newer than a paper that uses the underlying idea. A current may therefore run back up the page. Neither dates nor catalogue links establish historical influence or priority.

两种年代视图都取条目所引文献中最早的出版年。缺少文献年份的条目集中在年鉴末尾的「未纪年」，在「文献年代」里保持暗淡。基础理论所引的教材可能比应用它的论文出版得更晚，因此流光有时逆着年代而上。文献年和目录关系都不足以判定历史影响或首创时间。

## Observatory · 观象台

Open the crescent, the Observatory button or the matching control on a folio. The four spaces share the selected catalogue ID. Search in either language. [Earlier tool names](../docs/design/navigation-review.md) still lead to their views. The central seal opens the bookplate. Close the Observatory to return to the chart.

点弦月、观象台按钮或手稿上的同名入口，带着当前条目穿行四处。可用中英文搜索工具，[原来的名字](../docs/design/navigation-review.md)也能直达相应视图。中央印记可读卷首语。关闭观象台回到星盘。

| Space · 空间 | Reading path | 阅读路径 |
|---|---|---|
| The Celestial Atlas · 天穹星图 | Explore the sky and its connections. In Gemini, switch between Side by side and Genealogy without reselecting either entry. | 观星与理论关系。在双星对读中选好两颗星，即可在并排阅读与知识血缘间切换。 |
| The Celestial Almanac · 星河年鉴 | Preview an entry by year, then select its title to carry it across spaces. Play by year gives each dated year equal time. The earliest cited year does not establish priority. Undated records have a separate menu option. | 选年预览，点标题将条目带入其他空间。「按年播放」让每个有记录的年份停留同样久。最早所引文献年份无法判定首创时间，未纪年条目单列。 |
| Bibliotheca · 藏书阁 | [Walk the gallery](http://localhost:8731/?space=library). Drag or swipe, then choose the shelves, open folio, moonlit window or armillary sphere. Arrow keys change stops. Esc returns to the gallery. | [进入长廊](http://localhost:8731/?space=library)，拖动或横滑。点书架查文献、手稿读证明、月窗看待补条目、浑天仪做实验。方向键换位置，Esc 回到长廊。 |
| The Study · 私人书房 | [Enter the study](http://localhost:8731/?space=study) to revisit notes, favorites and history. The illustrated desk and text list open the same tools. | [走进书房](http://localhost:8731/?space=study)回看手记、收藏与足迹。可点画中物件或下方文字清单。 |

Tools prefer the current entry, then the same direction and nearby catalogue links. If a specialized view needs a different entry, it names the substitute. Without a selection, suggestions rotate daily by direction. The brief gold arc records the reader’s movement and can join unrelated entries.

工具优先沿用当前条目，再从同方向或目录中相连的条目里选择。若功能覆盖有限，界面会说明改为展示哪一项。没有选择时，按本地日期轮换方向和条目。换星时短暂出现的金色弧线表示读者的移动，两端可以没有理论关系。

| Tool · 工具 | Reading the sky | 使用方法 |
|---|---|---|
| Ripples of thought · 理论涟漪 | Follow `depends` in layers from the current star. Choose prerequisites or dependents. Arrows follow the direction of exploration. Select an entry to start there, or press Esc to return to the folio. | 蓝色上溯前置，金色探索后续。按最少跳数分层，层间箭头指向探索方向。点条目更换起点，Esc 返回手稿。 |
| Gemini · 双星对读 | Compare two entries, their formalization status, sources and shared direct prerequisites. The shortest route can traverse any recorded relation in either direction. | 左右页可独立换星，比较设定、来源与共同直接前置。最短路径允许双向遍历各种目录关系。 |
| Terra Incognita · 知识疆界 | Rank open entries by distinct unfinished descendants, including indirect ones. The second number counts the direct subset. Open the map to see **all** descendants, including completed ones. | 依赖本项的未完成条目按编号去重，含部分覆盖、仅有陈述及存疑项。第二个数字仅计其中的直接后续。切到涟漪可看全部后续，包括已有证明的条目。 |
| Formula & Lean · 公式与 Lean | Choose an entry, then touch a symbol or focus its key to see matching Lean text. Follow the named result to the proof. | 选择条目，点按公式或用键盘聚焦符号键。点击命题名和行号，跳到证明原文。 |
| Uranometria · 星座图鉴 | Browse 55 engraved plates with illustrative notation, status counts and links to other constellations. | 逐幅翻阅图版，可返回星图定位。题签只作示意，假设以具体条目为准。 |
| Guided voyages · 星间旅程 | Five bilingual itineraries. Only explicitly labelled dependency arrows indicate direct catalogue relations. | 五条双语航线按叙事顺序串联手稿。站间标明直接依赖或叙事转场。 |
| Observation journal · 观测手记 | Notes, questions and the last 100 visits stay in this browser. Export Markdown before clearing site data. | 批注、疑问与最近 100 次阅读保存在当前浏览器。清理网站数据前请先导出 Markdown。 |

The graph is curated in the catalogue. Its edges are not extracted from Lean. The frontier count estimates reach, not how many proofs a new result would complete. Reduced motion removes flights and shows ripple layers immediately.

图谱来自人工编纂的目录，未从 Lean 证明中提取。疆界计数衡量关联范围，无法预测一条新证明能完成多少后续工作。开启系统「减少动态效果」后，镜头直接定位，涟漪一次显示全部层级。

### Reading a formula · 读一条公式

The formula reader covers selected `proved` and `imported` entries. New catalogue entries appear here after their declarations and symbols have been matched to the pinned source. Try `SM-07` and choose β to see its type, positivity assumption and appearances in the partition function. `MD-01` illustrates the scope of a selection. Its declaration concerns a Verlet step with unit Jacobian determinant. Read the enclosing file for section variables, notation and assumptions. The site highlights text and does not run Lean.

公式导读从 `proved` 和 `imported` 条目中选取具名命题。新收录的结果在核对源码版本、声明和符号之后加入导读。部分覆盖、仅陈述、存疑和待形式化项不列入。试在 `SM-07` 中点 β，查看类型、正值条件与配分函数中的出现位置。题签是对所选结论的简写。例如 `MD-01` 展示的是 Verlet 积分步的雅可比行列式为一。原文件中还可能有节变量、记号约定和额外假设。联动采用文本匹配，浏览器不执行 Lean。

- [folio.js](js/folio.js) and [research.js](js/research.js) retain the detailed MathML annotations for QM-02 and QM-04. For other results [concordance.js](js/concordance.js) pairs each ID with a path, line, name, bilingual gloss and notation. A token such as `Z@partitionFunction` displays Z and locates the Lean identifier. A tilde in the target encodes a space. [notation.js](js/notation.js) highlights matching fragments and simple parameter occurrences. Repeated names require manual checks for shadowing.
- FormalChem declarations come from the pinned archive. The line and UTF-16 length delimit the signature, and `body` starts just after the result colon. Other libraries use [excerpts.js](js/excerpts.js), loaded on demand with attribution and the Apache licence. These are declaration excerpts only. The original files and proofs remain at the linked revisions. For MF-02 the selected stationarity equation is in the companion module `HartreeFockAufbau.lean` at the same revision. The four Mathlib links use the revision in `lake-manifest.json`.
- 维护时按条目核对具名定理和证明范围，不能默认取文件的第一条定理。版本更新后，重新核对选读路径、行号、声明边界、所有符号、导读与署名。以 `sky.json` 的完整状态清单对照下拉列表，并逐键检查高亮与原文一致。新条目须补充映射后才会出现。

<a id="at-the-desk"></a>
## At the desk · 案头

| Tool | Try it | 试一试 |
|---|---|---|
| Experimentum · 数学实验室 | Explore sixteen models. Switch to Quid Si in the same window to remove a hypothesis with the same slider settings. These calculations illustrate the statements. | 拨动十六个模型的参数，在同一窗口切换到「假设的边界」撤去条件。切换时保留滑块设置。数值示例用于理解命题，证明请读 Lean 原文。 |
| Metamorphosis · 理论变形 | Follow dependencies, generalizations, approximations and equivalences. Compare multiple sources in Variorum. | 沿依赖、推广、近似、等价四类关系读图。在「证明校勘」中对照不同来源的设定。 |
| Within a proof · 证明的内部星空 | Select a theorem and follow up to two layers of theorem and axiom references extracted from compiled Lean proof terms. | 选择定理，追溯编译后的 Lean 证明项引用的定理与公理。最多展示两层，与人工编纂的理论关系分开阅读。 |
| Lean libraries · Lean 藏书 | Highlight a Lean library, explore citations in Bibliography and export BibTeX. Save a route locally in My atlas, share a link or print it. | 将一个库投影到星图，在「文献星河」导出 BibTeX。「私人星图」可在本地保存航线、分享链接或打印。 |
| Armillary sphere · 天文仪器 | Rotate the rings, switch palettes and read an approximate lunar phase. Editions shows selected catalogue revisions and exports SVG plates. | 转动浑天仪，切换昼夜，查看近似月相。「星图版次」可回看选定的目录修订并导出 SVG。 |

### From a star to a proof · 从星点到证明

Search for `SM-01`. As the camera approaches, the clouds resolve into individual stars. Choose **Zoom into proof** or keep zooming to follow the proof of normalization. Escape returns to the chart. In **Fundamenta** search for `mul_one` and light up entries that cite it within two steps.

搜索 `SM-01`，星云渐渐分成星点。点「深入证明」或继续放大，沿着概率归一化的证明追溯引理。按 Esc 返回。「数学基石」可以反查，例如输入 `mul_one`，把两层内引用它的条目投到星图。

**Anatomia · 证明解剖**　The first 13 entries span 13 directions, with 15 proofs and 45 top-level steps. Compare `TH-09` (lever rule), `MD-01` (Verlet step) and `SS-01` (diffraction). The local source is checked in a temporary file. Selected upstream statements and tactics are replayed as anonymous Lean examples against built modules. This records goals for reading and has no bearing on admission. After building dependencies, run `python3.11 scripts/export_anatomia.py` with Lake on PATH to regenerate `site/anatomia.json`. Review the bilingual glosses when tactics change.

首批回放覆盖 13 个方向的 13 个条目，共 15 份证明、45 个顶层步骤。可对读 `TH-09` 的杠杆规则、`MD-01` 的 Verlet 积分步和 `SS-01` 的衍射。脚本在临时文件中插入 Lean 的 `trace_state`。上游条目沿用原命题和 tactic，在已编译的模块环境中以匿名 example 重放。回放只用于阅读，不改变准入状态。更新证明后请重新导出并核对中英解说。

**Genealogy · 知识血缘**　Compare two entries. The shortest catalogue path can follow all four relation types in either direction. Common ancestors follow prerequisite links only. Shared Lean theorems are computed separately from the proof snapshot.

比较两个条目。最短路径可沿四类关系双向行走，共同前置只沿依赖关系上溯，共享的 Lean 定理另从证明快照中查找。「理论引力」按后续或跨领域联系显示星点权重。「未明之地」可筛选前置已覆盖的缺口和孤立条目。指标随目录变化，无法判断证明难度。

**Gravitas** weights the stars by dependents or reach across fields. **Open ground** identifies isolated entries and gaps with covered prerequisites. Counts describe this catalogue and cannot predict proof difficulty.

**The Study · 私人书房**　The ten objects and their text index share one desk. The globe opens the Almanac, the telescope returns to the chart and the shelves open Bibliotheca. The manuscript recalls recent reading, the quill opens your journal and the seal prepares a correction. Use the scales for experiments, the hourglass for playback, the record for music and the loose page for the day’s letter. **My atlas** below the picture keeps your reading routes.

画里十件物品和下方文字索引一一对应。地球仪进年鉴，望远镜回星盘，书架通往藏书阁。手稿看足迹，羽毛笔写手记，蜡封准备纠错。天平做实验，沙漏按年播放，唱片听音乐，信笺读当天的来信。图下「私人星图」可编排、保存和分享航线。

**Project history · 项目历史**　In the Almanac, switch between **Two chronologies** and **Editions** to keep the selected entry and revision in one window. A catalogue date records this project’s history. It cannot establish the first upstream formalization date.

在年鉴打开「项目历史」，切换「双重纪年」和「星图版次」时会保留各自的选择。收录记录只反映本项目的历史，不能判定上游最初完成形式化的时间。

**Nocturne · 夜曲**　Select the record to open [The Macarons Project’s official video](https://www.youtube.com/watch?v=Ev_-gOW-gMo) in a separate player tab. Return to the atlas to explore. Select the record again to reach the playback controls. Background playback depends on your browser.

点黑胶唱片，在独立标签页打开 YouTube 官方播放器。切回星图，唱片随播放缓缓转动。再点唱片可回到播放器暂停或重播。后台播放取决于浏览器和设备。

**Snapshots · 快照**　`scripts/export_sky.py` also writes `collections.json`, `concepts.json`, `formalchem.gz` and `explain.json`. After a Lean build, run `python3.11 scripts/export_interior.py` to refresh `site/interior.gz`. Run `python3.11 scripts/export_editions.py` in a checkout with full Git history to refresh `site/editions.json`. The static build copies these two snapshots and the recorded goals in `anatomia.json`. The lightweight check compares proposition IDs, declaration targets and snapshot structure. A proof dependency can change without changing its ID or target, so regenerate the snapshot after proof changes.

更新证明后先完成 Lean 构建，再生成证明引用快照。版次快照需要完整 Git 历史。静态站点构建复制这两份文件和记录证明目标的 `anatomia.json`。 轻量检查会核对目录命题编号、声明目标和快照结构。若证明引用发生变化而命题编号与目标未变，仍须重新生成快照才能发现。

## Reading the chart

星图上的射线、实心圆、点环和方框依次表示本库证明（含封装）、上游证明、部分覆盖或仅陈述或存疑、待形式化。打开手稿核对确切状态。方向跨越多个学科时，星图上只出现一次。

See [scale and zoom conventions](../docs/design/visual-identity.md#interactive-sky--交互星图) for sector widths, label thresholds and the source reader.

- Chemistry, Physics and Materials science share one sky. Directions with two fields straddle their common boundary. Those with three sit near the pole. Each direction appears once on the map and in every relevant menu.
- The map and legend share one glyph renderer. Rays mark local proofs including wrappers, a disc marks upstream proofs, a dotted ring marks partial results, statements or disputed entries, and a square marks open work. The folio gives the exact status.
- Constellation lines are a minimum spanning tree over star positions, drawn only as the figure;
  catalogue dependencies appear as dashed lines when a star is selected.
- Uncharted directions are dotted outlines.


The [roadmap](../ROADMAP.md) supplies the shared direction numbers and bilingual topics. The exporter defaults to the field of the roadmap phase for other directions. Keep the table separators intact when editing. Topic selection shows the bilingual term within its parent direction. Counts refer to the parent catalogue. Cross-listing never adds stars.


## Viewing the plate

Drag the graduated rim to rotate the sky. Drag inside to pan, scroll or pinch to zoom, and choose Whole sky to restore the original orientation and scale.

沿刻度外圈拖动旋转星盘，拖动盘内平移，滚轮或双指缩放。点击「全图」恢复初始朝向与比例。

Use ✧ beside the zoom controls to hide the navigation. Escape or ↩ returns to the same mode and year. The quote timer runs only while this view is visible and motion is enabled.

点 ✧ 收起导航，按 Escape 或点 ↩ 回到原观察模式和年份。仅在页面可见、处于静观模式且未开启减少动态效果时轮换引文。
At close range, stars display catalogue IDs. Select one to highlight its catalogue neighbours.
Pale blue dashes lead from prerequisites to the selected star. Gold dashes lead to theories that build on it. Follow a link in the reading panel and use the back button to retrace your path. Previous and next follow catalogue order within the constellation.

浅蓝虚线从前置理论汇入选中的星，金色虚线通往以它为基础的理论。点开详情中的链接可以沿分支阅读，返回键沿原路回溯。上一颗和下一颗按同一星座内的目录顺序切换。

Each of the 55 directions has its own engraved figure in [plates.js](js/plates.js). The brass compass and faint plates help orient the reader. Use Ⅱ to pause rotation. The background in `assets/nebula.webp` and the dust lane in `assets/galactic-dust.webp` are decorative.


## The folio and the compass · 手稿与指南针

Select a star to open the vellum leaf. Cover closes the book, and pressing the leather cover opens it again. The ribbon saves a favorite. On small screens ⤢ expands the sheet. QM-02 and QM-04 have detailed MathML plates and source excerpts. The remaining selected results use the concordance above. The formula and gloss are editorial. Opening the excerpt reads the exported declaration line from the local text or the pinned FormalChem archive. Recheck the gloss when the theorem changes.

点星翻阅手稿，按「封面」合书，再点皮面开卷。红色书签可收藏，手机上按 ⤢ 展开书页。QM-02、QM-04 两页附有精排公式与证明节选，其他选读命题由上方对照表提供。展开节选时，阅读器从导出的声明行开始读取源码。公式与注释由人工编写，定理更新后须复核。

The branch key reflects the relations recorded for each theory. Expand one neighbour with + or a whole layer with the toolbar. In the compass, choose **Paths**, select the two endpoints and press **Show shortest route**. The map displays the steps directly. Paths can traverse recorded relations in either direction and need not be proof chains. Favorites and reading history stay in browser local storage. The personal constellation connects stars in the order saved.

书页列出目录已有的关系。按「＋」可展开一颗关联星，也可整层展开。在指南针的「寻径」中选好起点、终点，点「在星图显示最短航线」即可逐站阅读。寻径沿目录关系双向搜索，路径不保证是推导链。收藏和阅读记录保存在浏览器本地，个人星座按收藏顺序连线。按 Ⅱ 暂停自转，✧ 隐藏导航。星盘遵循系统的减少动态效果设置。

Pinyon Script and Ma Shan Zheng are bundled from Fontsource under the licenses in [fonts](fonts/). The leather and vellum textures are decorative.

Choose **Open book** for a spread. Use the arrow keys or swipe across the page to move between entries. Narrow screens switch between **Text** and **Sources & links**. Escape closes the spread. In the compass, visit an unread star, browse unformalized entries, display a shortest route on the map or download the 2400 × 2600 commemorative PNG.

点「全屏阅读」展开对页，用左右方向键或横滑翻阅相邻条目。窄屏切换「正文」与「资料与关系」，Escape 收起书页。在指南针里可随机造访未读之星、浏览待形式化条目、将最短航线画回星图，或下载 2400 × 2600 的纪念星图 PNG。

### Reading Lean · 阅读源码

Try `QM-04`. Open a complete local file, jump by declaration or line number, inspect explicit types where available, and download the `.lean` file. Matching annotations pair a formula with the source. Vendored files include access to the pinned original and attribution. External-only links open upstream. The reader matches source text and does not run Lean.

试读 `QM-04`。打开本地完整文件，按声明或行号跳转，查看可识别的显式类型，下载 `.lean`。有对应批注时可对照公式。已纳入仓库的第三方文件可核对固定版本的上游原文和署名，只有外链的来源则直接前往上游。阅读器按文本定位，不运行 Lean。

## Browser data contract · 前端数据契约

Optional `propositions[]` maps stable child IDs to names and Lean declarations. Local declarations open in the source reader. Imported declarations link to pinned upstream source. Optional `reviewed` records an independent statement review, and `depends` links other active proposition IDs. Missing review means pending. The theory graph remains separate. A child with `kind="statement"` is a Prop definition without a proof. Other indexed declarations are theorems or lemmas. See the [audit procedure](../docs/proposition-candidates/).

可选的 `propositions[]` 将稳定子编号映射到名称和 Lean 声明。本库声明在站内阅读器打开，上游声明链接到固定版本的上游源码。可选的 `reviewed` 独立记录命题审核，`depends` 连接其他有效命题编号。没有审核记录表示待审核。理论关系图仍独立保留。标有 `kind="statement"` 的子命题仅定义了 Prop，不含证明。其余编号对应定理或引理。详见[核验流程](../docs/proposition-candidates/)。

Export `sky.json` and `formalchem.gz` together. Only a vendored excerpt or source page requests the archive. A revision mismatch stops the reader. The map reads the following fields.

星表和归档须来自同一次导出。展开第三方证明节选或打开相应源码页时才读取归档，版本不匹配时停止展示。下表仅列出前端消费的字段。

| Record | Fields and meaning |
|---|---|
| `directions[]` | `n`, `en`, `zh`, `scope`, `charted`, nullable `namespace`, bilingual `topics[]` and `fields[]` with one or more of `Chemistry`, `Physics`, `Materials`. Sector geometry lives in [atlas.js](js/atlas.js). New three-field directions get a deterministic position near the centre. |
| `theories[]` | `id`, `name`, `dir` (direction number), `setting`, `status`, nullable `note`, `who`, `year` and formatted bibliography `ref`. `referenceYear` is the earliest cited publication year or null. The draft `year` never substitutes for it. |
| Coverage and credit | `status` selects the shared label and glyph in [atlas.js](js/atlas.js). Optional `by` credits the local work. Optional `contribution` distinguishes direct or derived proofs, wrappers and earlier projects. File identity is separate. |
| Reading notes | Optional `explained` indicates an available explanation. Optional `conceptIds[]` lists linked concepts. Both datasets load on expansion. |
| Catalogue graph | `depends[]`, optional `generalizes[]`, `approximates[]`, `equivalent[]`. These are curated theory IDs. See [graph.py](../scripts/graph.py) for direction and meaning. The interactive map has no separate graph file. |
| Sources | `from` is nullable or a list of `library:entry` or `library:entry#theorem` strings. Use `sources[]` for display and navigation. `name` omits the theorem suffix. Use the exported one-based `line` and pinned `url` including its anchor when supplied. |
| `sources[]` | Local modules carry `name`, `text` and `line`. Upstream entries carry `name`, `url` and `state`. A vendored file or directory also supplies `path`, `count` and an optional declaration `line`. Without a local copy, follow the upstream link. |

例如 `QM-04` 的 `from` 可以带有 `#定理名`，展示名称不带后缀。站内阅读器直接使用 `sources[].line` 定位，原文链接沿用 `sources[].url`。本库作者、贡献类型和文件改动分别取自 `by`、`contribution` 和 `sources[].state`。详见[来源说明](../docs/provenance.md)。

For a standalone node-link export, run `python3 scripts/graph.py export OUT` with a path of your choice.

## Browser assets · 浏览器资源

The AI-illustrated gallery (`assets/bibliotheca-hall.webp`) and study (`assets/observatory.webp`) use different coordinate systems. Check object positions and the equivalent text controls after any art change. 藏书阁和私人书房使用 AI 绘制的插画，替换后须分别复查画中落点和文字入口。

The browser and [static builder](../scripts/build_pages.sh) use the same WebP images. The two leaf corners in `ivy.css` are embedded assets. Both HTML pages embed a 64 px WebP favicon from the crescent.

The bundled Ma Shan Zheng font is a subset. When introducing new Chinese characters, regenerate from the **full** licensed font using FontTools with Brotli support. Run from the repository root and keep the [licence](fonts/ma-shan-zheng-LICENSE.txt) alongside the subset.

新增中文文案后，从完整的马善政字体重新生成子集。下列命令中的输入路径应指向原始字体，现有子集无法补入缺字。未收录的字符由系统字体回退显示。

```bash
cat site/*.html site/css/*.css site/js/*.js site/sky.json > /tmp/atlas-characters.txt
pyftsubset /path/to/full/ma-shan-zheng.woff2 --text-file=/tmp/atlas-characters.txt \
  --flavor=woff2 --output-file=site/fonts/ma-shan-zheng.woff2
```

## Optional static build · 可选的静态打包

### Optional hosting on AI4QC · 可选的 AI4QC 托管方式

The planned custom domain is `atlas-coelestis.stream`. Its deployment and DNS configuration are not yet verified. The AI4QC path below remains an alternative deployment approach.

计划使用的自定义域名是 `atlas-coelestis.stream`。域名解析和网站部署尚未验证。下文的 AI4QC 路径保留为另一种部署方式。

If hosted on AI4QC, the project would be served at `https://ai4qc.github.io/atlas-coelestis/`. AI4QC’s existing site publishes its entire `build/` directory after `make freeze`. Include the complete atlas bundle as `build/atlas-coelestis/` in that build, keeping the main homepage intact. A separate Pages deployment to the same domain would replace the main site.

若由 AI4QC 主站托管，访问路径为 `/atlas-coelestis/`。本地可运行 `bash scripts/build_pages.sh build/atlas-coelestis`，再用 `python3 -m http.server 8732 --directory build` 测试该子路径。正式发布时需由主站每次构建都包含这个子目录，可参考主站已有的 PARC 目录复制步骤。静态包包含公开可读的星表、声明节选与源码归档，发布前请核对公开范围。

Run `bash scripts/build_pages.sh` to create a local WebP bundle in a fresh `build/pages/` directory. To rebuild, pass a new output path. This command does not publish the site.

运行 `bash scripts/build_pages.sh`，会在尚不存在的 `build/pages/` 生成 WebP 静态包。再次打包可传入新的输出路径。此命令只在本地生成文件。

[Complete user manual · 完整用户手册](../docs/guides/user-manual.md) · [中文用户手册](../docs/guides/user-manual.zh-CN.md) · [Visual design system · 视觉设计规范](../docs/design/visual-design-system.md) · [Proof provenance · 证明来源](../docs/provenance.md)

The lightweight CI regenerates and checks the catalogue-derived assets. The optional manually triggered full-build job also regenerates proof and history snapshots; it needs built Lean modules and full Git history. Update these snapshots when their inputs change. The history snapshot reflects committed catalogue revisions and cannot include uncommitted edits.

轻量 CI 检查目录生成的数据。手动选择的完整构建还会重新生成证明与历史快照，需要已构建的 Lean 模块和完整 Git 历史。历史快照记录已提交的目录版本，不包含未提交修改。

### Reading notes · 旁注与概念

Folio notes load on demand. Optional `explained` points to a theory in `explain.json`. Its independent `reviewed` field controls the draft warning. Optional `conceptIds` points to records in `concepts.json`. Edit `concepts/*.toml` to add a stable ID, bilingual names and definitions, optional symbol, unit and independent `reviewed` record, and explicit `theories` and `propositions` links. A proposition also makes the concept visible on its parent folio.

手稿的「旁注与概念」按需读取讲解和概念。讲解和概念分别有独立的审核记录，未审核时显示草稿提示。概念可通过理论或子命题编号关联到手稿，关联不产生前置关系。

<a id="proof-snapshot"></a>

### Proof snapshot · 证明快照

In `interior.gz`, `propositionRoots` maps numbered propositions to Lean declarations. The viewer checks the parent and declaration name before opening a root. Reverse references count only direct uses by numbered roots in this snapshot. Definitions are not expanded, so the graph is not a complete dependency or axiom closure. After catalogue proposition changes, build the relevant Lean sources and run `python3.11 scripts/export_interior.py`, then include the updated snapshot in the change. The lightweight CI checks that its proposition roots match the catalogue.

增删或修改目录中的命题后，先构建相关 Lean 模块，再运行 `python3.11 scripts/export_interior.py` 并一同更新快照，轻量 CI 会检查快照与目录是否一致。定义不会展开，图谱不能用于判断完整依赖或公理闭包。

「查引用」按子编号定位 Lean 声明。只统计快照中已编号证明的直接引用，可能有截断。空列表不表示无人使用。编辑标注的前置关系与这些证明引用分开维护。


The README counts distinct numbered Lean names and directed references between those names. The snapshot also includes unnumbered lemmas and axioms reached within two steps of a selected root. These extra nodes do not enter the README count.

README 统计已编号声明的不同 Lean 名称及其间的有向直接引用。快照还收录从选定声明出发两步内遇到的未编号引理和公理，这些节点不计入上述数字。

After refreshing the snapshot, run these checks from the repository root. 更新快照后，在仓库根目录刷新统计并检查编号映射。

```bash
python3.11 scripts/readme_progress.py
python3.11 -m unittest discover -s tests -p 'test_interior.py'
python3.11 -m unittest discover -s tests -p 'test_concepts.py'
```

The static site keeps browser scripts in `js/`, styles in `css/`, artwork in `assets/` and fonts in `fonts/`. HTML entry points and exported datasets remain at the site root.

网站脚本、样式、插画与字体分别存放在 `js/`、`css/`、`assets/` 和 `fonts/`。HTML 入口与导出的数据仍位于站点根目录。
