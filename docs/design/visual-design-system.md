# Atlas Coelestis · Visual Design System
# 天图视觉设计规范

**Edition II · 第二版**　[设计变量](../../site/css/design.css) · [星图尺度](visual-identity.md#interactive-sky--交互星图) · [来源规范](../provenance.md) · [运行星图](../../site/README.md)

> 宇宙，是一场尚未完成的证明。  
> *The universe is a proof in progress.*

星盘让人看清距离与关联，手稿让人停下来读，源码让人核对论证。三处共享同一套墨色和细线，装饰的密度随阅读深度递减。把最明亮的位置留给当前选中的星，把纸面最安静的位置留给公式。

The chart invites exploration, the notebook rewards close reading, and the source reader supports verification. Reduce ornament at each step. Keep the brightest point for the selected star and the quietest part of the leaf for mathematics.

## 01 · 版本与复用 / Ownership

网页从 [design.css](../../site/css/design.css) 引入颜色、字体与节奏。新组件先复用变量。只有纸面、深色底等明确的阅读环境可以局部重定义前景色。Canvas 在初始化时读取公共色值，避免逐帧查询样式。修改公共变量要同步本页和受影响的视图。新增图例先核对数据含义，再挑颜色。

Load the shared stylesheet before component styles. Scope overrides to their surface. Resolve canvas colours once. Change the specification and the affected views together. A new data encoding needs a documented meaning and a visible key.

### 弦月与四个空间 / The crescent and four spaces

弦月打开黄铜罗盘，中央保留卷首语。四方的方位固定，天穹星图居上，星河年鉴居右，私人书房居下，藏书阁居左。选择空间后，标题下方始终标出当前条目。新增工具归入已有空间，同时收进中英文检索。读者从手稿出发时，沿用同一目录编号。

The crescent opens a compass with the bookplate at its centre. The Atlas sits north, the Almanac east, the Study south and Bibliotheca west. Keep the current catalogue ID visible across spaces. Place new tools in an existing space and include them in bilingual search.

星图用靛蓝留出深度。年鉴用暮紫与琥珀金，横轴表示所引文献出版年，纵向流线只为分开星点。藏书阁用低饱和的赭石与灰蓝，保留旧纸和干笔的痕迹。让书架与穹顶隐入暗处，只在烛光、书页与月窗上提亮。四处停靠点随画面移动。私人书房只呈现一幅案头近景，延续长廊的干笔与月色，每件可点击的物品都配等效的文字入口。减弱动态模式下保留刻度、选中标记和全部操作。

Keep indigo for the sky and violet with amber for the Almanac. Only the horizontal axis encodes publication year. Vertical placement separates stars. Paint the library in muted ochre and slate blue. Keep visible dry brushwork, lose edges in shadow and reserve highlights for candlelight, paper and the moon. Anchor the four stops to the painting. Use the same dry brush and moonlit palette for the close view of the desk. Pair illustrated objects in the Study with text controls. Preserve scales, selection markers and all controls when motion is reduced.

### 一处入口，多种读法 / Related views

读者选定两颗星后，切换对读和追溯共同前提应沿用这对星。实验的两个页签共享同一个模型和参数。项目历史分别保留选中的条目与版次。年鉴总览用横向距离表现年代跨度，按年播放则给每个有记录的年份同样长的时间。切换前应能看出两者的区别。

Use a shared selector when two views read the same pair of theories. Preserve slider values across experiment modes and keep entry and revision choices within Project history. Distinguish elapsed years on the river from equal time per recorded year during playback. Retain searchable names when [combining entrances](navigation-review.md).

### 名字与短注 / Names and glosses

首次引导随读者从星图进入手稿，再到公式。每一步只说明当前的操作，保留跳过或结束按钮。重读入口放在问号内。检查手机横屏下的引导、星图搜索和退出按钮能否各自点到。系统中途开启减少动态效果时，暂停正在自动推进的年份，保留手动选年。

Keep first-visit instructions beside the current task on the chart, in the folio and in the formula view. Offer a way out at each step and replay from **?**. In phone landscape, test the guide, search and exit controls separately. If reduced motion is enabled during playback, pause automatic year changes and keep manual selection available.

标题可以写「理论涟漪」。短注要告诉读者操作和依据，例如「从当前条目出发，逐层查看前置理论或依赖它的理论」。首次出现的生僻名称应配一条可独立理解的解释。区分目录关系、Lean 引用、文献年份与收录时间。涉及外部播放器或本地保存时，说清去处。

Keep the poetic title. Use the gloss to say what readers can do and what evidence they will see. For example, “Compare two theories for shared prerequisites and Lean lemmas.” Explain where a link opens and where personal data stays.

- [工具目录](../../site/js/instruments.js)维护中英文标题、用途和检索文本。[使用说明](../../site/js/guide.js)按空间编排。新增工具要登记所在空间，并检查短注、检索结果与真实操作一致。
- Use the same tool key for the search result, folio and room. Give icon controls accessible names. A short description supplements the name. A painted object must also have a text control.
- 鼠标悬停和键盘聚焦可以阅读，Esc 先收起短注。触屏不要求长按，点 **?** 可以先查阅。检查 320 像素窄屏、中英文长标题、嵌套窗口与放大后的边缘位置。
- Let pointer users move onto a gloss. Hide it on dismissal or navigation. Keep the first tap available for the original action. Verify that the visible guide can be read without hover.

### 工具窗口 / Tool dialogs

[design.css](../../site/css/design.css) 先载入，[surfaces.css](../../site/css/surfaces.css) 在各工具的布局样式之后载入。新建原生 `dialog` 时，为深色仪器选 `atlas-instrument`，为皮装书册选 `atlas-volume`。两者共用黄铜双线框、遮罩、圆形关闭键和标题。将 `h2` 和带 `data-close`、本地化 `aria-label` 的按钮放入直属的 `header`。长题允许换行，在窄屏隐藏题旁装饰。已有工具沿用原来的选择器。

Load [design.css](../../site/css/design.css) first and [surfaces.css](../../site/css/surfaces.css) after individual layouts. Choose `dialog.atlas-instrument` for an instrument or `dialog.atlas-volume` for a bound book. Both provide brass rules, a backdrop, a script title and a circular close button. Place an `h2` and a button with `data-close` and a localized `aria-label` inside the top-level `header`. The side columns stay equal as titles wrap. Existing tools use their original selectors.

| 组件 / Component | 约定 / Use |
|---|---|
| `--brass-frame`, `--night-ground`, `--calf-ground` | 外框和底材由窗口统一决定，布局文件只保留尺寸与滚动方式。 / The dialog owns its frame and ground. Local styles handle dimensions and scrolling. |
| `.atlas-leaf`, `--paper-ground` | 在内页切换为浅色控件与朱批焦点。用纸张底纹时让页边草图避开正文。 / A leaf switches to dark ink and rubric focus. Keep paper sketches outside live text. |
| `.atlas-tabs`, `.atlas-action` | 切换按钮维护 `aria-pressed` 并显示加粗下划线。普通操作使用单线框。 / Mark the active toggle with `aria-pressed` and a heavier rule. Plain actions have a single edge. |
| `--gutter`, `--tool-title` | 从窄屏到桌面，边距 16–32 px，工具题名 28–36 px。 / Gutters range from 16 to 32 px and titles from 28 to 36 px. |

保留原生列表、选择框和滑尺的键盘操作。纸面与夜空各自提供 2 px 的焦点轮廓。窗口只在首次展开时淡入并上移 8 px，减少动态时直接显示。

Keep native keyboard interaction for lists, selects and sliders. Both surfaces provide a 2 px focus ring. Dialogs rise 8 px during the opening fade. Reduced motion opens them immediately.

## 02 · 颜色 / Colour

| CSS token | sRGB | 用途 / Use |
|---|---|---|
| `--sky` | `#081525` | 夜空、源码底色 / deep ground |
| `--ink` | `#101A2E` | 夜间面板底色 / raised surfaces |
| `--starlight` | `#E7EAF0` | 深底正文 / primary text |
| `--faint` | `#A1ACC1` | 深底次要文字 / captions |
| `--brass` | `#C9AE78` | 黄铜中间调、刻度 / brass midtone |
| `--gold` | `#E2C28B` | 可操作文字、焦点 / controls and focus |
| `--patina` | `#75A698` | 氧化铜细节 / patina accents |
| `--ivory` | `#EEE4D1` | 纸面基色、夜间阅读文字 / paper or reading text |
| `--ink-page` | `#182D44` | 纸面蓝黑墨水 / ink on paper |
| `--rubric` | `#823F2C` | 页边批注和校记 / marginal notes |

金色只占小面积。星云只进背景层，正文下方需要稳定底色。以最终合成画面检查对比度，普通文字至少 4.5∶1，大字与关键图形至少 3∶1。颜色之外配合形状、线型、方向或文字。

Use gold sparingly. Check contrast after textures and transparency are applied. Aim for at least 4.5∶1 for body text and 3∶1 for large text and essential graphics. Pair colour with another cue.

## 03 · 字体与尺度 / Type and spacing

| 场景 / Surface | 字体 / Face | 桌面 / 小屏 CSS px |
|---|---|---|
| 图名 / Masthead | Georgia、宋体，常规字重 | 36–40 / 24 |
| 手稿题名 / Folio title | Pinyon Script、马善政，长题缩小并换行 | 38 / 32，长题 30 / 26 |
| 学科名、题签 / Running heads | 马善政、Georgia | 15–16 / 14–16 |
| 手稿正文 / Reading text | Georgia、宋体，短手记可用马善政 | 15–17 / 15–16 |
| 控件说明 / UI | 系统无衬线，目录可用衬线 | 13–15 / 13–15 |
| Lean / Code | `--mono`，禁用连字 / no ligatures | 14–16 / 13–15 |
| 页码与星号 / Folios and IDs | Georgia 斜体、等宽编号 | 11–14 / 11–14 |

正文行高 1.55–1.75，标题 1.1–1.25。间距基准 4 px，常用 8、12、16、24、32。题名允许轻微倾斜。公式用 MathML，源代码保留空格、大小写与 Unicode，禁止用手写字体排程序。中英文分别检查换行，长标识可折行，复制内容不插入换行符。两款随附字体的许可见 [fonts](../../site/fonts)。

Use script for short inscriptions. Keep mathematics and code upright and selectable. Check both languages, especially long English titles, identifiers and narrow Chinese columns. Preserve the original source when copying.

## 04 · 材质和母题 / Material library

| 部件 | 制作约束 / Treatment |
|---|---|
| [弦月](../../site/assets/moon.webp) | 保留月弧、晶格、星尘及 `:= by` 的位置与比例。封皮复用同一张图的亮度蒙版，暗边和磨亮边错开约 1 px。 / Reuse the crescent's silhouette and lettering as one die. |
| 黄铜星盘 | 左上受光、右下压暗，深浅同心细边夹住黄铜中间调。微小刻痕固定在盘上，光源固定在视野中。保持刻度可读。 / Rotate the engraved surface under a stationary light. |
| [旧皮书衣](../../site/assets/notebook-calf.webp) | 沿用深棕犊皮、凸脊、磨损边缘与纸签。封面比例 2∶3，书名落在纸签内。 / Preserve the calfskin, raised cords and label. |
| [帘纹手工纸](../../site/assets/notebook-leaf.webp) | 参考十七世纪私人科学笔记。左边约 12% 留给装订、几何草图与可点批注。正文从 15% 处开始。 / Leave the inner margin free for the gutter and marginalia. |
| [页角藤花](../../site/css/ivy.css) | 只取右上和左下，蓝褐墨色，约占页宽 13–17%。保留题下小花饰，避开翻页与关闭按钮。 / Two small sprays, clear of controls. |
| [星云](../../site/assets/nebula.webp)与[星尘](../../site/assets/galactic-dust.webp) | 低对比，远层移动慢。装饰星不响应点选，聚焦时降低背景亮度。 / Decorative dust has no hit target. |

## 05 · 铜版插图 / Plates

一方向一版，以方向编号为稳定索引，跨学科方向只画一次。取一个有辨识度的结构，例如晶胞、轨道或光路。以长轮廓、短排线和局部点刻产生层次。插图用单色矢量，暗底用旧金，纸面用蓝黑墨，线条在最终尺寸约 0.5–1.2 px。总览时隐去，在靠近或展开手稿时显现。示意图不添加虚构的实验数值、单位、坐标或引文。若将示意图升级为科学图，另附假设、图例和可追溯来源。

Use a single plate per direction ID, including shared directions. Keep one recognizable subject and distinguish its silhouette from hatching. Illustrations are decorative schematics. Quantitative figures need assumptions, legends and sources.

## 06 · 图例和证据 / Evidence

| 图层 | 规则 / Rule |
|---|---|
| 星点 | 状态用形状和文字区分。亮度只引导注意，不能代表学术贡献。 / Pair glyphs with status labels. |
| 星座 | 实线只勾勒轮廓，方向归属参照[路线图](../../ROADMAP.md)。 / Silhouettes follow the map layout. |
| 目录关系 | 前置冰蓝短虚线，后续金色点划线，推广薄荷实线，近似淡红点线，等价淡紫双线。箭头按推导顺序，等价无向。 / Provide labels and direction in [branches.js](../../site/js/branches.js). |
| 收藏与寻径 | 收藏连线表示收藏顺序。寻径可双向经过目录关系。 / Neither establishes a proof dependency. |
| 年代 | 采用有出处的文献年份并标明口径。未核年份留空。 / A bibliography date does not establish priority. |
| 证明 | 并列展示覆盖程度、贡献类型与上游改动。声明、目录联系、源码文本匹配、Lean 内核依赖分别说明。 / Keep statements, curated links, textual matches and kernel evidence distinct. |

## 07 · 时间与手势 / Motion

| 行为 | 时长 / Duration | 约束 |
|---|---|---|
| 悬停与焦点 | 160 ms · `--focus-time` | 指向即响应，焦点始终可见 |
| 面板进入 | 320 ms · `--reveal-time` | 小幅淡入，移动不超过 12 px |
| 翻页 | 560 ms · `--turn-time` | 以书脊为轴，纸面弯曲，阴影随页走 |
| 镜头聚焦 | 480–950 ms | 随距离变化，用户拖动即中断 |
| 星河年鉴 / The Celestial Almanac | 5 秒起，每跨一行增加 0.8 秒 / 5 s + 0.8 s per row crossed | 只移动枝线上光点，文字固定。可暂停，减少动态时保留静态枝线。 / Keep text still. Pause or hide moving light under reduced motion. |
| 静观 | 慢速连续 | 可暂停，退出恢复导航 |

默认缓出曲线为 `cubic-bezier(.2,.65,.25,1)`。外圈旋转，盘内平移，双指及滚轮缩放。系统启用减少动态时，停止惯性、闪烁、视差、自动播放和翻页形变，直接切换到终态。保留选择、返回和手动时间轴。

Rim drag rotates. Interior drag pans. Pinch or wheel zooms. Respect reduced motion in CSS, canvas and script. Keep every action available without animation.

## 08 · 提交前验收 / Review before handoff

- [ ] 检查 1280×800、390×844 和窄屏横向布局。重要触控目标以 40–44 px 为设计目标，密集星点提供搜索和目录替代。 / Check desktop, phone and short landscape views.
- [ ] 检查中文、英文、长题名、无依赖、仅陈述和多来源条目。封面、四角和公式不得被遮挡。 / Exercise long titles, missing data and several sources.
- [ ] 键盘能进入、操作和退出。Escape 每次只关最上层，关闭后恢复焦点。触屏不依赖悬停。 / Check keyboard, touch and focus restoration.
- [ ] 验证正常动画与减少动态。确认静观可暂停，转盘后点选仍准确，翻页不丢收藏和来源。 / Test both motion preferences.
- [ ] 跑 `python3.11 scripts/export_sky.py`，检查浏览器控制台、资源加载和源码跳转。改目录另跑 `python3.11 scripts/check_catalog.py`。 / Regenerate the catalogue view and check the console.
- [ ] 评审附总览、手稿和本次改变的局部截图，注明未验证的设备或数据。 / Attach representative captures and state verification limits.
