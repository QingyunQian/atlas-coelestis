# Visual identity · 视觉构想

<img src="../assets/atlas-coelestis-lean.png" width="540" alt="弦月、晶格与从 := by 散开的星尘。 A crescent, a crystal lattice and stardust trailing from := by.">

*宇宙，是一场尚未完成的证明。*

*The universe is a proof in progress.*

月弧左下，经纬线渐渐织成晶格。在 Lean 里，写下 `:= by`，便可以开始逐步证明一个定理。在这幅图里，接着写下去的是满天繁星。

Low on the left, the lines of the chart weave into a crystal lattice. In Lean, `:= by` opens a tactic proof. Here the stars pick up where the writing leaves off.

[原图 · Full plate](../assets/atlas-coelestis-lean.png) · [早期刻线稿 · Earlier engraving](../assets/atlas-coelestis-engraving.png)

## Motif · 母题

- **Stars / 星辰**：individual ideas and theorems; not every star implies a completed proof. 星代表思想或定理，但亮起并不自动意味着证明已经完成。
- **Fine lines / 细线**：relationships worth tracing. A visual connection is an invitation to inspect its meaning, not evidence of a formal dependency. 连线邀请人们追问关系，其本身不是形式依赖的证据。
- **The celestial chart / 天图**：a frame for discovery, rather than a literal map of the physical universe. 天图是探索的框架，而非真实宇宙的地图。

## Visual design system · 视觉设计规范

[Design system · 正式规范](visual-design-system.md) · [CSS tokens · 样式变量](../../site/css/design.css)

Follow the design system for typography, materials, engraving and motion. This note defines the map geometry and scale.

字体、材质、插图与动效以正式规范为准。下文记录星盘的几何和阅读尺度。

## Interactive sky · 交互星图

The [star map](../../site/README.md) places shared directions between neighbouring fields. Directions shared by all three fields surround the compass rose. A dotted circle marks a direction awaiting a catalogue. Solid lines trace constellation shapes. Dashed links on selection show curated catalogue dependencies.

[星图](../../site/README.md)将跨学科方向放在相邻学科的交界处，三门学科共用的方向环绕中央罗盘。虚线圈代表尚未编写理论清单的方向。实线勾勒星座形状，选中星点后出现的虚线表示人工整理的目录依赖。

### Scale and field size · 星盘尺度与分区

The angles allocate space for labels and exploration. They stay fixed while browsing. A large sector carries no claim about the importance, size or proof coverage of a field. The area percentages below refer to the outer band, with the shared centre excluded.

扇区按阅读空间分配，浏览时保持稳定。材料科学的独占方向较少，许多方向与化学、物理共用，因此给它留出较窄的扇区。下表的比例只计算公共中心以外的环带。学科的重要性、理论数量和证明进度均不能由面积推断。

| Field / 学科 | Arc / 圆心角 | Outer band / 外环占比 | Clockwise from right / 从正右顺时针 |
|---|---:|---:|---|
| Chemistry / 化学 | 165° | 45.8% | 85° → 250° |
| Physics / 物理 | 130° | 36.1% | 250° → 380° |
| Materials science / 材料科学 | 65° | 18.1% | 20° → 85° |

380° wraps to 20°. Layout angles start at the right. The engraved scale starts at the top. The map radius is 1,580 layout units. The eight shared foundations follow the central dust lane. Directions shared by two fields scatter across a curved transition zone. The sector angles guide placement without drawing borders. See [field assignments](../../ROADMAP.md#map-index-and-provenance).

布局从正右起算，380° 与 20° 重合。盘面刻度从正上方起算。星盘半径为 1,580 个布局单位，八个三科共用方向沿中央星尘带错落分布，双学科方向散落在弯曲的过渡带中。扇区角度只用于定位，盘面不画分界线。具体归属见[路线图](../../ROADMAP.md#map-index-and-provenance)。

### Zoom and detail · 缩放与信息层次

The design takes inspiration from [HiPS in Aladin Lite](https://aladin.cds.unistra.fr/hips/), where zooming reveals finer detail. This atlas currently scales a single catalogue in the browser. The scale factor `k` measures CSS pixels per layout unit. The initial view fits the window, so `k = 1` is independent of the initial zoom.

借鉴 Aladin Lite 逐级呈现细节的方式，星图在浏览器中缩放同一份目录。下表的 `k` 表示每个布局单位对应的 CSS 像素数。全图会随窗口大小调整，手机和桌面的起始尺度可以不同。

| View / 视野 | Current behaviour / 当前行为 |
|---|---|
| Overview / 总览 · k < 0.15 | Direction numbers, stars and dotted outlines / 方向编号、星点与虚线轮廓 |
| Fields / 学科 · 0.15 ≤ k < 0.35 | Names up to 114 CSS px wide, otherwise numbers / 显示宽度不超过 114 像素的名称，长名称用编号 |
| Constellations / 星座 · k ≥ 0.35 | Full names where space permits / 空间允许时显示完整方向名 |
| Close view / 近景 · k ≥ 1.5 | Catalogue IDs appear beside stars / 星点旁显示理论编号 |
| Theory / 理论 · select a star / 点选星点 | Status, setting, available sources and curated links / 显示状态、数学设定、已有来源和人工整理的依赖 |

At every scale, a label that would cover a star, a previous label or the rim falls back to its number, then disappears if necessary. Search and field menus remain available. Manual zoom spans 0.075–8. The buttons multiply or divide the scale by 1.5.

各级视野都优先避让星点、已显示的标签和盘沿。名称放不下时改用编号，编号仍有冲突时隐藏。可以随时通过搜索或学科目录找到该方向。手动缩放范围为 0.075–8，按钮每次放大或缩小 1.5 倍。

### The Celestial Almanac · 星河年鉴

The winding stream orders entries by earliest cited year. Blue and gold branches connect the focus to its immediate prerequisites and dependents. Light travels in dependency order. Both banks share one chronology. On narrow screens, the text moves to one bank.

星河按所引文献的最早出版年向下展开。冰蓝与金色枝线把本篇与直接前置、直接后续相连。流光沿依赖方向行进，可能逆着年代而上。两岸共用一条时间轴，窄屏将文字收至一岸。

### From the leaf to Lean · 从手稿到源码

The [reading guide](../../site/README.md) follows the theory from a handwritten plate to its complete source where available. Keep manuscript excerpts, source-text jumps and catalogue links visually distinct. A graph derived from Lean proof terms remains future work.

[阅读指南](../../site/README.md)介绍如何从手稿图版进入已有的完整源码。手稿节选、文件内文本跳转与目录关系各有标识。从 Lean 证明项提取依赖图仍是后续工作。

### Night sky · 夜空

The ✧ control hides navigation. Escape or ↩ restores it. Gold marks the active constellation and rings pick out related catalogue stars. The engraved curves and background nebula carry no data.

点按 ✧ 收起导航，按 Escape 或点按 ↩ 恢复。金色光晕标出当前星座，光环标出与所选理论有关的星点。星云与盘面经纬线只作装饰。
