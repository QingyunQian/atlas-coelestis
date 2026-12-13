# Theatrum Coeleste · 天穹剧场

*An immersive atlas of the physical sciences.*

从观象台抬头，星座指向理论。走近一颗星，读者能翻到一页手稿，再从一行公式追到它所依赖的证明。

**工程状态**　P0 已接入二维星图。P1–P3 是后续提案。天穹剧场是扩展的工作名。当前版本没有三维渲染器、头显入口或多人服务。

**Engineering status**　P0 connects the existing chart to a device-independent scene interface. Desktop 3D, WebXR and walkable rooms remain proposals. The working title applies to this extension only.

## 01 · 从星图到场景 / Scene contract

| 层 | 责任 | 边界 |
|---|---|---|
| [sky.json](../../site/sky.json) | 目录导出的理论、来源、命题与关系 | 编号随目录维护。坐标不写回目录 |
| [Atlas.graph](../../site/js/atlas.js) | 有类型的理论邻接表和路径 | 方向、类型取自目录 |
| [AtlasLayout.compute](../../site/js/layout.js) | 在传入对象上计算星位、方向中心、星座轮廓和星尘 | 给定相同内容与顺序，得到相同布局。需要保留原数据时先复制 |
| [AtlasSpatial.create](../../site/js/spatial.js) | 构造节点与关系快照，解析身份，分派操作 | 无 DOM、Canvas、鼠标或头显依赖 |
| [二维适配器](../../site/index.html) | 处理镜头、手稿、焦点和来源链接 | 仅这一层了解当前页面控件 |

按顺序加载 `atlas.js`、`layout.js`、`spatial.js`。下面的函数接收已解析的目录和一个设备自己的阅读器。三个回调均接收同一格式的定位记录。

Load the three classic scripts in the order above. Pass parsed catalogue data and the renderer's own handlers. A renderer can also consume just the snapshot with no callbacks.

```js
function makeScene(data, reader) {
  const {stars, graph} = AtlasLayout.compute(structuredClone(data));
  return AtlasSpatial.create({
    stars, graph,
    select: target => reader.select(target),
    focus: target => reader.focus(target),
    open: target => reader.open(target)
  });
}
```

星图初始化完成后可以直接使用已有实例。避免在逐帧渲染中重建布局。

```js
const scene = window.atlasScene;
scene.resolve("QM-02.2");
// {theoryId: "QM-02", propositionId: "QM-02.2",
//  lean: "Coelestis.QuantumFoundations.rayleigh_ritz_attained"}
scene.dispatch("focus", "SS-01");
scene.dispatch("open", "QM-02.2");
```

| 成员 / Member | 约定 / Contract |
|---|---|
| `nodes` | One record per theory · 每个理论一个 `{id,x,y,z,dir,status}`。原点在盘心，x 向右，y 向下，单位为星盘布局单位。保留传入的 z，缺省为 0。当前没有深度语义 |
| `edges` | Unique catalogue triples · 去重的 `{from,to,type}`，保留目录方向。类型为 `depends`、`generalizes`、`approximates`、`equivalent` |
| `resolve(key)` | Exact identity · 精确匹配理论编号、有效子命题编号或其已登记的 Lean 声明原名。返回 `{theoryId,propositionId,lean}`。理论级结果后两项为 `null`。未知或歧义键返回 `null` |
| `dispatch(action,key)` | Returns true on invocation · 成功调用处理器返回 `true`。未知操作、缺少处理器或无法唯一定位时返回 `false`，不改变视图 |

**二维行为**　`focus` 只移动镜头，保留当前阅读选择。`select` 在原视角打开手稿。`open` 打开手稿并取景。后两者收到子命题时将焦点移到相应源码链接，读者自行决定是否打开源码。链接参数 `?lang=zh&star=QM-02.2` 也走这条路径。生成链接请用 URLSearchParams 编码键名和值。

**Identity and scope**　Use catalogue IDs for bookmarks. Node coordinates describe the initial chart, independent of pan, drift and camera rotation. Child propositions share the parent star. Only explicit proposition declarations are indexed. Never infer a Lean name from a file path. Rebuild the snapshot when replacing the catalogue or changing the base layout.

## 02 · 科学边界 / Scientific fidelity

- 星距、星座轮廓和星尘服务于辨识。两颗星靠近不表示命题相似、相互依赖或同样可靠。
- 目录中 A `depends` B 表示 A 依赖 B。即使读者沿反方向探索，也要保留这条边的原意。
- P0 只导出理论边。未来「走进证明」应分层展示命题的人工前置关系和编译后提取的 Lean 引用，分别提供证据来源。缺少数据的层保持空白，禁止从父条目复制关系或审核状态。
- 以 QM-02 为例，下界与下界可达性共享一个理论入口，各有自己的编号和源码。仅凭同属一页手稿无法推断两者的证明依赖。
- 沿用[视觉设计规范](visual-design-system.md)的纸张、黄铜与手绘版画。用形状、方向标记和文字辅助颜色编码，提供静止阅读模式。

## 03 · 下一阶段 / Delivery plan

| 阶段 | 实施范围 | 进入下一阶段前的验证 |
|---|---|---|
| P1 · Desktop 3D | 候选方案为按需加载 Three.js。先做可旋转的星盘，再试验有图例的深度布局。由渲染器把盘面单位转换到场景坐标 | 二维首次加载不请求三维资源。切换时保留编号与语言。无 WebGL 时仍能读同一条目。验证键盘操作、标签遮挡与减少动态效果 |
| P2 · WebXR | 先做坐姿观星。检测沉浸能力，用户主动进入。射线命中节点后按编号分派。退出时释放资源并恢复阅读位置 | 在 HTTPS 预览环境记录头显、浏览器版本、帧时间和文字可读性。测试不支持、拒绝授权、中断、重新进入与正常退出。模拟器结果与真机结果分开记录 |
| P3 · Rooms | 观象台连接天穹星图、星河年鉴、藏书阁和私人书房。先验证一张书桌、一册手稿和一条返回星图的路径 | 四空间共享同一定位记录。年鉴区分发表与入库时间。私人笔记默认留在本地。多人协作另立工程评审 |

**首次原型验收路径**　从星图选择一条理论，进入带编号的命题，核对源码，再返回原星位。另选无 Lean 来源的条目，确认仍能阅读且不会出现虚构的证明入口。P1 完成后再评估引入 XR 依赖和设备采购。P0 沿用静态发布流程。

## 04 · 回归检查 / Verification

在仓库根目录运行，使用 Python 3.11 和 Node.js 18 或更新版本。空间测试仅用 Node 内置模块。

```sh
bash scripts/check.sh
node tests/frontend/test_spatial.cjs
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

打开[中文命题直达链接](http://127.0.0.1:8731/?lang=zh&star=QM-02.2)，确认手稿定位到第二条命题，点击后可读对应的 Lean 声明。再打开[英文理论页](http://127.0.0.1:8731/?lang=en&star=SS-01)，验证缩放、旋转、搜索与退出。检查桌面和窄屏的控制台错误。直接双击 HTML 文件无法可靠加载目录。
