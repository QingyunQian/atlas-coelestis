# 重点命题的文献对读与反例

这份笔记区分三种证据。**原文**指查看了论文正文的相关部分，**摘要**只支持摘要明确写出的范围，**参照**指教材、综述或后续研究。没有单列对读的记录以目录设定和 Lean 源码为准。文献链接说明比较依据，不构成作者认可、证明验收或人工签署。

## 从一个命题能读出多少

| 编号 | 对读依据 | 预审意见 |
|---|---|---|
| QM-02.1、.2 | [密歇根大学讲义，第 5 页，参照](https://websites.umich.edu/mmustata/Slides_Lecture12_565.pdf#page=5) | 有限厄米矩阵的最小本征值是 Rayleigh 商的最小值。两条声明分别处理非零向量的下界与单位向量上的取等。未对照 Ritz 1909 年原文，也没有据此宣称连续算子必有基态。 |
| QM-14.1、.2 | [Simon 综述，定理 11.8，参照](https://math.caltech.edu/SimonPapers/R62.pdf#page=11) | 一般 HVZ 表述要考虑不同的团簇分解和阈值。这里固定核位置，分别处理无置换约束与反对称扇区。应先明确态空间再比较剥离阈值。 |
| MB-10.1–.4 | [Altunbulak 与 Klyachko，定理 2，原文](https://arxiv.org/pdf/0802.0918) | 原文以表示论条件描述占据数约束。目录已覆盖一粒子两模式、至多七轨道的正粒子数填充、任意有限维的双粒子与双空穴情形。要宣称一般定理，还须核对全部测试不等式的定义与适用维数。 |
| MF-02.1、.2 | [Lieb 1981，摘要](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.46.457) · [轨道变分推导，附录 A，参照](https://arxiv.org/pdf/2004.04174#page=10) | 从一般密度矩阵选出能量不升的投影、证明极小值可达、求驻点方程是三个问题。[同库另一声明](../../vendor/lean_dft/QM/ManyBody/HartreeFockAufbau.lean#L402)从极小化条件推出与转置投影的对易关系。还要区分极小点和任意驻点。 |
| DF-09.1 | [Perdew 与 Sun 2022，摘要](https://ems.press/books/standalone/236/4526) | 摘要区分两电子基态的界及向全部自旋非极化电子基态推广的猜想。Lean 使用单自旋轨道族和极化 LDA 常数。[本条](../../vendor/FormalChem/Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean#L57)的系数是 ≤6/5，[相邻定理](../../vendor/FormalChem/Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean#L44)给出 1.1991668。若写成增强因子之比，还须确认分母有限且非零，并对齐自旋归一化。 |
| DF-13.1 | [Frank 等，A.3 与第 V 节，后续研究原文](https://arxiv.org/pdf/0705.1587) | 文中区分一般电子数的下界问题与双电子结论。Lean 中 Z≥933035176847，且先给定[抽象模型和证书](../../vendor/FormalChem/Conjectures/MullerQ2Atomic/MullerQ2NeonContinuum.lean#L1006)。在真实连续模型满足这些字段前，不能将条件性反向能差用作实际原子的反例。 |
| DF-15.1、.2 | [Runge 与 Gross 1984，摘要](https://link.aps.org/doi/10.1103/PhysRevLett.52.997) · [Farzanehpour 与 Tokatly，定理 1，原文](https://arxiv.org/pdf/1206.6267#page=4) | 与编码最接近的是格点论文定理 1(i)。初态须匹配密度和初始变化率，并排除常数规范外的额外零模。Lean 在零和规范下给出初时刻附近的解与唯一性。定理 1(ii) 的延拓判据需另查，也不能由局部结果推出连续空间的 Runge–Gross 定理。 |
| SM-12.1、.2 | [Jarzynski，式 (2)–(3)，原文](https://arxiv.org/pdf/cond-mat/9610209#page=3) | 原文讨论热平衡初态、控制参数切换及轨道功。.1 使用有限协议求和，.2 则把[加权正向测度等式](../../vendor/CrooksJarzynskiLean/CrooksJarzynski/MeasureProtocol.lean#L45)作为前提。要用于特定动力学，必须另证这个测度等式。 |
| SM-13.1 | [Crooks 1999，式 (5) 及讨论，原文](https://threeplusone.com/pubs/Crooks1999a.pdf) | 对照微观可逆性与库中的逐步平衡。当前声明是路径权重的乘法等式，反向权重为零时不能直接相除。[功分布形式](../../vendor/CrooksJarzynskiLean/CrooksJarzynski/TimeReversal.lean#L520)另有声明。 |
| KN-04.1 | [Yu 博士论文，Wegscheider 条件，参照](https://pollyyu.web.illinois.edu/manuscripts/PhD_thesis.pdf#page=40) | 核对的是实化学计量循环上的对数平衡常数约束。Lean 指定正逆反应配对，结论是存在正的逐通道详细平衡状态。将同一复合物对之间的多条通道合并时需再核对定义。 |
| MD-10.1、.2 | [Wales 与 Doye，摘要](https://arxiv.org/abs/cond-mat/9803344) | 论文报告势能面搜索得到的最低已知结构。搜索结果不能代替排除其他构型的证书。.1 假设了分离和排除条件，.2 对一般能量与维数给出拼装推论，尚须具体化能量、粒子数和局部 Hessian 证书。 |

## 从实验语言回到形式化定义

| 编号 | 对读依据 | 预审意见 |
|---|---|---|
| EC-01.1 | [电极动力学教材，第 17 页，参照](https://catalogimages.wiley.com/images/db/pdf/9781118183656.excerpt.pdf#page=17) | Butler–Volmer 通常描述净电流与过电位的关系。[本条](../../vendor/FormalChem/ChemPaperLib/Electrochemistry/ButlerVolmer.lean#L21)化简两个已定义指数速率的比。物理解释要说明反向速率非零，净电流还需正反贡献之差与换算因子。 |
| EC-03.1、.2 | [Shinagawa 等，论文摘要](https://www.nature.com/articles/srep13801) | 原文讨论覆盖度对斜率解释的影响。.1 给四个靶值的任意精度逼近，见证点可以不同。.2 构造特定电流完全相同而覆盖度不同的模型对。不能把四个近似碰撞都写成精确相等，也不能把形式化构造全部归给原文。 |
| SP-07.1 | [IUPAC Gold Book，参照](https://goldbook.iupac.org/terms/view/FT07381) | 临界半径处转移与自发衰减等可能。Lean 从[已定义的效率函数](../../vendor/PhotoLean/PhotoLean/Forster/Basic.lean#L61)得到半效率，不能倒推已由微观电偶极模型推导六次方距离律。 |
| QI-04.1、.2 | [CHSH 原文，式 (1a)](https://informationphilosopher.com/solutions/scientists/bell/CHSH.pdf#page=1) | 令 Alice 的设置 0、1 对应 b′、a，Bob 的设置 0、1 对应 b、c。原式给出 E₀₀ + E₀₁ + ∣E₁₀ − E₁₁∣ ≤ 2，因此 S ≤ 2。原文对隐变量分布积分，Lean-QIT 的 [IsLocal](../../vendor/Lean-QIT/QIT/Nonlocality/Bell.lean#L127) 采用有限凸组合。[QI-04.1](../../vendor/Lean-QIT/QIT/Nonlocality/Bell.lean#L352) 给出单侧界，[QI-04.2](../../Coelestis/QuantumInformation/CHSH.lean#L33) 对确定性策略翻转 Alice 的输出，再取加权平均得到下界。未形式化原文从探测计数率到关联量的转换。 |
| QI-11.1 | [Lean-QIT 的量子实现](../../vendor/Lean-QIT/QIT/Nonlocality/Tsirelson.lean#L749) | [Lean 测试](../../CoelestisTest/QuantumInformation/CHSH.lean) 核对两种表达式。若行为表逐项等于某个有限维量子实现的联合概率，则其 S 与该实现的 chshValue 相等，故 S ≤ 2√2。此处没有假设局域性，也未从局域界推出量子界。 |
| QI-11.2、.3 | [本库证明](../../Coelestis/QuantumInformation/Tsirelson.lean) 与 [Lean-QIT 的 PR 盒](../../vendor/Lean-QIT/QIT/Nonlocality/Bell.lean) | 双侧界的下界来自同时取反 Alice 的两个厄米压缩算子。PR 盒的无信号性和 S = 4 已由 Lean-QIT 证明。本库由 4 > 2√2 排除其有限维量子实现。这里核对的是形式化定义与推导，尚未逐项对读原论文。 |
| QI-11.4 | [单态与泡利矩阵](../../vendor/Lean-QIT/QIT/Nonlocality/TwoQubit.lean) 和 [本库构造](../../Coelestis/QuantumInformation/Tsirelson.lean) | 通过投影 (I ± A)/2 构造二元测量，逐项计算四个关联量并得到 S = 2√2。可达性独立于上界证明。[测试](../../CoelestisTest/QuantumInformation/Tsirelson.lean) 将两者合并为最大值命题，并排除局域模型。未核对原论文的等号条件。 |
| QI-08.1 | [Lieb 与 Ruskai，定理 2 及第 II、IV 节，原文](https://www.numdam.org/article/RCP25_1973__19__A5_0.pdf#page=4) | 三方约化的排列与 S₁₂₃+S₂≤S₁₂+S₂₃ 相符。Lean 使用有限指标的矩阵态，原文另有无限维推广，应分开记录。 |
| SS-01.1–.3 | [Bragg 父子 1913，原文](https://chair.itp.ac.ru/biblio/papers/ClassicPapersSeminar/Bragg1913a.pdf#page=9) · [IUCr 倒格定义，参照](https://dictionary.iucr.org/Reciprocal_lattice) | 先核对倒格基是否含 2π。标量 Bragg 式与散射矢量模长关系的代数等价，和三维衍射矢量落在倒格点上的条件，分别需要标量推导与方向信息。相位整倍数也不保证结构因子非零。 |
| BS-14.1 | [Benzi 等，摘要，参照](https://arxiv.org/abs/1203.3953) | 具体对象是有限维、有限跃迁范围且谱有隙的厄米矩阵投影。核对常数只依赖谱界、能隙和作用范围的量词，避免推广到任意无隙金属。 |
| PS-04.1 | [二维方格自避行走渐近式的讨论，参照](https://arxiv.org/pdf/1011.6195#page=1) | 对照的是步数增长的幂次 11/32。这里的 Lean 代码定义了一个渐近猜想，没有给出证明。 |

## 两个可以直接复算的边界

**EC-06.1**　[上游文件](../../vendor/FormalChem/ComparatorChallenges/NernstPlanckEquilibrium.lean#L43)将一般结论写为 Prop。令 L=κ=z=1、φ(x)=x、c(x)=exp(−x)，则 c′=−c 且两端浓度不同，足以说明前提能同时满足。要得到任意可微势下的结论，还需对任意解证明 c(x)exp(κzφ(x)) 在区间上导数为零并使用端点值。

**AC-14.1、.2**　取 G>0、k=Λ=p=0，令 a(t)=t^(2/3)、ρ(t)=1/(6πGt²)，只考虑 1<t<3。由[库中两条 Friedmann 方程](../../vendor/Lightlike/Lightlike/Cosmology/FLRW.lean#L62)，两边分别等于 4/(9t²) 与 −2/(9t²)。解在该区间膨胀，左端尺度因子却趋于 1。对 t₀=2，区间已经历时间为 1，Hubble 时间为 3。这个例子满足时间上界，说明任取的区间左端不一定是奇点。要把左端解释成宇宙起点，需另处理可延拓性。
