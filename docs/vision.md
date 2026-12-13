<a id="chinese"></a>

# 天穹图谱 · 来路与远方

[English](#english)　·　[研究路线图](../ROADMAP.md)　·　[回到星图](../README.zh-CN.md)

> 我们的征途是星辰大海。

我常想，一粒盐里，藏着多少人的一生？

有人在暗室里等一张底片显影，有人用一生研究晶体的对称性。许多年后，一个学生翻开书，在半页纸上读完了他们的相遇。书页的空白处，恰好还够写下一个问题。

我想把天穹图谱编成这样一部可以续写的书。它有两桩心愿，**整理前人留下的工作，也为后来的人开辟一条路。**

在 AI 时代，这两桩心愿也成了我时常追问的两个问题。

> **当 AI 已经能够攻克人类数学研究的前沿难题，我们如何让物质科学也具备同样严谨、可验证、可继承的知识基础？**
>
> **又如何保证下一代科学家仍然能够理解和创造这些知识？**

## 一　把来路一一拾起

我希望尽可能完整地整理人类在物质科学中已经提出的理论，循着论文、专著和代码，找到每一项结果的来处。谁提出了问题，谁给出了证明，谁又在多年后把它写成了机器可以核查的语言？这些人的工作，都应当在图谱里留下名字。

**我们的长期目标，是把已有的物质科学理论逐一用 Lean 形式化。** 眼下就从[目录](../catalog/)里已经点亮或仍然暗着的星开始。每一条理论都值得问到底，哪怕它早已写进教科书。

一条理论往往需要许多命题才能说清。我们要写出它研究的对象，给出定义，逐项列明物理假设与数学条件，再把核心结论分解成可以独立核查的命题。已有的形式化成果，核对版本与范围后尽量复用，保留作者、出处和许可。没有人写过的部分，就从缺少的第一个定义或引理开始，亲手把证明补上。

譬如，给定一个有限维厄米算符，任取一个非零试探态，它的能量期望能低过最小本征值吗？如果不能，有没有一个态恰好取到这个下界？在图谱里，这两个问题分别有了名字，[QM-02.1](../Coelestis/QuantumFoundations/Variational.lean#L26) 和 [QM-02.2](../Coelestis/QuantumFoundations/Variational.lean#L33)。再往前走到无限维，能量下确界是否仍由某个态取到？这一问要另立条件，另写证明。

## 二　向还没有航线的地方去

把散落的证明放在一起，有时会看见学科缝隙里的问题。两篇论文用了不同的语言，究竟在哪些条件下说的是同一件事？一条推导里习以为常的假设，拿掉之后，结论还能走多远？

我希望我们会沿着这些问题，寻找更弱的假设、更一般的定理，也寻找推翻直觉的反例。也许有一天，图谱上会出现一颗星，它所对应的命题，正是有人读着这张图时第一次写下的。

我们会把猜想、待证命题和已经核查的证明分别记录。提出新结果时，还要追查已有文献，说明它比已知结论多走了哪一步。Lean 可以检验证明，判断一项发现是否新颖、模型是否合乎自然，仍要回到文献、同行与实验中去。

## 三　让每一步都可以重走

| 我们要做的事 | 读者应当能核对什么 |
|---|---|
| 形式化已有理论，发展新的结果 | 在明确的模型与范围内，核心命题有哪些，哪些已通过 Lean 检查，哪些只证明了特例，还缺哪一步。 |
| 编纂开放数据库 | 从稳定的命题编号追到文献、原作者、上游版本和 Lean 声明，分清复用、封装、推广与独立证明。 |
| 绘制知识图谱 | 看出一条线表示证明直接引用、理论上的前置关系，还是共同使用了一个概念。若声称两种表述等价，还能找到等价所需的条件与证据。 |
| 让人能够学习，也能参与 | 从双语讲解和例子走到原始命题，读到适用边界、尚待审核的地方，以及自己可以着手解决的问题。 |

我们只在**写明的范围内**谈一项理论的形式化是否完成。这个范围内的核心结论要有可核查的证明，命题与科学原意的对应要有人对照来源审阅。两项进度分别记录。一个辅助引理、一段数值演示或一条书目，都有各自的价值，也都不能代替这两项工作。

<a id="learning-zh"></a>

## 四　一个年轻人怎样学会做研究？

我有时会担心，将来我们会把那些最适合交给初学者的工作，一件一件地交给 AI。查一篇原文，重做一段推导，弄清两本书上的公式为什么差了一个负号。等到有一天，我们希望一个年轻人能独立判断一项研究是否可信，她曾在哪里练习过这样的判断？

我想起开头那个在页边写字的学生。假如她请 AI 解释变分原理，读到这样一句话：「因此，存在唯一的基态。」她把「唯一」圈了起来。

*我看见你证明了存在。唯一，是在哪一步证明的？*

她可以先合上答案，在纸上写一个二阶零矩阵。若把它当作哈密顿量，两个相互正交的单位向量都有最低能量零。她再翻回 [QM-02.2](../Coelestis/QuantumFoundations/Variational.lean#L33)，发现原来的命题只说，至少有一个态能取到这个下界。现在她有了自己的问题：要添上什么条件，基态才会唯一？两个向量若只差一个整体相位，该算作几个物理态？

我希望，哪怕这个例子早已写进了许多教科书，她也有机会享受亲手找到它的那一刻。也希望做导师的人，在她拿着那张纸来时，愿意先听她把理由讲完。

这也是我想为年轻研究者留在星图里的空间。她可以借助 AI 寻找线索，循着出处读原文，用 Lean 核查自己的推导，再把发现的疏漏、一个反例或一条新证明交给同行审阅。等到下一位读者翻开修订过的这一页，我希望他能看到她的名字，也能找到足够的理由，亲自判断她说得对不对。

[研究路线图](../ROADMAP.md)记下我们想走的地方，[编纂进度](../README.zh-CN.md#evidence)记下我们已经走到哪里，[贡献指南](../CONTRIBUTING.md)说明怎样添上下一步。

愿后来翻开这一页的人，既能认出前人的笔迹，也能找到一处留给自己的空白。

---

<a id="english"></a>

# Atlas Coelestis · Where we came from, where we might go

[中文](#chinese) · [Research roadmap](../ROADMAP.md) · [Return to the atlas](../README.md)

> Our course is set for the stars and the open sea.

I often wonder how many lifetimes lie hidden in a grain of salt.

Someone waited in a darkroom for an image to appear. Someone else spent a lifetime studying the symmetries of crystals. Years later, a student opens a book and reads, in half a page, where those lives crossed. There is just enough room in the margin for a question.

I want Atlas Coelestis to be a book that others can keep writing. It has two ambitions, **to gather the work of those who came before us and to open new paths for those who follow.**

In the age of AI, I keep coming back to two questions.

> **Now that AI can solve problems at the frontiers of mathematics, how can we build an equally rigorous body of knowledge for the physical sciences that others can verify and build on?**
>
> **And how can we ensure that the next generation of scientists can still understand that knowledge and make discoveries of their own?**

## I · Recovering the paths behind us

I want to trace as much of the accumulated knowledge of the physical sciences as we can through papers, books and code. Who posed the question? Who proved the result? Who translated it, perhaps decades later, into a language a machine could check? Each deserves a place in the record.

**Our long-term aim is to formalize the existing theories of the physical sciences in Lean, one by one.** We begin with the theories already in the [catalogue](../catalog/), including those that have yet to acquire a single proof. Even a familiar textbook result deserves a full account.

A theory usually takes many propositions to express. We define its objects, spell out the physical assumptions and mathematical hypotheses, and separate the central claims into statements that can be checked individually. Where a formalization exists, we check its version and scope, reuse it where possible, and preserve authorship, provenance and licensing. Where a proof is missing, our own work begins with the first definition or lemma we need.

Take a finite-dimensional Hermitian operator. Can the energy expectation of a nonzero trial state fall below the smallest eigenvalue? If it cannot, does some state attain that bound? These questions have separate addresses in the atlas, [QM-02.1](../Coelestis/QuantumFoundations/Variational.lean#L26) and [QM-02.2](../Coelestis/QuantumFoundations/Variational.lean#L33). In infinite dimensions, is the infimum still attained? That question deserves its own hypotheses and proof.

## II · Sailing beyond the chart

When proofs from different fields sit side by side, new questions can emerge. Under what conditions do two papers written in different mathematical languages say the same thing? How much of a conclusion survives if we remove a familiar assumption?

I hope we will follow such questions to weaker hypotheses, more general theorems and counterexamples that overturn our intuitions. Perhaps one day a star will mark a proposition first conceived by someone reading this very chart.

We will distinguish conjectures, statements awaiting proof and checked proofs. A claim of novelty also calls for a search of the literature and a precise account of what the result adds. Lean can check a derivation. Questions of originality and physical adequacy take us back to the literature, to other scientists and to experiment.

## III · Leaving a path others can retrace

| Aim | What a reader should be able to check |
|---|---|
| Formalize established theories and develop new results | For a specified model, which central claims have Lean proofs, which hold only in special cases and what remains open? |
| Maintain an open database | Can a stable proposition ID lead back to the publication, authors, upstream revision and Lean declaration? Is the contribution a reuse, a wrapper, a generalization or an independent proof? |
| Map the connections | Does an edge record a direct proof reference, a scientific prerequisite or a shared concept? What assumptions and evidence support a claimed equivalence? |
| Teach and invite participation | Can a reader follow a bilingual explanation to the statement, see its limits and review status, and find a question to work on? |

We judge completeness **within an explicit scope**. The central claims in that scope need checkable proofs. A person must also compare the formal statements with their scientific sources. We track these two kinds of progress separately. A supporting lemma, a simulation or a citation can help with this work, but none suffices on its own.

<a id="learning-en"></a>

## IV · How does a young scientist learn to do research?

I sometimes worry that, one by one, we will hand AI the very tasks we once gave someone just starting out. Find the original paper. Work through a derivation. Figure out why two textbooks disagree by a minus sign. By the time we ask a young scientist to judge whether a result can be trusted, where will she have practised making that judgment?

I think of the student writing in the margin at the beginning of this page. Imagine she asks AI to explain the variational principle. The answer ends, “There is therefore a unique ground state.” She circles *unique*.

*I can see where you proved existence. Where did you prove uniqueness?*

She sets the answer aside and writes down a two-by-two zero matrix. With that Hamiltonian, two orthogonal unit vectors both attain the lowest energy, zero. She turns back to [QM-02.2](../Coelestis/QuantumFoundations/Variational.lean#L33). The theorem promises at least one state that attains the bound. Now she has a question of her own. What extra assumption would give her uniqueness? If two vectors differ only by an overall phase, how many physical states do they represent?

However many textbooks already contain that little example, I want her to have the pleasure of finding it for herself. And when she brings that sheet of paper to her adviser, I hope they give her time to talk them through it.

That is the room I want to leave for young scientists in this atlas. She might ask AI for a lead, follow a citation back to the original paper, check her argument in Lean and submit a correction, a counterexample or a new proof for review. When the next reader opens the revised page, I hope they will find her name there, along with enough of her reasoning to decide for themselves whether she was right.

The [roadmap](../ROADMAP.md) charts the territory, the [progress report](../README.md#evidence) records how far we have come, and the [contribution guide](../CONTRIBUTING.md) explains how to take the next step.

May the next reader recognize the handwriting of those who came before, and find a little space in the margin for their own.
