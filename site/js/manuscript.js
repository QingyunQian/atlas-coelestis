// Exercises based on numbered declarations. Keep each derived example within
// the assumptions it supplies and recheck the wording if the declaration changes.
const Manuscript = (() => {
  const exercises = {
    'QM-02': {
      explore: {
        proposition: 'QM-02.2',
        question: ['有限维厄米矩阵的变分下界可由一个归一化态达到。取 H = diag(0, 0, 1)。达到下界的归一化纯态是否唯一？请把只差全局相位的向量视为同一态。',
          'A normalized state attains the variational bound for a finite Hermitian matrix. Take H = diag(0, 0, 1). Is the normalized pure state attaining the bound unique? Treat vectors that differ only by a global phase as the same state.'],
        hints: [
          ['先找出最小本征值对应的本征空间。它有几维？', 'Find the eigenspace of the least eigenvalue. What is its dimension?'],
          ['试比较前两个标准基向量对应的秩一投影。', 'Compare the rank-one projectors of the first two standard basis vectors.']
        ],
        solution: ['下界为 0。正交单位向量 e₁ 和 e₂ 的能量期望值都为 0，且它们对应不同的秩一投影，因此是不同的物理纯态。QM-02.2 断言存在归一化态达到下界。',
          'The bound is 0. The orthogonal unit vectors e₁ and e₂ both have energy expectation 0 and give distinct rank-one projectors, so they represent distinct physical pure states. QM-02.2 asserts existence of a normalized state attaining the bound.']
      },
      reconstruct: {
        proposition: 'QM-02.1',
        question: ['将非零试探态写成厄米矩阵 H 的正交归一本征基展开 ψ = ∑ᵢ cᵢeᵢ。瑞利商为 (∑ᵢ λᵢ|cᵢ|²)/(∑ᵢ |cᵢ|²)。补上从这个式子推出瑞利商不低于最小本征值的一步。',
          'Expand a nonzero trial state in an orthonormal eigenbasis of the Hermitian matrix H as ψ = ∑ᵢ cᵢeᵢ. Its Rayleigh quotient is (∑ᵢ λᵢ|cᵢ|²)/(∑ᵢ |cᵢ|²). Supply the step showing that this quotient is at least the least eigenvalue.'],
        hints: [
          ['分母一定为正吗？写出它与 ‖ψ‖² 的关系。', 'Is the denominator positive? Express it in terms of ‖ψ‖².'],
          ['逐项比较 λᵢ|cᵢ|² 和 λₘᵢₙ|cᵢ|²。', 'Compare λᵢ|cᵢ|² with λₘᵢₙ|cᵢ|² term by term.']
        ],
        solution: ['每个 |cᵢ|² ≥ 0，所以 λᵢ|cᵢ|² ≥ λₘᵢₙ|cᵢ|²。求和后除以正数 ∑ᵢ |cᵢ|² = ‖ψ‖²，得到下界 λₘᵢₙ。',
          'Each |cᵢ|² ≥ 0, so λᵢ|cᵢ|² ≥ λₘᵢₙ|cᵢ|². Sum these inequalities and divide by the positive denominator ∑ᵢ |cᵢ|² = ‖ψ‖² to obtain the lower bound λₘᵢₙ.']
      },
      lean: {
        proposition: 'QM-02.1',
        question: ['用 Lean 证明瑞利商的分母为正。将编辑区里的 “exact ?_” 替换为你的证明。',
          'Prove in Lean that the denominator of the Rayleigh quotient is positive. Replace “exact ?_” in the editor with your proof.'],
        assumptions: ['ψ 是有限维复欧氏空间中的非零向量（hψ）。练习只涉及分母。',
          'The hypothesis hψ gives a nonzero vector in a finite-dimensional complex Euclidean space. This exercise concerns only the denominator.'],
        code: `import Coelestis.QuantumFoundations.Variational

example {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    0 < ‖ψ‖ ^ 2 := by`,
        hints: [
          ['把目标拆成两步时，先要证明 ‖ψ‖ 的什么性质？', 'If you split the goal into two steps, what do you first need to show about ‖ψ‖?'],
          ['能否用 norm_pos_iff 把 hψ 变为范数严格为正的结论？', 'How can norm_pos_iff turn hψ into strict positivity of the norm?'],
          ['已知 0 < ‖ψ‖，试用 pow_pos 推出平方为正。', 'With 0 < ‖ψ‖, try pow_pos to show that its square is positive.']
        ],
        solution: '  exact pow_pos (norm_pos_iff.mpr hψ) 2'
      }
    },
    'TH-09': {
      explore: {
        proposition: 'TH-09.1',
        question: ['两相的组成都为 0.4，混合物的总组成也为 0.4。仅凭 fₗ + fᵥ = 1 和组分守恒，能唯一确定两相份额吗？试给出两组非负份额。',
          'Both phase compositions and the overall composition equal 0.4. Do fₗ + fᵥ = 1 and the component balance determine the two fractions uniquely? Try giving two nonnegative pairs.'],
        hints: [
          ['把 0.4 代入组分守恒式 fₗxₗ + fᵥxᵥ = x。', 'Substitute 0.4 into the component balance fₗxₗ + fᵥxᵥ = x.'],
          ['把 0.4 提出来，再用 fₗ + fᵥ = 1。', 'Factor out 0.4 and then use fₗ + fᵥ = 1.']
        ],
        solution: ['(0.25, 0.75) 与 (0.5, 0.5) 都满足两条平衡式。此时组分守恒只要求 0.4(fₗ + fᵥ) = 0.4，无法再约束两相的比例。TH-09.1 要求两相组成不同。',
          'Both (0.25, 0.75) and (0.5, 0.5) satisfy the balances. The component balance reduces to 0.4(fₗ + fᵥ) = 0.4 and therefore gives no additional constraint on the split. TH-09.1 assumes distinct phase compositions.']
      },
      reconstruct: {
        proposition: 'TH-09.1',
        question: ['液相与气相组成为 xₗ 与 xᵥ，总组成为 x。已知 xᵥ ≠ xₗ、fₗ + fᵥ = 1、fₗxₗ + fᵥxᵥ = x。补上消去气相份额 fᵥ、求出液相份额 fₗ 的推导。',
          'The liquid and vapour compositions are xₗ and xᵥ, and the overall composition is x. Given xᵥ ≠ xₗ, fₗ + fᵥ = 1 and fₗxₗ + fᵥxᵥ = x, eliminate the vapour fraction fᵥ and solve for the liquid fraction fₗ.'],
        hints: [
          ['用第一条平衡式把 fᵥ 写成 1 − fₗ。', 'Use the first balance to write fᵥ as 1 − fₗ.'],
          ['把总组成写成 xᵥ − fₗ(xᵥ − xₗ)。除法用到了哪个假设？', 'Rewrite the overall composition as xᵥ − fₗ(xᵥ − xₗ). Which assumption permits division?']
        ],
        solution: ['代入后有 fₗ(xᵥ − xₗ) = xᵥ − x。因 xᵥ − xₗ ≠ 0，可得 fₗ = (xᵥ − x)/(xᵥ − xₗ)。再用归一化得 fᵥ = (x − xₗ)/(xᵥ − xₗ)。',
          'Substitution gives fₗ(xᵥ − xₗ) = xᵥ − x. Since xᵥ − xₗ ≠ 0, fₗ = (xᵥ − x)/(xᵥ − xₗ). Then normalization gives fᵥ = (x − xₗ)/(xᵥ − xₗ).']
      },
      lean: {
        proposition: 'TH-09.1',
        question: ['用 Lean 从两条平衡式推出液相份额的杠杆定则。将编辑区里的 “exact ?_” 替换为你的证明。',
          'Derive the lever-rule formula for the liquid fraction in Lean. Replace “exact ?_” in the editor with your proof.'],
        assumptions: ['h 给出气、液相组成不同，hsum 给出相份额之和为 1，hmass 给出组分守恒。',
          'The phase compositions are distinct (h), the fractions sum to 1 (hsum), and component balance holds (hmass).'],
        code: `import ChemPaperLib.Thermodynamics.LeverRule

open ChemPaperLib.Thermodynamics.LeverRule

example {x xL xV fL fV : ℝ} (h : xV ≠ xL) (hsum : fL + fV = 1)
    (hmass : fL * xL + fV * xV = x) : fL = leverFractionL x xL xV := by`,
        hints: [
          ['展开 leverFractionL 后出现了哪个分母？哪个假设保证它非零？', 'After unfolding leverFractionL, what denominator appears? Which hypothesis makes it nonzero?'],
          ['用 eq_div_iff 消去除法后，需要得到什么等式？', 'What equality remains after you remove division with eq_div_iff?'],
          ['将 hsum 乘以 xV，再减去 hmass。用 linear_combination 写出这一步。', 'Multiply hsum by xV and subtract hmass. Express this step with linear_combination.']
        ],
        solution: `  unfold leverFractionL
  apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
  linear_combination xV * hsum - hmass`
      }
    }
  };

  const draftPrefix = 'atlas-manuscript-v1:';
  // Each page retains its own revision and pending edits, even if a folio is remounted.
  const drafts = new Map();
  const checkDraft = new WeakMap();
  addEventListener('storage', ({key}) => {
    for (const field of document.querySelectorAll('[data-manuscript-draft]')) {
      const legacyKey = field.dataset.manuscriptDraft;
      if (key === null || key === legacyKey || key === window.AtlasAtomicStorage.keyFor(legacyKey)) {
        checkDraft.get(field)?.();
      }
    }
  });
  function element(tag, text) {
    const node = document.createElement(tag);
    if (text) node.textContent = text;
    return node;
  }
  function button(text) {
    const node = element('button', text);
    node.type = 'button';
    return node;
  }

  function draft(mode, exercise, tr) {
    const key = draftPrefix + exercise.proposition + ':' + mode;
    const lean = mode === 'lean';
    const starter = lean ? exercise.code + '\n  exact ?_\n' : '';
    const box = element('div');
    box.className = 'manuscript-draft';
    const field = element('textarea');
    field.id = 'manuscript-draft-' + mode;
    field.dataset.manuscriptDraft = key;
    field.rows = lean ? 8 : 4;
    const label = element('label', lean ? tr('Lean 草稿（未经验证）', 'Lean draft (unverified)') : tr('我的草稿', 'My draft'));
    label.htmlFor = field.id;
    const status = element('small');
    status.id = field.id + '-status';
    status.setAttribute('role', 'status');
    field.setAttribute('aria-describedby', status.id);
    const local = lean
      ? tr('编辑自动保存在此浏览器。清除站点数据会删除草稿。', 'Edits save in this browser. Clearing site data removes drafts.')
      : tr('草稿保存在此浏览器。', 'Your draft stays in this browser.');
    const warnings = {
      unavailable: tr('暂时无法安全保存。请在关闭或刷新前复制草稿。', 'Safe saving is unavailable. Copy your draft before closing or reloading.'),
      changed: tr('已保存的草稿在别处更改。当前草稿仅保留在此页面，请在关闭或刷新前复制。', 'The saved draft changed elsewhere. This draft is only on this page. Copy it before closing or reloading.'),
      'legacy-changed': tr('旧版页面更改了原有草稿。两份内容均已保留；请在关闭前复制当前草稿，并在旧页面导出或复制更改。', 'An older page changed the original draft. Both copies are preserved; copy this draft and export or copy the changes from the older page.')
    };
    let session = drafts.get(key);
    if (!session) {
      const initial = window.AtlasAtomicStorage.read(key);
      session = {state: initial.error ? undefined : initial, value: initial.value ?? starter,
        problem: initial.error || (initial.legacyChanged ? 'legacy-changed' : ''), revision: 0, writing: false, views: new Map()};
      if (!navigator.locks || typeof navigator.locks.request !== 'function') session.problem = 'unavailable';
      drafts.set(key, session);
    }
    field.value = session.value;
    const renderStatus = (feedback = '') => {
      const message = [feedback, warnings[session.problem] || (!feedback && (session.writing
        ? tr('正在保存…', 'Saving…') : local))].filter(Boolean).join(' ');
      if (status.textContent !== message) status.textContent = message;
    };
    session.views.set(field, renderStatus);
    function report(feedback = '') { renderStatus(feedback); }
    function notify() {
      for (const [node, view] of session.views) {
        if (node.isConnected === false) session.views.delete(node);
        else view();
      }
    }
    function check() {
      const now = window.AtlasAtomicStorage.read(key);
      if (now.error) session.problem = 'unavailable';
      else if (now.legacyChanged || (session.state && now.legacy !== session.state.legacy)) session.problem = 'legacy-changed';
      else if (session.state && now.version !== session.state.version) session.problem = 'changed';
      notify();
    }
    checkDraft.set(field, check);
    async function flush() {
      if (session.writing || session.problem || !session.state) return;
      session.writing = true;
      notify();
      while (!session.problem) {
        const revision = session.revision;
        const value = session.value; // Empty strings deliberately mask any legacy draft.
        const result = await window.AtlasAtomicStorage.write(key, session.state, value);
        if (result.status !== 'saved') { session.problem = result.status; break; }
        session.state = result.state;
        if (session.revision === revision) break;
      }
      session.writing = false;
      notify();
    }
    field.addEventListener('input', () => {
      session.value = field.value;
      session.revision++;
      if (session.problem === 'unavailable' && session.state && navigator.locks?.request) session.problem = '';
      if (!session.problem) flush();
      else notify();
    });
    report();
    box.append(label, field, status);
    if (lean) {
      field.spellcheck = false;
      field.autocapitalize = 'off';
      field.setAttribute('autocorrect', 'off');
      field.setAttribute('wrap', 'off');
      const actions = element('div');
      actions.className = 'manuscript-actions';
      const copy = button(tr('复制草稿', 'Copy draft'));
      const download = button(tr('下载 .lean 文件', 'Download .lean'));
      copy.onclick = async () => {
        try {
          await navigator.clipboard.writeText(field.value);
          report(tr('已复制草稿。', 'Draft copied.'));
        } catch {
          field.focus();
          field.select();
          report(tr('已选中草稿，可用设备的复制命令。', 'Draft selected. Use your device’s copy command.'));
        }
      };
      download.onclick = () => Atlas.download(exercise.proposition + '-practice.lean', field.value, 'text/plain;charset=utf-8');
      actions.append(copy, download);
      box.append(actions);
    }
    return box;
  }

  function activity(mode, exercise, link, tr) {
    const root = element('section');
    root.id = 'manuscript-' + mode;
    const prompt = element('p', tr(...exercise.question));
    prompt.className = 'manuscript-question';
    const lean = mode === 'lean';
    root.append(prompt);
    if (lean) {
      root.append(element('p', tr(...exercise.assumptions)));
      const limits = element('p', tr(
        '提示由编辑预先编写。此页不运行 Lean 或 AI，草稿内容不会上传。下载后可在本地 Atlas 仓库运行 lake env lean <文件名> 核查。',
        'The hints are prewritten. This page runs neither Lean nor AI and keeps your draft on this device. To check it locally, run lake env lean <file> from an Atlas checkout.'));
      limits.className = 'manuscript-limits';
      root.append(limits);
    }
    const hintList = element('ol');
    hintList.setAttribute('aria-live', 'polite');
    const hint = button(tr('查看提示', 'Show a hint'));
    const showSolution = button(tr('查看解答', 'Show solution'));
    const solution = element(lean ? 'pre' : 'p');
    solution.className = 'manuscript-solution';
    solution.id = root.id + '-solution';
    solution.hidden = true;
    showSolution.setAttribute('aria-controls', solution.id);
    showSolution.setAttribute('aria-expanded', 'false');
    let count = 0;
    hint.onclick = () => {
      if (count === exercise.hints.length) return;
      hintList.append(element('li', tr(...exercise.hints[count++])));
      if (count === exercise.hints.length) {
        hint.textContent = tr('提示已全部展开', 'All hints shown');
        hint.setAttribute('aria-disabled', 'true');
      } else hint.textContent = tr('查看下一条提示', 'Show next hint');
    };
    showSolution.onclick = () => {
      solution.hidden = !solution.hidden;
      if (!solution.hidden) solution.textContent = lean ? exercise.solution : tr(...exercise.solution);
      showSolution.setAttribute('aria-expanded', String(!solution.hidden));
      showSolution.textContent = solution.hidden
        ? tr('查看解答', 'Show solution') : tr('收起解答', 'Hide solution');
    };
    const actions = element('div');
    actions.className = 'manuscript-actions';
    const proofTitle = lean ? tr('完整 Lean 声明', 'Complete Lean declaration') : tr('完整 Lean 证明', 'Full Lean proof');
    const proof = element('a', proofTitle + ' · ' + exercise.proposition + ' ↗');
    proof.href = link.href;
    proof.target = '_blank';
    proof.rel = 'noopener';
    actions.append(hint, showSolution, proof);
    root.append(draft(mode, exercise, tr), hintList, actions, solution);
    return root;
  }

  function mount(leaf, theory, tr) {
    const entry = exercises[theory.id];
    if (!entry) return;
    const modes = [
      ['read', tr('阅览', 'Read')],
      ['explore', tr('探寻', 'Explore')],
      ['reconstruct', tr('重构', 'Reconstruct')],
      ['lean', tr('Lean 练习', 'Lean practice')]
    ];
    const root = element('section');
    root.className = 'manuscript';
    const heading = element('h3', tr('留白手稿', 'Folio exercises'));
    heading.id = 'manuscript-heading';
    const nav = element('div');
    nav.className = 'manuscript-modes';
    nav.setAttribute('role', 'group');
    nav.setAttribute('aria-labelledby', heading.id);
    const pages = modes.map(([mode, title]) => {
      const exercise = entry[mode];
      const link = exercise && leaf.querySelector(`[data-proposition="${exercise.proposition}"]`);
      const page = link ? activity(mode, exercise, link, tr) : null;
      return {mode, control: button(title), page};
    }).filter(({mode, page}) => mode === 'read' || page);
    if (pages.length === 1) return;
    const folio = leaf.closest('.folio');
    function select(mode) {
      folio.dataset.manuscriptMode = mode;
      for (const item of pages) {
        const active = item.mode === mode;
        item.control.setAttribute('aria-pressed', String(active));
        if (item.page) item.page.hidden = !active;
      }
    }
    root.append(heading, nav);
    for (const {mode, control, page} of pages) {
      control.onclick = () => select(mode);
      nav.append(control);
      if (page) {
        control.setAttribute('aria-controls', page.id);
        root.append(page);
      }
    }
    select('read');
    leaf.querySelector('.ornament').after(root);
  }

  return {mount};
})();
