// Lean emits each pre-tactic state offline. The bilingual glosses are editorial.
window.Anatomia=(()=>{
  const esc=Atlas.escape, page=document.createElement('dialog');
  // The exporter reads this JSON index to choose the lessons and verify step counts.
  const notes = {
    "SM-01": {
      "boltz_sum_one": [
        ["展开玻尔兹曼权重，把各项共用的配分函数移到求和号外。", "Expand the probabilities and factor the common partition function out of the sum."],
        ["分子正好是配分函数。由正性可知它非零，归一化得到一。", "The numerator is the partition function. Positivity makes division by it yield one."]
      ]
    },
    "MD-01": {
      "verletStep_det_eq_one": [
        ["用两次动量更新和一次位置漂移的雅可比矩阵表示整步变换。", "Factor the step Jacobian into the matrices for two kicks and one drift."],
        ["展开这两类矩阵并化简行列式，得到相空间体积因子一。", "Simplify the determinants of the kick and drift matrices to obtain unit phase-volume factor."]
      ]
    },
    "TH-09": {
      "leverFractionL_eq_overall": [
        ["把杠杆规则给出的液相分数代回总组成。", "Substitute the lever-rule liquid fraction into the overall composition."],
        ["两相组成不同，因此可以消去它们之差构成的分母。", "The two compositions differ, so clear their nonzero difference from the denominator."],
        ["合并多项式各项，恢复原来的总组成。", "Collect the polynomial terms to recover the original composition."]
      ]
    },
    "PS-05": {
      "einstein_relation": [
        ["展开扩散系数、陷阱方差、弛豫时间与迁移率。", "Expand the diffusion coefficient, trap variance, relaxation time and mobility."],
        ["由刚度为正消去公共因子，再把除法写成乘逆元。", "Use positive stiffness to cancel the common divisor and rewrite division as multiplication by the inverse."],
        ["重新排列因子，得到扩散系数等于迁移率乘以热能。", "Reorder factors to identify the diffusion coefficient with mobility times thermal energy."]
      ]
    },
    "VR-05": {
      "lines_equally_spaced": [
        ["把相邻谱线位置和间距写成转动能级的差。", "Expand the line positions and spacing using rotational energy differences."],
        ["消去含转动量子数的项，相邻谱线之差恒为 2B。", "Cancel the terms involving the rotational quantum number to leave a spacing of 2B."]
      ]
    },
    "KN-02": {
      "elementBalanced_iff_range_le_ker": [
        ["把化学计量子空间包含于核，改写成两矩阵的乘积逐项为零。", "Express inclusion of the stoichiometric range in the kernel as a matrix product vanishing entrywise."],
        ["展开矩阵乘法，得到每种元素在每个反应中的计量和。", "Expand matrix multiplication into a stoichiometric sum for each element and reaction."],
        ["分别证明两个方向，消去整数与实数之间的类型转换。", "Prove both implications by reconciling integer and real casts."]
      ]
    },
    "EC-01": {
      "bv_ratio": [
        ["展开正反两个方向的速率。", "Expand the forward and reverse rates."],
        ["分离速率常数之比，并把指数函数之比合写为指数之差的指数函数。", "Separate the prefactors and combine the exponential ratio by subtracting exponents."],
        ["两边共有的运算相同，只需比较指数。", "Remove the common operations on both sides to compare the exponents."],
        ["转移系数的贡献相消，余下 f 与过电位的乘积。", "Cancel the transfer-coefficient terms to leave f times the overpotential."]
      ]
    },
    "SS-01": {
      "bragg_iff_laue": [
        ["利用波长与晶面间距为正进行交叉相乘，整理乘积并约去 2π，得到等价的衍射条件。", "Cross-multiply using positive wavelength and plane spacing, rearrange the factors and cancel 2π to identify the diffraction conditions."]
      ]
    },
    "BC-03": {
      "foldedFractionFromConstant_eq_population": [
        ["未折叠态占比非零，因而可由平衡常数之比式得到两态占比的乘积关系。", "Use the nonzero unfolded fraction to turn the equilibrium ratio into a product identity."],
        ["把乘积关系代入两态归一化条件，得到 (1 + K) pU = 1。", "Combine that identity with normalization to get (1 + K) pU = 1."],
        ["乘积为一保证 1 + K 非零，据此消去分母。", "The unit product makes 1 + K nonzero, allowing the denominator to be cleared."],
        ["线性组合已知等式，得到折叠态占比。", "Combine the two identities to recover the folded population."]
      ]
    },
    "AN-01": {
      "henderson_hasselbalch": [
        ["氢离子浓度和酸解离常数都为正，故两者之和非零。", "The hydrogen ion concentration and dissociation constant are positive, so their sum is nonzero."],
        ["展开解离分数并通分，求出互补分数。", "Expand the dissociated fraction and simplify its complement over a common denominator."],
        ["约去分数比中的公共分母，再用商的对数公式。", "Cancel the common denominator in the ratio and expand the logarithm of a quotient."],
        ["展开 pH 和 pKa 的定义。", "Unfold the definitions of pH and pKa."],
        ["收集对数项并相消，完成恒等式。", "Collect and cancel the logarithmic terms to finish the identity."]
      ]
    },
    "RT-01": {
      "arrhenius_two_temperatures": [
        ["由速率为正，把商的对数写成对数差，代入两个温度的阿伦尼乌斯关系。", "Use positive rates to split the logarithm of their ratio, then substitute the Arrhenius law at both temperatures."],
        ["由温度与气体常数为正消去分母。", "Clear the denominators using positivity of the temperatures and gas constant."],
        ["整理多项式，得到两个温度倒数之差所对应的速率关系。", "Rearrange the polynomial to establish the relation in reciprocal temperatures."]
      ]
    },
    "FD-05": {
      "buckingham_pi": [
        ["对量纲指数映射应用秩与零度定理。", "Apply rank–nullity to the dimension-exponent map."],
        ["把定义域的维数改写为物理量的个数。", "Replace the dimension of the domain by the number of quantities."],
        ["解出核的维数，即独立无量纲组合的数目。", "Solve for the kernel dimension, the number of independent dimensionless combinations."]
      ]
    },
    "QM-02": {
      "rayleigh_ritz": [
        ["用辅助引理把下确界改写成 FormalChem 定义的基态能量。", "Rewrite the infimum as FormalChem’s ground energy using the local lemma."],
        ["对厄米矩阵和非零试探态，直接应用上游的瑞利商下界。", "Apply the upstream Rayleigh bound to the Hermitian matrix and nonzero trial state."]
      ],
      "rayleigh_ritz_attained": [
        ["取上游定理给出的归一化基态 ψ。", "Take the normalized ground state ψ supplied by the upstream theorem."],
        ["以 ψ 为见证，交付归一化条件，留下能量等式。", "Supply ψ and its normalization, leaving the energy equality."],
        ["将下确界写成基态能量，再换成 ψ 的瑞利商。", "Rewrite the infimum as the ground energy and then as the Rayleigh quotient of ψ."],
        ["展开瑞利商并代入单位范数，分母化为一。", "Unfold the quotient and use the unit norm to reduce its denominator to one."]
      ],
      "groundEnergy_eq_iInf": [
        ["有限非空的谱中，取使本征值最小的指标 j。", "Choose an index j attaining the minimum of the finite nonempty spectrum."],
        ["用反对称性分成两向不等式。有限最小值不超过各本征值，先完成这一向。", "Use antisymmetry. The finite minimum bounds every eigenvalue below, settling one direction."],
        ["把有限最小值替换为第 j 个本征值。", "Replace the finite minimum by the eigenvalue at j."],
        ["有限谱有下界，因此下确界不超过第 j 个本征值。", "The finite spectrum is bounded below, so the infimum is at most the eigenvalue at j."]
      ]
    }
  };
  let api,tr,data,star,name,index,timer;
  const has=id=>Object.hasOwn(notes,id);
  const get=q=>page.querySelector(q);
  const steps=()=>data.entries[star.id].proofs[name];
  function init(context){
    api=context;tr=api.tr;page.id='anatomia';page.setAttribute('aria-labelledby','ana-title');
    document.body.append(page);
    page.onclose=stop;
    document.addEventListener('visibilitychange',()=>{if(document.hidden)stop();});
  }
  function stop(){
    clearInterval(timer);timer=null;
    if(get('[data-play]'))get('[data-play]').textContent=tr('▶ 演绎','▶ Play');
  }
  function draw(){
    const rows=steps(),step=rows[index],entry=data.entries[star.id];
    const state=s=>esc(s).split('\n').map(l=>l.startsWith('⊢')?'<strong>'+l+'</strong>':l).join('\n');
    get('article').innerHTML=`<h3>${tr('已知条件与目标','Context and goal')}</h3><pre>${state(step.before)}</pre>
      <h3>Lean　·　L${step.line}</h3><code>${esc(step.tactic)}</code>
      <p>${esc(tr(...notes[star.id][name][index]))}</p>
      <h3>${tr('执行后','After this tactic')}</h3><pre>${rows[index+1]?state(rows[index+1].before):tr('✧ 证明完成，已无目标。','✧ Proof complete. No goals remain.')}</pre>`;
    const source=entry.lib==='Coelestis'?'source.html?'+new URLSearchParams({id:star.id,lang:api.lang()}):Notation.source(star)?.url;
    get('[data-credit]').innerHTML=`${esc(entry.lib)} · ${esc(name)} ·
      ${source?`<a href="${esc(source)}#L${step.line}" target="_blank" rel="noopener">${tr('完整源码','Full source')} ↗</a>`:esc(entry.source)}
      <br>${esc(data.version)} · trace_state · ${tr('顶层步骤，解说由编辑撰写','Top-level tactics with editorial commentary')}`;
    get('output').textContent=(index+1)+' / '+rows.length;
    get('[data-prev]').disabled=index===0;
    get('[data-next]').disabled=index===rows.length-1;
    get('[data-play]').hidden=rows.length===1;
    if(index===rows.length-1)stop();
  }
  function selectStar(t){
    star=t;
    const menu=get('[data-proof]'),names=Object.keys(notes[t.id]);
    menu.replaceChildren(...names.map(n=>new Option(n,n)));
    menu.hidden=names.length===1;
    stop();name=names[0];index=0;draw();
  }
  async function open(preferred=api.selected()){
    stop();page.innerHTML='<h2 id="ana-title">'+tr('证明解剖','Anatomia')+'</h2>';
    page.showModal();page.scrollTop=0;
    try{
      data=await api.proofData();
      const entries=api.stars.filter(t=>has(t.id)&&data.entries[t.id]);
      if(!entries.length)throw new Error(tr('暂无可用快照','No snapshots available'));
      if(!page.open)return;
      const first=AtlasSelection.pick('anatomia',entries,preferred);
      page.innerHTML=`<header><small>ANATOMIA　✧　${entries.length} ${tr('个条目','entries')}</small>
        <button data-close aria-label="${tr('关闭','Close')}">×</button></header>
        <h2 id="ana-title">${tr('证明解剖','Anatomy of a proof')}</h2>
        <small data-notice>${AtlasSelection.notice(first,preferred)}</small>
        <select data-id aria-label="${tr('选择条目','Choose entry')}"></select>
        <select data-proof aria-label="${tr('选择证明','Choose proof')}"></select>
        <nav><button data-prev>${tr('上一步','Back')}</button><output aria-live="polite"></output>
        <button data-next>${tr('下一步','Next')}</button><button data-play></button></nav>
        <article></article><small data-credit></small>`;
      get('[data-close]').onclick=()=>page.close();
      const ids=get('[data-id]');
      for(const t of entries)ids.add(new Option(t.id+' · '+t.name,t.id));
      ids.value=first.id;
      ids.onchange=()=>{get('[data-notice]').textContent='';selectStar(api.byId.get(ids.value));};
      get('[data-proof]').onchange=e=>{stop();name=e.target.value;index=0;draw();};
      get('[data-prev]').onclick=()=>{stop();index--;draw();};
      get('[data-next]').onclick=()=>{stop();index++;draw();};
      get('[data-play]').onclick=()=>{
        if(timer)return stop();
        if(index===steps().length-1){index=0;draw();}
        get('[data-play]').textContent=tr('Ⅱ 暂停','Ⅱ Pause');
        timer=setInterval(()=>{index++;draw();},5500);
      };
      Instruments.siblings(page,'anatomia',()=>[star]);
      selectStar(first);ids.focus();
    }catch(e){
      page.textContent=String(e);const close=document.createElement('button');
      close.textContent='×';close.onclick=()=>page.close();page.append(close);
    }
  }
  return {init,open,has};
})();
