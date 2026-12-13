// The catalogue, Lean proof terms and parallel sources have different semantics.
// Share a small, keyboard-operable dial, but never infer one graph from another.
window.Metamorphosis = (() => {
  'use strict';
  const esc=Atlas.escape;
  let api,tr,dialog,body,mode,star,kind,data,trail,page,copies;
  const lenses = {
    depends:['依赖','Depends','需要','requires','前置 → 后续','Prerequisite → dependent'],
    generalizes:['推广','Generalizes','推广了','generalizes','一般情形 → 特例','General → special case'],
    approximates:['近似','Approximates','近似于','approximates','原理论 → 近似模型','Target → approximation'],
    equivalent:['等价','Equivalent','等价于','is equivalent to','双向对应','Both directions']
  };
  const descriptions = {
    relations:['理论变形','Metamorphosis'],
    interior:['证明的内部星空','Within a proof'],
    variants:['证明校勘','Variorum']
  };
  const getStar=s=>api.byId.get(s?.id||s);
  const name=s=>s.id+' · '+s.name;
  const button=(action,label,value='',attrs='')=>`<button data-mm="${action}" value="${esc(value)}" ${attrs}>${label}</button>`;
  function menu(action,label,choices,current,side) {
    return `<select ${side===undefined?'':'data-side="'+side+'"'} data-mm="${action}" aria-label="${esc(label)}">${choices.map(([value,text])=>`<option value="${esc(value)}"${value===current?' selected':''}>${esc(text)}</option>`).join('')}</select>`;
  }
  function folio(s) {
    return button('read',tr('读手稿','Read folio')+' ↗',s.id)+
      (Research.hasFormula(s.id)?button('formula',tr('公式与 Lean','Formula & Lean')+' ↗',s.id):'');
  }
  function choices(list) {
    return menu('star',tr('选择条目','Choose entry'),list.map(s=>[s.id,name(s)]),star.id);
  }
  function init(context){
    api=context;tr=api.tr;
    dialog=document.createElement('dialog');
    dialog.className='mm';
    dialog.setAttribute('aria-labelledby','mm-heading');
    document.body.append(dialog);
    dialog.addEventListener('click',e=>{
      const el=e.target.closest('button[data-mm]');
      if(el)change(el);
    });
    dialog.addEventListener('change',e=>{if(e.target.matches('select[data-mm]'))change(e.target);});
    dialog.addEventListener('keydown',e=>e.stopPropagation());
  }

  async function open(which,initial,propositionId){
    mode=which;star=getStar(initial)||api.selected();
    if(mode==='relations'){
      star??=AtlasSelection.pick(mode,api.stars.filter(t=>api.neighbours.get(t.id).length))||AtlasSelection.pick(mode);
      kind=Object.keys(lenses).find(type=>api.neighbours.get(star.id).some(link=>link.edge.type===type))||'depends';
    }
    page=0;trail=[];copies=[0,1];
    dialog.innerHTML=`<header><span aria-hidden="true">☙　✧　❧</span><h2 id="mm-heading">${tr(...descriptions[mode])}</h2>
      ${button('close','×','','autofocus aria-label="'+tr('关闭','Close')+'"')}</header><div class="mm-content"></div>`;
    body=dialog.lastElementChild;dialog.dataset.mode=mode;
    Instruments.siblings(dialog,which,()=>[star]);
    if(!dialog.open)dialog.showModal();
    if(mode==='interior'){
      const loading=body;
      loading.textContent=tr('正在展开证明…','Opening proof…');
      try {
        const result=await api.interiorData();
        if(body!==loading||!dialog.open)return;
        data=result;
        if(propositionId){
          const root=data.propositionRoots?.[propositionId];
          const prop=star.propositions?.find(p=>p.id===propositionId);
          if(!root || prop?.lean!==root || !data.nodes[root] || !data.roots[star.id]?.includes(root)){
            loading.textContent=propositionId+' · '+tr('当前快照没有对应的证明。','No matching proof in this snapshot.');
            return;
          }
          trail=[root];
        }
      } catch(e) {
        loading.textContent=tr('无法读取证明依赖 · ','Proof data unavailable · ')+e.message;
        return;
      }
    }
    render();
  }
  function change(el){
    const value=el.value,action=el.dataset.mm;
    let focus=action;
    switch(action){
      case 'close':dialog.close();return;
      case 'read':dialog.close();api.select(getStar(value));return;
      case 'caller':{
        const target=getStar(value.split('.')[0]);
        if(target)open('interior',target,value);
        return;
      }
      case 'formula':dialog.close();api.formula(getStar(value));return;
      case 'star':star=getStar(value);trail=[];page=0;copies=[0,1];break;
      case 'lens':kind=value;page=0;break;
      case 'page':page=+value;focus='chart';break;
      case 'root':trail=[value];page=0;break;
      case 'back':trail.pop();page=0;focus='chart';break;
      case 'node':
        if(mode==='relations')star=getStar(value);
        else trail.push(value);
        page=0;focus='chart';break;
      case 'pause':
        dialog.classList.toggle('mm-still');
        pauseLabel(el);return;
      case 'copy':
        // Change one leaf without losing the other, or swap when picking its source.
        const side=+el.dataset.side;
        if(+value===copies[1-side])copies[1-side]=copies[side];
        copies[side]=+value;
        break;
    }
    render();
    const selector=action==='copy'?'[data-side="'+el.dataset.side+'"]':action==='lens'?'[data-mm="lens"][aria-pressed="true"]':'[data-mm="'+focus+'"]';
    body.querySelector(selector)?.focus({preventScroll:true});
  }
  function render(){
    if(mode==='variants')return variants();
    if(mode==='relations')relations();
    else interior();
    const pause=body.querySelector('[data-mm="pause"]');
    if(pause)pauseLabel(pause);
  }
  function pauseLabel(el){
    const frozen=dialog.classList.contains('mm-still');
    el.textContent=frozen?tr('▷ 流光','▷ Animate'):tr('Ⅱ 暂停','Ⅱ Pause');
  }
  function relations(){
    const all=api.stars.filter(s=>api.neighbours.get(s.id).some(link=>link.edge.type===kind));
    const tabs=Object.entries(lenses).map(([id,[zh,en]])=>button('lens',tr(zh,en),id,`aria-pressed="${id===kind}"`)).join('');
    body.innerHTML='<nav class="mm-tabs">'+tabs+'</nav>';
    if(!all.length){body.append(tr('暂无此类关系','No links of this kind.'));return;}
    const previous=star;
    star=AtlasSelection.pick('relations-'+kind,all,previous);
    const [, ,zh,en,wayZh,wayEn]=lenses[kind];
    const links=api.neighbours.get(star.id).filter(x=>x.edge.type===kind);
    const entries=links.map(({id,edge,kind:k})=>({
      id,label:id,caption:api.byId.get(id).name,
      detail:edge.from+' '+tr(zh,en)+' '+edge.to,
      inward:k==='prior'||k==='target'||k==='broader'
    }));
    body.insertAdjacentHTML('beforeend',`<div class="mm-row">${choices(all)}${folio(star)}</div>
      <p class="mm-explain">${AtlasSelection.notice(star,previous)}${tr(wayZh,wayEn)} · ${tr('沿目录标注探索。点击星点可重新定心。','Follow catalogue links. Choose a star to recenter.')}</p>`);
    chart(kind,star.id,star.name,entries);
  }

  // Only direct occurrences in numbered proof roots count as reverse references.
  // Neither catalogue prerequisites nor transitive paths are included.
  let indexedSnapshot, callers, labelsByRoot;
  function indexReferences(){
    if(indexedSnapshot===data)return;
    indexedSnapshot=data;
    callers=new Map();
    labelsByRoot=new Map();
    for(const t of api.stars)for(const p of t.propositions||[]){
      const root=data.propositionRoots?.[p.id];
      if(!root || root!==p.lean || !data.nodes[root] || !data.roots[t.id]?.includes(root))continue;
      const ids=labelsByRoot.get(root)||[];
      ids.push(p.id);
      labelsByRoot.set(root,ids);
      for(const dep of data.nodes[root].deps){
        const list=callers.get(dep)||[];
        list.push(p);
        callers.set(dep,list);
      }
    }
  }
  function interior(){
    indexReferences();
    const available=api.stars.filter(t=>data.roots[t.id]?.some(n=>data.nodes[n]));
    if(!available.length){body.textContent=tr('此版本没有可用的证明依赖。','No proof dependencies available in this edition.');return;}
    const previous=star;
    star=AtlasSelection.pick(mode,available,previous);
    const roots=data.roots[star.id].filter(n=>data.nodes[n]);
    if(!trail.length)trail=[roots[0]];
    const current=trail.at(-1),node=data.nodes[current];
    const rootLabel=n=>labelsByRoot.has(n)?labelsByRoot.get(n).join(' / ')+' · '+n:n;
    const users=callers.get(current)||[];
    const labels={theorem:['定理','Theorem'],lemma:['引理','Lemma'],definition:['定义','Definition'],axiom:['公理','Axiom'],other:['其他','Other']};
    const info=n=>tr(...(labels[n.kind]||labels.other))+(n.truncated?tr(' · 有省略',' · truncated'):'')+(n.module?' · '+n.module:'');
    const entries=(node.deps||[]).filter(id=>data.nodes[id]).map(id=>({
      id,label:id.split('.').at(-1),caption:rootLabel(id),detail:info(data.nodes[id]),inward:false
    }));
    body.innerHTML=`<div class="mm-row">${choices(available)}${folio(star)}</div>
      <p class="mm-explain">${AtlasSelection.notice(star,previous)}${tr('箭头指向证明项直接引用的定理或公理。定义不会展开，引用可能有遗漏，不能用此图判断完整依赖或公理闭包。','Arrows point to theorems or axioms directly referenced by the proof term. Definitions are not expanded, so references may be omitted. This is not a complete dependency or axiom closure.')} · ${esc(data.version)}</p>
      <div class="mm-row">${roots.length>1?menu('root',tr('起始命题','Root declaration'),roots.map(n=>[n,rootLabel(n)]),trail[0]):''}
      ${trail.length>1?button('back','← '+tr('返回','Back')):''}<code>${esc(rootLabel(current))}</code></div>
      <details class="mm-callers"><summary>${tr('直接引用它的已编号证明','Numbered proofs citing this directly')} · ${users.length}</summary>
        ${users.map(p=>button('caller',esc(p.id+' · '+p.name),p.id)).join('')||
          '<p>'+tr('本快照的已编号证明中没有直接引用。','No direct uses among numbered proofs in this snapshot.')+'</p>'}
      </details>`;
    chart('proof',current.split('.').at(-1),info(node),entries,node.truncated);
  }

  // Place at most eight rays at a time. Every spoke has a full-text counterpart.
  function chart(type,title,caption,entries,truncated=false){
    const list=entries.slice(page*8,page*8+8);
    const points=list.map((entry,i)=>{
      const a=(i/list.length-(list.length<3 ? .125 : .25))*2*Math.PI;
      return {...entry,x:Math.cos(a),y:Math.sin(a)};
    });
    const lines=points.map(({x,y,inward})=>{
      const curved=type==='generalizes'?22:type==='equivalent'?12:0;
      const rot=Math.atan2(y,x)*180/Math.PI;
      const path=b=>`M 40 0 Q 78 ${b} 116 0`;
      const line=b=>`<path class="mm-thread" d="${path(b)}"/><path class="mm-spark" d="${path(b)}"/>`;
      const arrow=(b,reverse)=>`<path transform="translate(78 ${b/2}) rotate(${reverse?180:0})" d="M -4 -3 L 1 0 -4 3"/>`;
      return `<g transform="rotate(${rot})" class="${inward?'mm-inward':''}">${line(curved)}${arrow(curved,inward)}${type==='equivalent'?'<g class="mm-inward">'+line(-curved)+arrow(-curved,true)+'</g>':''}</g>`;
    }).join('');
    const markers=points.map((o,i)=>button('node',`<i>✦</i><span>${esc(o.label.length>10?'№ '+(i+1+8*page):o.label)}</span>`,o.id,
      `class="mm-star" style="left:${50+o.x*34}%;top:${50+o.y*34}%" aria-label="${esc(o.caption)}" title="${esc(o.caption)}"`)).join('');
    const rows=list.map((o,i)=>button('node',`<b>${i+1+8*page}</b><span>${esc(o.caption)}<small>${esc(o.detail)}</small></span>`,o.id)).join('');
    body.insertAdjacentHTML('beforeend',`<section class="mm-chart" data-mm="chart" tabindex="-1" data-type="${type}">
      <div class="mm-wheel">
      <svg viewBox="-180 -180 360 360" fill="none" stroke="currentColor" aria-hidden="true">
        <g stroke-width=".5" opacity=".2" aria-hidden="true">
          <ellipse rx="149" ry="58" transform="rotate(-24)"/>
          <ellipse rx="149" ry="66" transform="rotate(64)"/>
          <circle r="88" stroke-dasharray="1 5"/>
          <path d="M-132 -76L132 76M-132 76L132 -76M0 -155V155M-155 0H155" stroke-dasharray="2 6"/>
        </g>
        <g stroke-width=".6" opacity=".56">
          <circle r="171"/><circle r="166" stroke-width="5" pathLength="180" stroke-dasharray=".12 .88"/>
          <circle r="160"/><circle r="122" stroke-dasharray="1 5"/><circle r="40"/>
          <circle r="35" stroke-dasharray="1 3"/><path d="M0 -173V-154M0 173V154M173 0H154M-173 0H-154"/>
        </g>${lines}</svg>
      <strong title="${esc(title)}">✧<span>${esc(title.length>10?tr('本层','Focus'):title)}</span></strong>${markers}</div>
      <div class="mm-ledger"><h3>${esc(caption)}</h3><div class="mm-controls">
        <span>${entries.length?((page*8+1)+'–'+(page*8+list.length)+' / '+entries.length):'0'}</span>
        ${page?button('page','‹',page-1,'aria-label="'+tr('上一组','Previous group')+'"'):''}
        ${(page+1)*8<entries.length?button('page','›',page+1,'aria-label="'+tr('下一组','Next group')+'"'):''}
        ${entries.length?button('pause','Ⅱ'):''}</div>
        ${rows||'<p>'+tr('此处没有继续收录的引用。','No further references displayed here.')+'</p>'}
        ${truncated?'<p>'+tr('此节点的引用有省略。','Further references were omitted at this node.')+'</p>':''}
      </div></section>`);
  }

  // The reviewed pairings are keyed by source name, not position in the picker.
  const readings={
    'QM-02':['封装与原证','Wrapper and source','本库把最低能量改写为谱下确界，再调用原证。两页都要求厄米矩阵和非零试探态。','The wrapper rewrites ground energy as a spectral infimum and calls the source result. Both require a Hermitian matrix and a nonzero trial state.'],
    'QM-04':['假设不同','Different assumptions','比较可微的归一化本征态路径与正谱隙条件。后者在证明中局部构造本征向量。','Compare a differentiable normalized eigenstate path with a positive spectral gap. The gap proof constructs a local eigenvector.'],
    'MB-03':['展开约定','Expansion conventions','对照置换作用的指标。方阵条目使用行列式，另一页在实轨道与构型上展开。','Compare the permuted indices in the matrix determinant and in the sum over real orbitals evaluated at a configuration.'],
    'MB-04':['部分覆盖','Partial coverage','Slater 态的行列式恒等式与虚时间有序插入的迹公式处理不同对象。','A determinant identity on Slater states and a trace formula for ordered imaginary-time insertions treat different objects.'],
    'MB-05':['阶数不同','Different orders','同为 N 粒子态，一阶约化矩阵迹为 N，二阶对角和为 N(N−1)。','For an N-particle state the one-body trace is N. The two-body diagonal sum is N(N−1).'],
    'DF-02':['唯一性条件','Uniqueness hypotheses','一页给出实态相差至多一个符号的条件。另一页通过支撑条件约束势的常数差。','One result concerns real states up to sign. The other uses a support hypothesis to constrain potentials up to a constant.'],
    'SM-03':['静态与谱权重','Static and spectral results','比较平均能量对逆温度的导数与非零频率下的对称谱权重。','Compare the derivative of mean energy in inverse temperature with the symmetrized spectral weight at nonzero frequency.'],
    'KN-02':['不同表示','Different representations','四个文件分别从网络关联列、矩阵核、反应配平和反应复合研究守恒。','Four files approach conservation via incidence columns, matrix kernels, balancing and composition.'],
    'KN-07':['命题与证明','Statements and proof','注意区分命名定理、猜想定义和比较器所用的命题定义。定义本身不提供证明。','Distinguish the theorem from the conjecture and comparator definitions. A proposition definition supplies no proof.'],
    'TH-02':['相关结果','Related results','一页通过双共轭恢复能量，另一页研究凸性与极小值。','One result recovers energy by biconjugation. The other studies convexity and minima.'],
    'TH-05':['不同守恒量','Different balances','比较含外部功率的自由能平衡式与计入储库的元素守恒。','Compare free energy with external power and element conservation accounting for reservoirs.'],
    'MD-10':['证书与组装','Certificates and assembly','分清八粒子情形的几何假设与一般组装定理所要求的证书。','Compare the geometric assumptions for eight particles with the certificates required by the general assembly theorem.'],
    'FD-04':['定义与实例','Characterization and example','对照正向解的等价刻画与 logistic 解的显式导数。','Compare a characterization of forward solutions with the derivative of an explicit logistic solution.']
  };
  const localChoices={
    'M4-W3-DeterminantExpansion':['slaterDeterminant_permutation_expansion'],
    'M1-Network':['sum_incidenceColumn'],
    'M2-Stoichiometry':['elementBalanced_iff_range_le_ker'],
    'M2-ReactionBalancing':['isBalancedReaction_iff_mulVec_eq_zero'],
    'M4-W3-StoichiometricMonoid':['reactionBalanced_compose'],
    'M1-B2':['general_complex_balanced_gac','GeneralGAC.lean'],
    'M1-GAC-Conjecture':['ComplexBalancedGAC'],
    'M1-GAC-Comparator':['GlobalAttractor'],
    'M4-W2-JensenConvexity':['local_min_is_global'],
    'M2-ThermoBridge':['openSystem_full_element_conservation'],
    'Conjecture-LJ8-GlobalOptimality':['lj8_global_uniqueness_assembly','LJ8RigidityUniqueness.lean'],
    'Conjecture-2DLJ5to7-GlobalOptimality':['global_optimality_and_uniqueness_assembly','GeneralRigidityUniqueness.lean'],
    'M1-Flow':['isGlobalForwardSolution_iff_ici'],
    'M4-W2-LogisticGrowth':['logistic_hasDerivAt']
  };
  // Verbatim lean_dft declaration excerpts, proof bodies omitted.
  // Copyright (c) 2026 Miguel A. L. Marques. All rights reserved. Apache-2.0.
  const remoteChoices={
    'QM.Finite.HellmannFeynman': [63,`theorem hellmann_feynman_of_gap (hH : ContDiff ℝ 2 H)
    (hsa : ∀ s, IsSelfAdjoint (H s)) (hEv : Continuous Ev) (hg : 0 < g)
    (hgap : ∀ s (e : ℝ) (v : E), v ≠ 0 → H s v = (e : ℂ) • v →
      e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (heu : H t u = (Ev t : ℂ) • u) :
    HasDerivAt Ev (inner ℂ u ((deriv H t) u)).re t`],
    'QM.ManyBody.Slater': [29,`lemma slater_eq_sum (φ : Fin N → Fin M → ℝ) (τ : Fin N → Fin M) :
    slater φ τ = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ j, φ j (τ (σ j))`],
    'QM.ManyBody.QuasiFree': [283,`theorem wick_slater {u : Matrix (Fin M) (Fin M) ℂ} (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (s : Finset (Fin M)) {n : ℕ} (i j : Fin n → Fin M) :
    inner ℂ (slaterState u s) (toFockCLM (creStr i * annStr j) (slaterState u s)) =
      (Matrix.of fun a b => rdm1 (slaterState u s) (i a) (j b)).det`],
    'QM.Green.Wick.Ordered': [143,`theorem sector_normalized {H : Matrix d d ℂ} (hh : H.IsHermitian) (V A B : Matrix d d ℂ)
    (β τ : ℝ) (l r : ℕ) :
    let K := matsubaraInsertion H V
    let D := fun t => heisIm H t V
    trace (K l (β - τ) * A * K r τ * B) / (partitionFn H β : ℂ) =
      trace (gibbs H β * block D l τ β * heisIm H τ A * block D r 0 τ * B)`],
    'QM.ManyBody.RDM2': [126,`theorem sum_rdm2_trace {N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ) :
    ∑ i, ∑ j, rdm2 Ψ (i, j) (i, j) = (N : ℂ) * ((N : ℂ) - 1)`],
    'DFT.Lattice.HK': [74,`theorem strong_hk {H0 : Matrix C C ℝ} (hH0 : H0.IsSymm) {n : V → C → ℝ} {v v' : V → ℝ}
    {ψ ψ' : C → ℝ}
    (hψ : IsGroundState (hamN H0 n v) ψ) (hψ' : IsGroundState (hamN H0 n v') ψ')
    (hN : ψ ⬝ᵥ ψ = 1) (hN' : ψ' ⬝ᵥ ψ' = 1) (hd : dens n ψ = dens n ψ')
    (hsupp : ∀ (w : V → ℝ) (κ : ℝ), (∀ c, ψ c ≠ 0 → ∑ i, w i * n i c = κ) → ∃ k, ∀ i, w i = k) :
    ∃ k, ∀ i, v i - v' i = k`],
    'QM.Finite.FluctuationDissipation': [112,`theorem symmetrizedWeight_eq_coth {β ω : ℝ} (hβ : 0 < β) (hω : ω ≠ 0) (A B : Matrix d d ℂ) :
    (orderedWeight b E β A B ω + orderedWeight b E β B A (-ω)) / 2 =
      (Real.tanh (β * ω / 2) : ℂ)⁻¹ * commutatorWeight b E β A B ω / 2`],
  };

  async function excerpt(t,s,i){
    const entry=s.name.split(':')[1];
    if(s.name.startsWith('lean_dft:')){
      const [repo,pin]=concordancePins.lean_dft;
      const target=s.url.split('#')[0].replace('/tree/','/blob/');
      const base=repo+'/blob/'+pin+'/';
      if(target!==base+entry.replaceAll('.','/')+(entry==='DFT.Lattice.HK'?'':'.lean'))return;
      if(remoteChoices[entry]){
        const [line,text]=remoteChoices[entry];
        return {line,text,url:target+(entry==='DFT.Lattice.HK'?'/Basic.lean':''),summary:'© 2026 Miguel A. L. Marques · Apache-2.0',
          notice:async()=>(await import('./excerpts.js')).license};
      }
    }
    // A vendored library: only its concordance selection, read and checked by Notation.
    if(s.url&&!s.name.startsWith('FormalChem:')){
      const ref=Notation.source(t);
      if(ref?.i!==i)return;
      return {line:concordance[t.id].line,text:await Notation.load(t,tr),url:ref.url,
        summary:concordance[t.id].lib+' · '+tr('署名与许可','Credits & licence'),notice:()=>Notation.credits(t.id)};
    }
    const selected=Notation.source(t)?.i===i?concordance[t.id]:null;
    const [key,file]=localChoices[entry]||[];
    const path=file?s.path+'/'+file:s.path;
    const theorem=key||selected?.name||(entry==='M3-VariationalPrinciple'?(t.id==='QM-02'?'rayleigh_ge_groundEnergy':'hellmann_feynman'):null);
    if(!theorem && !s.text)return;
    const raw=s.text??(await formalChem(s,tr)).files[path]?.text;
    if(!raw)return;
    const lines=raw.split('\n');
    const index=s.text?s.line-1:lines.findIndex(row=>row.match(/^(?:theorem|lemma|def) ([^\s:(]+)/)?.[1]===theorem);
    if(index<0)return;
    const text=leanStatement(lines,index);
    if(!text)return;
    const params=new URLSearchParams({id:t.id,source:i,lang:api.lang()});
    if(file)params.set('file',path);
    return {text,line:index+1,url:'source.html?'+params};
  }

  async function leaf(el,t,i) {
    const s=t.sources[i];
    const url=s.url||'source.html?'+new URLSearchParams({id:t.id,source:i,lang:api.lang()});
    el.innerHTML=`<small>${esc(originLabel(t,s,tr))}</small><h3>${esc(s.name)}</h3>
      <a target="_blank" rel="noopener" href="${esc(url)}">${tr('打开来源','Open source')} ↗</a>
      <pre>${tr('读取声明…','Loading declaration…')}</pre>`;
    const pre=el.querySelector('pre');
    try{
      const result=await excerpt(t,s,i);
      if(!el.isConnected)return;
      if(!result){pre.textContent=tr('此来源尚未定位选段，请打开原文件。','No excerpt selected. See the original source.');return;}
      const named=result.text.match(/^(?:lemma|theorem|def) ([^\s(]+)/);
      if(named)el.querySelector('h3').textContent=named[1];
      const a=el.querySelector('a');
      a.href=result.url+'#L'+result.line;
      a.textContent=tr('定位声明','View declaration')+' · L'+result.line+' ↗';
      pre.textContent=result.text;
      if(result.notice){
        el.querySelector('small').textContent=tr('上游声明选段，完整上下文见原文件','Upstream excerpt. See original for context.');
        const license=document.createElement('details');
        license.innerHTML='<summary></summary><pre></pre>';
        license.firstChild.textContent=result.summary;
        el.append(license);
        license.ontoggle=async()=>{
          if(!license.open)return;
          try{license.querySelector('pre').textContent=await result.notice();license.ontoggle=null;}
          catch(e){license.querySelector('pre').textContent=e.message;}
        };
      }
    }catch(e){pre.textContent=e.message;}
  }

  function variants(){
    const options=api.stars.filter(t=>t.sources.length>=2);
    if(!options.length){body.textContent=tr('暂未收录多来源条目。','No entries have multiple sources.');return;}
    const previous=star;
    star=AtlasSelection.pick(mode,options,previous);
    const [zh,en,cn,gloss]=readings[star.id]||['来源对照','Parallel sources','',''];
    const sources=star.sources.map((s,i)=>[i,s.name]);
    body.innerHTML=`<div class="mm-row">${choices(options)}${folio(star)}</div>
      <p class="mm-explain">${AtlasSelection.notice(star,previous)}
      ${tr('同一目录条目下的选段可能互补，不能据此断定命题等价。请核对原文件中的变量与假设。','Parallel sources may be complementary. Shared indexing does not establish equivalence. Check the enclosing contexts.')}</p>
      <section class="mm-folio"><div class="mm-note"><b>${tr(zh,en)} · ${esc(Atlas.statusLabel(star.status,tr))}</b><p>${tr(cn,gloss)}</p></div>
      ${copies.map((idx,i)=>`<section>${menu('copy',i?tr('右页来源','Right source'):tr('左页来源','Left source'),sources,idx,i)}<article></article></section>`).join('')}</section>`;
    body.querySelectorAll('article').forEach((el,i)=>leaf(el,star,copies[i]));
  }
  return {init,open};
})();
