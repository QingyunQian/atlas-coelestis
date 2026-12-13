// Editorial links are scoped to a catalogue ID and a notation label. Never infer
// a physical quantity from the spelling of an identifier in an unrelated proof.
window.Lexicon=(()=>{
  const esc=Atlas.escape,book=document.createElement('dialog');
  let api,tr,mode,pool,selected;
  const titles={
    symbols:['万象符号志','Lexicon of symbols'],
    hypotheses:['假设图谱','Atlas of hypotheses'],
    limitsLab:['理论极限','Limiting regimes']
  };
  // [display, bilingual sense, unit, definition, {entry: [formula keys, Lean spelling]}].
  // An empty Lean spelling is an explicit physical reading outside the declaration.
  const symbols=[
    ['β',['逆温度','Inverse temperature'],'J⁻¹',
      ['β = 1/(kᵦT)。与单粒子能量相乘，得到指数中的无量纲数。','β = 1/(kᵦT). Multiplication by a single-particle energy gives a dimensionless exponent.'],
      {'SM-01':['β','β'],'SM-02':['β β⁻¹','β'],'SM-03':['d/dβ','β'],'SM-07':['β','β']}],
    ['Z',['正则配分函数','Canonical partition function'],'1',
      ['Z = ∑ᵢ exp(−βEᵢ)。有限状态下它归一化概率。无穷阶梯还需检查级数收敛。','Z = ∑ᵢ exp(−βEᵢ). For finitely many states, it normalizes the probabilities. An infinite ladder additionally requires convergence.'],
      {'SM-01':['','Z → boltz'],'SM-07':['Z','partitionFunction']}],
    ['T',['热力学温度','Absolute temperature'],'K',
      ['下标可以标记两次测量或两个热库。光谱中的弛豫时间 T₂ 另列。','Subscripts can label two measurements or two reservoirs. Spectroscopic relaxation time T₂ has a separate entry.'],
      {'SM-04':['T','T'],'SM-05':['T','T'],'SM-08':['T','T'],'RT-01':['T₁ T₂','T₁, T₂'],'TH-07':['T T²','T'],'TH-10':['Tᶜ Tᴴ','TC, TH'],'TH-15':['T','T'],'EC-07':['T','T'],'PS-05':['T','T']}],
    ['kᵦ',['玻尔兹曼常数','Boltzmann constant'],'J K⁻¹',
      ['把温度换算成单粒子热能尺度。下列形式化命题使用实参数，未固定其数值。','Converts temperature to the thermal energy scale per particle. These statements use real parameters without assigning a numerical constant.'],
      {'SM-05':['k','k'],'EC-07':['kᵦ','k_B'],'PS-05':['k','k'],'AM-14':['','']}],
    ['R',['摩尔气体常数','Molar gas constant'],'J mol⁻¹ K⁻¹',
      ['R = Nₐ kᵦ。RT 是每摩尔的热能尺度，在反应速率、相平衡和电化学中常见。','R = Nₐ kᵦ. The molar thermal energy scale RT appears in kinetics, phase equilibrium and electrochemistry.'],
      {'RT-01':['R','R'],'TH-07':['R','R'],'TH-15':['R','R'],'SM-08':['R','R']}],
    ['Nₐ',['阿伏伽德罗常数','Avogadro constant'],'mol⁻¹',
      ['每摩尔的粒子数。双电层模型中，cNₐ 将物质的量浓度换算成粒子数密度。','Number of entities per mole. In the double-layer model cNₐ converts amount concentration to number density.'],
      {'EC-07':['Nₐ','N_A']}],
    ['e',['元电荷','Elementary charge'],'C',
      ['正的电荷单位。带符号的价数乘以 e 给出离子电荷。','The positive unit of charge. Multiplying by a signed valence gives the ionic charge.'],
      {'EC-07':['e','e']}],
    ['ℏ',['约化普朗克常数','Reduced Planck constant'],'J s',
      ['ℏ = h/(2π)。谐振子中 ε = ℏω，选读声明把能级间距 ε 当作参数。','ℏ = h/(2π). In an oscillator ε = ℏω. The selected statement takes the spacing ε as a parameter.'],
      {'SM-07':['ε','ε'],'AM-14':['',''],'MR-10':['','']}],
    ['c',['真空光速','Speed of light in vacuum'],'m s⁻¹',
      ['比较速度时采用无量纲比 v/c。能量与动量的关系中，pc 具有能量的量纲。','Compare speeds through v/c. The product pc has units of energy in the energy–momentum relation.'],
      {'SR-06':['',''],'SR-10':['','']}],
    ['λ',['波长','Wavelength'],'m',
      ['在布拉格条件中，nλ 等于相邻晶面的光程差。这里的 λ 与本征值和微扰参数分开编索。','In the Bragg condition nλ is the path difference between neighbouring planes. Eigenvalues and perturbation parameters have separate entries.'],
      {'SS-01':['λ','lam'],'SR-10':['','']}],
    ['λₘᵢₙ',['最低本征值','Least eigenvalue'],'J',
      ['当 H 表示哈密顿量时，最低本征值给出基态能量。这里用有限谱的下确界表示。','For a Hamiltonian H, its least eigenvalue is the ground energy. Here it is written as the infimum of a finite spectrum.'],
      {'QM-02':['λₘᵢₙ','⨅ i, hH.eigenvalues i']}],
    ['λ',['微扰参数','Perturbation parameter'],'1',
      ['考察 H₀ + λV。若 V 与 H₀ 同量纲，λ 无量纲，命题仅要求它为实数。','In H₀ + λV, λ is dimensionless if V and H₀ have the same units. Lean takes a real number.'],
      {'QM-04':['λ','lam']}],
    ['T₂',['横向弛豫时间','Transverse relaxation time'],'s',
      ['洛伦兹线型按角频率计的半高全宽为 2/T₂。','In angular frequency the full width at half maximum of this Lorentzian is 2/T₂.'],
      {'SP-02':['T₂','T2']}],
    ['d',['晶面间距','Interplanar spacing'],'m',
      ['晶面法线方向相邻平面间的距离。倒易空间中相应长度为 2π/d。','Normal distance between successive planes. The reciprocal length in this convention is 2π/d.'],
      {'SS-01':['d','d']}],
    ['η',['过电位','Overpotential'],'V',
      ['电极电位相对平衡值的偏移。Tafel 示例采用阳极方向为正。','Electrode potential relative to equilibrium. The Tafel example takes the anodic direction as positive.'],
      {'EC-01':['η','eta'],'EC-02':['','eta']}],
    ['D',['扩散系数','Diffusion coefficient'],'m² s⁻¹',
      ['在爱因斯坦关系中 D = μ kᵦT，μ 表示单位外力产生的漂移速度。','In the Einstein relation D = μ kᵦT, μ is drift velocity per unit applied force.'],
      {'PS-05':['D','diffusionCoefficient'],'DD-02':['','']}]
  ];
  // Conditions refer to the selected result, not to every version of a theory.
  const hypotheses=[
    ['β > 0',['逆温度为正','Positive inverse temperature'],
      ['有限和在负 β 时仍可归一化。无上界、等间距的谐振子谱在 β ≤ 0 时配分级数发散。','A finite sum can still normalize for negative β. For an unbounded, equally spaced oscillator ladder the partition sum diverges at β ≤ 0.'],
      {'SM-01':'hβ','SM-02':'hβ','SM-03':'hβ','SM-07':'hβ'}],
    ['T > 0',['温度为正','Positive temperature'],
      ['这里只列选读声明明确给出的正性条件。相同的 T 记号可能在别处表示时间。','Only explicit temperature positivity assumptions in selected declarations are listed. Elsewhere T may denote time.'],
      {'SM-04':'_hT','SM-05':'hT','RT-01':'hT₁, hT₂','TH-07':'hT','TH-10':'_hTC, _hTC_lt_TH','EC-07':'hT'}],
    ['H = H†',['厄米性','Hermiticity'],
      ['有限维厄米性给出实谱。撤掉这个条件时，瑞利商的实部可能低于最小实本征值。','A finite Hermitian matrix has real spectrum. Without Hermiticity the real Rayleigh quotient can fall below every real eigenvalue.'],
      {'QM-02':'hH','QM-04':'hH0, hV'}],
    ['ψ ≠ 0',['非零试探态','Nonzero trial state'],
      ['零向量使通常的瑞利商成为 0/0。这个商对非零缩放不变，无需归一化。','The zero vector gives 0/0 in the usual Rayleigh quotient. Nonzero rescaling leaves the quotient unchanged, so unit norm is unnecessary.'],
      {'QM-02':'hψ'}],
    ['⟨γ, γ⟩ = 1',['本征态路径归一化','Normalized eigenstate path'],
      ['沿参数路径，范数平方为常数一。求导时两项随之相消。','The squared norm is constant along the path. Its derivative cancels two terms.'],
      {'QM-04':'hnorm'}],
    ['d, λ > 0',['正晶面间距与波长','Positive spacing and wavelength'],
      ['可约去两边的非零分母。让 d 为零后，倒易晶格长度 2π/d 失去物理意义。','Positive lengths allow cancellation of denominators. The reciprocal spacing 2π/d has no physical meaning at d = 0.'],
      {'SS-01':'hd, hlam'}],
    ['|t₁| ≠ |t₂|',['跃迁幅度的模不同','Unequal hopping magnitudes'],
      ['保证 SSH 模型的能隙为正。相等时，在适当的波矢处能隙可闭合。','This ensures a positive SSH gap. For equal magnitudes the gap can close at a suitable wave vector.'],
      {'SS-05':'ht'}],
    ['θ + θᵥ = 1',['位点总量归一化','Site balance'],
      ['被占据的位点和空位组成全部位点。调整总量会改变吸附等温式中的归一化。','Occupied and vacant fractions exhaust the sites. Changing their total changes the normalization of the isotherm.'],
      {'SF-01':'hsite'}],
    ['T₂ > 0',['弛豫时间为正','Positive relaxation time'],
      ['T₂ 决定洛伦兹峰宽。取零时通常的倒数时间尺度无定义。','T₂ determines the Lorentzian width. A zero time gives no ordinary reciprocal time scale.'],
      {'SP-02':'hT'}],
    ['n₀ ≠ 0',['基准数密度非零','Nonzero reference density'],
      ['基准数密度约去后，两处浓度比只取决于高度差与模型参数。','Cancelling the reference density leaves a concentration ratio determined by height difference and model parameters.'],
      {'PS-06':'hn'}],
    ['k₀, f > 0',['阳极极限的参数','Anodic limit parameters'],
      ['正的 k₀ 使前向电流非零，f 为正使 exp(−fη) 在 η 趋向正无穷时衰减。','Positive k₀ keeps the forward current nonzero. Positive f makes exp(−fη) decay as η tends to positive infinity.'],
      {'EC-02':'hk0, hf'}]
  ];
  const limits=[
    {name:['谐振子 · 经典热容','Oscillator · classical heat capacity'],ids:['SM-07','SM-05'],max:7,
      x:'x = ℏω/(kᵦT)',y:'C/kᵦ',formula:'x² exp(x) / (exp(x) − 1)² → 1',
      value:x=>x*x*Math.exp(x)/Math.expm1(x)**2,approx:()=>1,
      note:['一个正则谐振子。固定 ω > 0，升温使 x 趋零。经典限值来自两个二次项各贡献 kᵦ/2。','One canonical oscillator at fixed ω > 0. Heating drives x to zero. Each of two quadratic terms contributes kᵦ/2 in the classical limit.'],
      proof:['SM-07',235,'tendsto_einsteinFn_zero']},
    {name:['相对论 · 低速动能','Relativity · slow motion'],ids:['SR-06'],max:.94,
      x:'x = v/c',y:'K/(mc²)',formula:'1/√(1 − x²) − 1 ∼ x²/2',
      value:x=>{const s=Math.sqrt(1-x*x);return x*x/(s*(1+s));},approx:x=>x*x/2,
      note:['静质量 m > 0，速度低于光速。将滑尺向左推，比较低速下的动能。高速度时牛顿近似偏低。','For a positive rest mass below light speed, move left to compare kinetic energies at low speed. Newtonian mechanics underestimates the high-speed result.'],
      ref:['OpenStax · 28.6','https://openstax.org/books/college-physics/pages/28-6-relativistic-energy']},
    {name:['费米占据 · 稀薄极限','Fermi occupation · dilute limit'],ids:['BS-02','SM-01'],max:1,
      x:'x = exp(β(μ − ε))',y:'⟨n⟩',formula:'x/(1 + x) ∼ x',
      value:x=>x/(1+x),approx:x=>x,
      note:['单个费米子态，μ 为化学势，ε 为能量。固定 β 和 ε，降低逸度使 x 趋零，占据数趋近玻尔兹曼近似。所列条目仅供延伸阅读。','One fermionic state of energy ε at chemical potential μ. At fixed β and ε, lowering fugacity drives x to zero and gives the Boltzmann approximation. Entries below are related reading.'],
      ref:['UC Irvine · 3, §28–31','https://ps.uci.edu/~cyu/p224/LectureNotes/lecture3/lecture3.pdf#page=6']},
    {name:['电化学 · 阳极 Tafel 极限','Electrochemistry · anodic Tafel limit'],ids:['EC-02','EC-01'],max:9,
      x:'x = fη',y:'j / j₊',formula:'1 − exp(−x) → 1',
      value:x=>-Math.expm1(-x),approx:()=>1,
      note:['正反支共用 k₀ > 0，f > 0。向右增加阳极过电位 η，反向电流相对前向电流按指数衰减。','Both branches share k₀ > 0, with f > 0. Move right to increase anodic overpotential η. The reverse-to-forward ratio decays exponentially.'],
      proof:['EC-02',89,'netAnodicCurrent_ratio_tendsto_one']}
  ];
  const has=(data,id)=>data.some(row=>Object.hasOwn(row.at(-1),id));
  const hasSymbols=id=>has(symbols,id),hasHypotheses=id=>has(hypotheses,id);
  const idsOf=row=>(row.ids||Object.keys(row.at(-1))).filter(id=>api.byId.has(id));
  const byLabel=(id,label)=>symbols.find(row=>row.at(-1)[id]?.[0].split(' ').includes(label));
  const title=row=>row.name?tr(...row.name):row[0]+'　'+tr(...row[1]);
  const find=q=>book.querySelector(q);
  function init(context){
    api=context;tr=api.tr;book.className='atlas-volume';book.id='lexicon';
    book.setAttribute('aria-labelledby','lx-title');document.body.append(book);
    book.onclick=e=>{
      const b=e.target.closest('button');
      if(!b)return;
      const {action,id}=b.dataset;
      if(action==='project'){book.close();api.project(title(selected),idsOf(selected));}
      else if(action==='close')book.close();
      else if(id){
        const star=api.byId.get(id);
        book.close();
        if(action==='formula')api.formula(star);
        else if(action==='experiment')Experimentum.open('limits',star);
        else api.select(star);
      }
    };
  }
  function open(key,star=api.selected(),row){
    mode=key;
    pool=({symbols,hypotheses,limitsLab:limits})[key].filter(r=>idsOf(r).length);
    const candidates=[...new Set(pool.flatMap(idsOf))].map(id=>api.byId.get(id));
    const focus=AtlasSelection.pick(key,candidates,star);
    const choice=row||pool.find(r=>idsOf(r).includes(focus?.id));
    book.innerHTML=`<header><span aria-hidden="true">☙　✧　❧</span><h2 id="lx-title">${tr(...titles[key])}</h2>
      <button data-close data-action="close" autofocus aria-label="${tr('关闭','Close')}">×</button></header>
      <div class="atlas-leaf"><small data-notice>${focus?AtlasSelection.notice(focus,star):tr('本卷暂无可用条目。','No matching entries in this edition.')}</small>
      <select aria-label="${tr('选择条目','Choose entry')}"></select><article></article></div>`;
    const picker=find('select');
    for(const r of pool)picker.add(new Option(title(r),pool.indexOf(r)));
    picker.onchange=()=>{find('[data-notice]').textContent='';draw(pool[+picker.value]);};
    if(choice){picker.value=String(pool.indexOf(choice));draw(choice);}
    else picker.hidden=true;
    if(!book.open)book.showModal();
    find('.atlas-leaf').scrollTop=0;
  }
  function draw(row){
    selected=row;
    const ids=idsOf(row);
    const label=mode==='symbols'?tr('同一物理量','Same quantity'):mode==='hypotheses'?tr('所选命题的明确条件','Explicit conditions in selected results'):tr('相关条目','Related entries');
    find('article').innerHTML=(mode==='limitsLab'?chart(row):`
      <div class="lx-entry"><div aria-hidden="true">${row[0]}</div><div><h3>${tr(...row[1])}</h3>
      ${mode==='symbols'?'<em>'+tr('常用 SI 单位','Usual SI unit')+'　'+row[2]+'</em>':''}
      <p>${tr(...row.at(-2))}</p></div></div>
      <small>${mode==='symbols'?tr('按条目核对词义。单位属于物理解读，Lean 中的实参数未必编码量纲。','Meanings are curated per entry. Physical units may be absent from the Lean types.'):
        tr('节选自具名声明。列出条件不意味着它是最弱条件，演示只检查指定模型。','Selected statements only. A listed condition need not be minimal. Experiments test only the stated model.')}</small>`)+
      `<div class="lx-bar"><b>${label} · ${ids.length}</b><button data-action="project">${tr('映至星图','Show on map')} ↗</button></div>
      ${ids.map(id=>{
        const t=api.byId.get(id),code=mode==='limitsLab'?null:mode==='symbols'?row.at(-1)[id][1]:row.at(-1)[id];
        return `<section><button data-id="${id}">${esc(id+' · '+t.name)} ↗</button>
          ${code===null?'':code?'<code>Lean　'+esc(code)+'</code>':'<small>'+tr('物理解读','Physical interpretation')+'</small>'}
          ${Research.hasFormula(id)?`<button data-id="${id}" data-action="formula">${tr('读声明','Statement')}</button>`:''}
          ${mode==='hypotheses'&&trials.has(id)&&trials.get(id)===row[0]&&Experimentum.has(id)?`<button data-id="${id}" data-action="experiment">${tr('撤去条件','Test condition')}</button>`:''}</section>`;
      }).join('')}`;
    if(mode==='limitsLab')plot(row);
  }
  // Offer the experimental switch only when it matches the indexed hypothesis.
  const trials=new Map([['SM-01','β > 0'],['QM-02','H = H†'],['QM-04','⟨γ, γ⟩ = 1'],['SS-01','d, λ > 0'],
    ['SS-05','|t₁| ≠ |t₂|'],['SF-01','θ + θᵥ = 1'],['SP-02','T₂ > 0'],['PS-06','n₀ ≠ 0']]);
  function chart(r){
    let source;
    if(r.proof){
      const [id,line,name]=r.proof,ref=Notation.source(api.byId.get(id));
      if(ref)source=`<a href="${esc(ref.url)}#L${line}" target="_blank" rel="noopener">Lean · ${name} ↗</a>`;
    }else source=`${tr('数值对照，未核实对应的 Lean 极限定理。','Illustration only. No Lean limit verified here.')}
      <a href="${r.ref[1]}" target="_blank" rel="noopener">${r.ref[0]} ↗</a>`;
    return `<h3>${r.formula}</h3><div class="lx-plot">
      <div><svg viewBox="0 0 360 186" aria-hidden="true"></svg>
      <label>${r.x}<input type="range" min="1" max="1000" value="580" aria-label="${r.x}"></label></div>
      <div><output></output><p>${tr(...r.note)}</p><small>${source||tr('源码链接待核对','Source link under review')}</small></div></div>`;
  }
  function plot(r){
    const svg=find('svg'),slider=find('input'),readout=find('output');
    const top=Math.max(r.value(r.max),r.approx(r.max))*1.08;
    const X=t=>32+310*t,Y=y=>157-137*y/top;
    const curve=(f,dash)=>'<polyline fill="none" stroke-width="2" stroke="'+(dash?'#853922':'#173954')+'" stroke-dasharray="'+(dash?'6 4':'none')+'" points="'+
      Array.from({length:201},(_,i)=>{const t=Math.max(.00001,i/200);return X(t)+','+Y(f(t*r.max));}).join(' ')+'"/>';
    svg.innerHTML=`<path d="M32 12V157H351" stroke="currentColor" fill="none"/>
      <text x="38" y="15">${r.y}</text><text x="28" y="175">0</text><text x="348" y="175" text-anchor="end">${r.max}</text>
      ${curve(r.value,false)}${curve(r.approx,true)}<g></g>`;
    const indicator=svg.querySelector('g');
    slider.oninput=()=>{
      const t=+slider.value/1000,x=t*r.max,a=r.value(x),b=r.approx(x);
      const fmt=n=>String(+n.toPrecision(5));
      indicator.innerHTML=`<path d="M${X(t)} 20V157" stroke="#815b31" stroke-dasharray="2 3"/>
        <circle fill="#173954" cx="${X(t)}" cy="${Y(a)}" r="4"/>
        <rect x="${X(t)-3}" y="${Y(b)-3}" width="6" height="6" fill="#853922"/>`;
      slider.setAttribute('aria-valuetext',fmt(x));
      readout.innerHTML=`x = ${fmt(x)}<br>●　${tr('实线 · 模型','Solid · model')}　${fmt(a)}<br>
        <span>■　${tr('虚线 · 近似','Dashed · approximation')}　${fmt(b)}</span><br>
        ${tr('绝对差','Absolute difference')}　${fmt(Math.abs(a-b))}`;
    };
    slider.oninput();
  }
  // The formula reader calls this after its own token events have been bound.
  function bind(area,t){
    if(!hasSymbols(t.id)&&!hasHypotheses(t.id))return;
    const nav=document.createElement('nav');nav.className='lx-cross';
    area.querySelector('[role=status]').after(nav);
    if(hasSymbols(t.id)){
      const button=document.createElement('button');nav.append(button);
      function update(){
        const key=area.querySelector('.rs-keys [aria-pressed=true]')?.textContent;
        const row=byLabel(t.id,key);
        button.textContent=tr('符号志','Lexicon')+(row?' · '+row[0]:'')+' ↗';
        button.onclick=()=>{area.closest('dialog').close();open('symbols',t,row);};
      }
      for(const node of area.querySelectorAll('.rs-token')){
        for(const event of ['pointerenter','click','focus'])node.addEventListener(event,update);
      }
      update();
    }
    if(hasHypotheses(t.id)){
      const button=document.createElement('button');button.textContent=tr('假设图谱','Hypotheses')+' ↗';
      button.onclick=()=>{area.closest('dialog').close();open('hypotheses',t);};
      nav.append(button);
    }
  }
  return {init,open,hasSymbols,hasHypotheses,bind};
})();
