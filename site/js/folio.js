const plates = {
    "QI-11":[
      '<mo>|</mo><mi>S</mi><mo>|</mo><mo>≤</mo><mn>2</mn><msqrt><mn>2</mn></msqrt>',
      'QI-11.2 · 双方共享有限维量子态，各自从两种二元测量中选择一种。将一方的两个测量结果标签对调，S 变号，上界就给出了下界。',
      'QI-11.2 · Each party chooses between two binary measurements on a shared finite-dimensional state. Swapping the outcome labels for both of Alice’s settings reverses S, so the upper bound also gives the lower bound.'],
    "QI-04":[
      '<mo>|</mo><mi>S</mi><mo>|</mo><mo>≤</mo><mn>2</mn>',
      'QI-04.2 · 双方各有两种测量设置，结果为 ±1。局域确定性策略及其概率混合都满足此界。Lean-QIT 给出了单侧上界，Atlas Coelestis 补全了下界。',
      'QI-04.2 · Each party chooses one of two settings and obtains ±1. The bound holds for local deterministic strategies and their mixtures. Atlas Coelestis derives the lower bound using Lean-QIT’s upper bound.'],
    "QM-02":[
      '<msub><mi>λ</mi><mi>min</mi></msub><mo>(</mo><mi>H</mi><mo>)</mo><mo>≤</mo><mfrac><mrow><mi>Re</mi><mo stretchy="false">⟨</mo><mi>ψ</mi><mo>,</mo><mi>H</mi><mi>ψ</mi><mo stretchy="false">⟩</mo></mrow><msup><mrow><mo>‖</mo><mi>ψ</mi><mo>‖</mo></mrow><mn>2</mn></msup></mfrac>',
      '在有限维厄米系统中，每个非零试探态都给出基态能量的上界。取基态时，等号成立。',
      'For a finite Hermitian matrix, any nonzero trial state gives an upper bound on the ground energy. A ground state attains the bound.'],
    "QM-04":[
      '<mfrac><mrow><mi>d</mi><mi>E</mi></mrow><mrow><mi>d</mi><mi>λ</mi></mrow></mfrac><mo>=</mo><mi>Re</mi><mo stretchy="false">⟨</mo><mi>γ</mi><mo>,</mo><mi>V</mi><mi>γ</mi><mo stretchy="false">⟩</mo>',
      '设 H(λ) = H₀ + λV，H₀ 与 V 为有限维厄米矩阵。沿可微的归一化本征态 γ，能量的变化率等于扰动 V 的期望值。',
      'Let H(λ) = H₀ + λV with finite Hermitian matrices H₀ and V. Along a differentiable, normalized eigenstate γ, the energy derivative equals the expectation of V.'],
    "EM-02":[
      '<mo>#</mo><mo>{</mo><mi>i</mi><mo>:</mo><msub><mi>λ</mi><mi>i</mi></msub><mo>∉</mo><mo>{</mo><mn>0</mn><mo>,</mo><mn>1</mn><mo>}</mo><mo>}</mo><mo>≤</mo><mo>|</mo><mi>A</mi><mo>|</mo>',
      '对有限维厄米投影 P，环境子块 Pₑₑ 的本征值中，异于 0 和 1 的个数按重数计不超过片段 A 的维数。',
      'For a finite Hermitian projector P, the eigenvalues of its environment block outside {0, 1}, counted with multiplicity, number at most the dimension of fragment A.']
};

function annotation(id,zh) {
  if(!plates[id])return '';
  const [formula,cn,en]=plates[id];
  return '<math display="block">'+formula+'</math><p class="gloss">'+(zh?cn:en)+'</p>';
}

// Read from the exported declaration line, including consecutive theorems
// in a local module. Stop at the next top-level command.
function mountExcerpt(leaf,th,tr) {
  if(!plates[th.id])return;
  const source=th.sources.find(s=>s.line && (s.text || s.path));
  if(!source)return;
  const details=document.createElement('details');
  const summary=document.createElement('summary');
  summary.textContent='Lean 4 · '+tr('证明节选','Proof excerpt');
  const name=document.createElement('code');
  name.textContent=(source.path?'vendor/FormalChem/'+source.path:source.name)+'#L'+source.line;
  const pre=document.createElement('pre');
  details.append(summary,name,pre);
  leaf.querySelector('.gloss').after(details);
  let loading=false;
  details.ontoggle=async()=>{
    if(!details.open || loading)return;
    loading=true;
    pre.textContent=tr('载入源码…','Loading source…');
    try {
      const text=source.text ?? (await formalChem(source,tr)).files[source.path]?.text;
      const lines=text?.split('\n').slice(source.line-1);
      if(!lines?.[0]?.startsWith('theorem '))throw new Error(tr('找不到对应声明','Declaration not found'));
      const end=lines.findIndex((line,i)=>i>0 && /^\S/.test(line) && !(source.text && line.startsWith('theorem ')));
      pre.textContent=lines.slice(0,end<0?lines.length:end).join('\n').trimEnd();
      details.ontoggle=null;
    } catch(error) {
      pre.textContent=tr('无法加载节选 · ','Excerpt unavailable · ')+error.message;
      loading=false;
    }
  };
}
