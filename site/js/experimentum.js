// Movable plates. All curves are evaluations of the models printed beside them.
window.Experimentum = (() => {
  'use strict';
  let api, tr, book, id, mode, values, trial, drag;
  const pi = Math.PI, rad = pi / 180;
  const fmt = (v, n=3) => (Math.abs(v)<.5*10**-n ? 0 : v).toFixed(n).replace(/^-/, '−');
  const seq = (n,fn) => Array.from({length:n},(_,i)=>fn(i)).join('');
  const ink = '#19354d', red = '#8b3823', green = '#326355';
  const path=(d,c=ink,w=1.6,dash='')=>`<path d="${d}" stroke="${c}" stroke-width="${w}" stroke-dasharray="${dash}" fill="none"/>`;
  const line=(x,y,u,v,...style)=>path(`M${x} ${y}L${u} ${v}`,...style);
  const text=(x,y,label,c=ink,anchor='middle')=>`<text x="${x}" y="${y}" fill="${c}" text-anchor="${anchor}">${label}</text>`;
  const dot=(x,y,r=5,c=red)=>`<circle cx="${x}" cy="${y}" r="${r}" stroke="${c}" stroke-width="1.4" fill="#f3e0b9"/><circle cx="${x}" cy="${y}" r="${r*.54}" fill="${c}"/>`;
  const ellipse=(x,y,rx,ry,c=ink)=>`<ellipse cx="${x}" cy="${y}" rx="${rx}" ry="${ry}" fill="none" stroke="${c}"/>`;
  const curve=(x,y,fn,c=ink,w=2,dash='')=>path(seq(161,i=>{
    const t=i/160;
    return (i?'L':'M')+x(t).toFixed(2)+' '+y(fn(t)).toFixed(2);
  }),c,w,dash);

  // Horizontal coordinates always span the first slider's full domain.
  function plot(lo,hi,xLabel,yLabel,left,right) {
    const x=t=>50+360*t, y=v=>236-200*(v-lo)/(hi-lo);
    const base=seq(5,i=>line(50,36+50*i,410,36+50*i,ink,.55,'2 5'))+
      seq(21,i=>line(x(i/20),236,x(i/20),236+(i%5?4:9),ink,.9))+
      seq(21,i=>line(50,36+i*10,i%5?46:42,36+i*10,ink,.9))+
      path('M50 22V236H418',ink,1.3)+text(46,16,yLabel)+text(230,266,xLabel)+text(50,264,left)+text(410,264,right)+
      text(38,42,hi,ink,'end')+text(38,240,lo,ink,'end')+
      (lo<0&&hi>0?line(50,y(0),410,y(0),ink,.8)+text(38,y(0)+5,0,ink,'end'):'');
    const mark=(u,v)=>line(x(u),236,x(u),y(v),red,1,'4 4')+dot(x(u),y(v));
    return {x,y,base,mark,draw:(...args)=>curve(x,y,...args)};
  }
  function bars(a,names,max=1) {
    const dx=350/a.length;
    return path('M52 30V229H414')+text(40,40,max,ink,'end')+text(40,233,'0',ink,'end')+
      seq(4,i=>line(52,35+i*48.5,407,35+i*48.5,ink,.6,'2 5'))+
      seq(a.length,i=>{
        const x=55+(i+.5)*dx,h=a[i]*194/max, w=Math.min(64,dx*.56);
        return `<rect x="${x-w/2}" y="${229-h}" width="${w}" height="${h}" fill="url(#exp-hatch)" stroke="${ink}"/>`+
          text(x,219-h,fmt(a[i],2),red)+text(x,256,names[i]);
      });
  }
  const demos = {
    'QM-02':{
      name:['变分原理','Rayleigh–Ritz'], formula:'R(ψ) = Re ⟨ψ, Hψ⟩ / ‖ψ‖²',
      controls:[['试探角 θ','Trial angle θ',0,180,1,45,'°']],
      assumptions:[['厄米性','Hermiticity','hH'],['非零试探态','Nonzero state','hψ']],
      description:['参照 H = diag(0, 1)，ψ = (cos θ, sin θ)。沿曲线拖动，寻找能量最低的方向。','Reference H = diag(0, 1), ψ = (cos θ, sin θ). Drag along the curve to find the lowest energy.'],
      calc([a],[bad,zero]){
        const p=plot(bad?-1:0,bad?2:1,'θ','R','0°','180°'), u=a/180;
        const f=t=>Math.sin(t*pi)**2-(bad?Math.sin(2*pi*t):0);
        const v=f(u);
        if(zero)return [p.base+text(230,131,'ψ = (0, 0)   ·   0 / 0',red),'‖ψ‖² = 0',
          tr('零向量没有方向。通常的 Rayleigh 商在此无定义，Lean 的全定义除法约定不赋予它物理意义。','The zero vector has no direction. The usual Rayleigh quotient is undefined here, even though Lean makes division total.')];
        const eq=Math.abs(v)<1e-10;
        return [p.base+p.draw(f)+p.mark(u,v),'R = '+fmt(v)+'   '+(eq?'=':v<0?'<':'≥')+'   0',
          bad?tr('换成上三角矩阵 H = [[0, −2], [0, 1]]。本征值仍是 0、1，但 θ = 45° 时商为 −½，低于最小本征值。','Use H = [[0, −2], [0, 1]]. Its eigenvalues are still 0 and 1. At 45° the quotient is −½, below both eigenvalues.'):
            eq?tr('等号成立。试探态落在基态子空间。','Equality. The trial state lies in the ground eigenspace.'):tr('能量差为 sin² θ。试试 0° 或 180°。','The excess energy is sin² θ. Try 0° or 180°.'),eq&&!bad];
      }
    },
    'QM-04':{
      name:['能量的切线','Hellmann–Feynman'],formula:'E₋(λ) = −√(1 + λ²)',
      controls:[['微扰参数 λ','Perturbation λ',-2,2,.01,.75,'']],
      assumptions:[['本征态归一化','Normalized eigenstate','hnorm']],
      description:['H = [[λ, 1], [1, −λ]]，V = diag(1, −1)。红线是下支的切线。','H = [[λ, 1], [1, −λ]], V = diag(1, −1). The red tangent follows the lower branch.'],
      calc([l],[bad]){
        const p=plot(-3,3,'λ','E','−2','2'), f=t=>Math.hypot(1,4*t-2);
        const u=(l+2)/4, v=-f(u), slope=l/v;
        const tangent=t=>v+slope*(4*t-2-l);
        return [p.base+p.draw(f,green,1.5)+p.draw(t=>-f(t))+p.draw(tangent,red,1.6,'6 3')+p.mark(u,v),
          'E′ = '+fmt(slope)+'   ·   ⟨V⟩ = '+fmt((bad?4:1)*slope),
          bad?tr('将 γ 换成 2γ。能量曲线没变，内积却放大了四倍。λ = 0 时两者恰好都为零。','Replacing γ by 2γ leaves E unchanged and quadruples the inner product. At λ = 0 both values happen to vanish.'):
            tr('切线斜率为 −λ/√(1 + λ²)，等于归一化下支态中 V 的期望值。','The slope −λ/√(1 + λ²) equals the expectation of V in the normalized lower state.')];
      }
    },
    'QM-10':{
      name:['自旋与布洛赫球','Spin on the Bloch sphere'],formula:'r = (⟨σₓ⟩, ⟨σᵧ⟩, ⟨σz⟩)',
      controls:[['极角 θ','Polar angle θ',0,180,1,56,'°'],['方位角 φ','Azimuth φ',0,360,1,35,'°']],
      assumptions:[['泡利指标不同','Distinct Pauli indices','k ≠ l']],
      description:['横向拖动改变方位角，纵向拖动改变极角。三个分量是泡利矩阵的期望值，下面另列所选矩阵的反对易子。','Drag horizontally for azimuth and vertically for polar angle. The coordinates are Pauli expectations. The anticommutator is shown separately.'],
      calc([a,b],[bad]){
        const s=Math.sin(a*rad), x=s*Math.cos(b*rad), y=s*Math.sin(b*rad), z=Math.cos(a*rad);
        const project=(x,y,z)=>[220+105*(.8*x-.6*y),137+105*(.6*.4*x+.8*.4*y-Math.sqrt(.84)*z)];
        const point=project(x,y,z), foot=project(x,y,0);
        const globe=ellipse(220,137,105,105)+ellipse(220,137,105,42)+
          seq(6,i=>{const f=t=>project(Math.sin(t*2*pi)*Math.cos(i*pi/6),Math.sin(t*2*pi)*Math.sin(i*pi/6),Math.cos(t*2*pi));return curve(t=>f(t)[0],t=>f(t)[1],t=>t,ink,.55,'2 3');})+
          [[1,0,0],[0,1,0],[0,0,1]].map((axis,i)=>line(...project(...axis.map(v=>-v)),...project(...axis.map(v=>1.16*v)),ink,1.1)+text(...project(...axis.map(v=>1.29*v)),'xyz'[i])).join('')+
          line(220,137,...foot,green,1,'4 3')+line(...foot,...point,green,1,'4 3')+
          line(220,137,...point,red,2)+dot(...point,6);
        return [globe,'r = ('+[x,y,z].map(v=>fmt(v,2)).join(', ')+')　·　'+(bad?'{σₓ, σₓ} = 2I':'{σₓ, σz} = 0'),
          bad?tr('选择同一方向。σₓ² = I，因此 {σₓ, σₓ} = 2I，与球面上的状态无关。','Choose the same axis twice. Since σₓ² = I, {σₓ, σₓ} = 2I for every state.'):
            tr('不同方向满足 {σₓ, σz} = 0。转动状态会改变坐标，却不会改变矩阵恒等式。','Distinct axes give {σₓ, σz} = 0. The coordinates move while this matrix identity stays fixed.')];
      }
    },
    'MB-11':{
      name:['施密特权重','Schmidt weights'],formula:'ψ = cos α |00⟩ + sin α |11⟩',
      controls:[['混合角 α','Mixing angle α',0,90,1,30,'°']],
      assumptions:[['纯态归一化','Normalized pure state','Ket']],
      description:['对第二个量子比特取偏迹。两根柱子是约化矩阵的本征值。','Trace out the second qubit. The bars show the two eigenvalues of the reduced matrix.'],
      calc([a],[bad]){
        const q=[Math.cos(a*rad)**2,Math.sin(a*rad)**2].map(v=>v*(bad?4:1));
        const entropy=-q.reduce((s,v)=>s+(v?v*Math.log2(v):0),0);
        return [bars(q,['λ₁','λ₂'],bad?4:1),'tr ρ = '+fmt(q[0]+q[1],1)+(bad?'':'   ·   S = '+fmt(entropy)+' bit'),
          bad?tr('用 2ψ 构造未归一化外积后，偏迹的迹是 4。它已不再是声明所用的归一化纯态。','Using 2ψ in the outer product gives trace 4 after reduction. This vector lies outside the normalized state type.'):
            tr('这里另算了纠缠熵 S = −Σ λ log₂ λ。α = 45° 时两项等权。','The additional entropy S = −Σ λ log₂ λ reaches one bit at 45°, where the weights coincide.')];
      }
    },
    'SM-01':{
      name:['玻尔兹曼分布','Boltzmann populations'],formula:'pᵢ = exp(−βEᵢ) / Z',
      controls:[['热能 kᵦT','Thermal energy kᵦT',.2,5,.1,1,'']],
      assumptions:[['逆温度为正','Positive inverse temperature','hβ']],
      description:['五个能级 Eᵢ = i，能量以能级间距为单位。柱高给出各态概率。','Five levels Eᵢ = i in units of the spacing. Bar height is the probability of each state.'],
      calc([k],[bad]){
        const beta=(bad?-1:1)/k;
        const w=Array.from({length:5},(_,i)=>Math.exp(-i*beta)), z=w.reduce((x,y)=>x+y), q=w.map(x=>x/z);
        return [bars(q,['E₀','E₁','E₂','E₃','E₄']),'β = '+fmt(beta)+'   ·   p₁/p₀ = '+fmt(q[1]/q[0])+'   ·   Σ pᵢ = '+fmt(q.reduce((x,y)=>x+y)),
          bad?tr('这里取 β = −1/|kᵦT|。有限个能级仍能归一化，但高能态更受偏爱。去掉假设未必导致反例。','Here β = −1/|kᵦT|. This finite sum still normalizes, with larger weights at high energies. Dropping a hypothesis need not break the conclusion.'):
            tr('温度升高时，五个能级的占据概率趋于一致。','At high temperature the five populations approach equal weights.')];
      }
    },
    'SM-07':{
      name:['谐振子的阶梯','The oscillator ladder'],formula:'Z = exp(−βε/2) / (1 − exp(−βε))',
      controls:[['热能 kᵦT','Thermal energy kᵦT',.25,4,.05,1,''],['能级间距 ε','Level spacing ε',.25,3,.05,1,'']],
      assumptions:[['能级间距为正','Positive spacing','hε']],
      description:['取 β = 1/(kᵦT)，能量用同一任意单位。图中是前六个 Boltzmann 权重，Z 包含全部能级。','Use β = 1/(kᵦT) in common energy units. The first six Boltzmann weights are plotted. Z sums all levels.'],
      calc([k,eps],[bad]){
        const e=bad?0:eps, r=e/k;
        return [bars(Array.from({length:6},(_,i)=>Math.exp(-(i+.5)*r)),['0','1','2','3','4','5']),
          bad?'ε = 0   ·   1 + 1 + … → ∞':'Z = '+fmt(Math.exp(-r/2)/-Math.expm1(-r),4),
          bad?tr('将间距置零，每个权重都等于 1，无穷级数发散。此处讨论通常的级数收敛性。','Set ε to zero. Each weight is one, so the infinite series diverges in the usual sense.'):
            tr('相邻权重之比是 exp(−βε)。间距越大，越少有高能级参与。','Successive weights have ratio exp(−βε). Increasing the spacing suppresses higher levels.')];
      }
    },
    'SF-01':{
      name:['朗缪尔吸附','Langmuir adsorption'],formula:'θ = Kp / (1 + Kp)',
      controls:[['相对压力 p','Relative pressure p',0,5,.01,1,''],['平衡常数 K','Equilibrium constant K',.25,4,.05,1,'']],
      assumptions:[['位点总量归一化','Unit total site fraction','hsite']],
      description:['K = kₐ/kd。固定速率平衡 Kpθᵥ = θ，观察占据分数随压力的变化。','K = kₐ/kd. Keep rate balance Kpθᵥ = θ and vary the pressure to trace occupancy.'],
      calc([pressure,k],[bad]){
        const p=plot(0,1,'p','θ','0','5'), f=t=>5*t*k/(1+5*t*k), g=t=>f(t)*(bad ? .5 : 1), u=pressure/5;
        return [p.base+(bad?p.draw(f,green,1.5,'5 4'):'')+p.draw(g)+p.mark(u,g(u)),
          'θ = '+fmt(g(u))+'   ·   θᵥ = '+fmt((bad ? .5 : 1)-g(u)),
          bad?tr('令 θ + θᵥ = ½。实线仍满足速率平衡，在正压力下仅为标准虚线的一半。','Set θ + θᵥ = ½. The solid curve retains rate balance and is half the dashed reference at positive pressure.'):
            tr('当 Kp = 1，恰有一半位点被占据。','When Kp = 1 exactly half the sites are occupied.')];
      }
    },
    'TH-10':{
      name:['卡诺上界','Carnot bound'],formula:'η = 1 − Qᶜ/Qᴴ ≤ 1 − Tᶜ/Tᴴ',
      controls:[['热源温度 Tᴴ','Hot reservoir Tᴴ',360,900,1,600,' K'],['冷源温度 Tᶜ','Cold reservoir Tᶜ',150,350,1,300,' K'],['损失份额 f','Loss fraction f',0,1,.01,.2,'']],
      assumptions:[['克劳修斯不等式','Clausius inequality','hclausius']],
      description:['令 Qᴴ = 1。虚线是卡诺上界，实线表示将可用功的 f 份转为余热。','Set Qᴴ = 1. The dashed curve is the Carnot limit. The solid model rejects fraction f of available work as extra heat.'],
      calc([h,c,loss],[bad]){
        const p=plot(0,1,'Tᴴ / K','η','360','900'), u=(h-360)/540, lim=t=>1-c/(360+540*t);
        const f=t=>bad?(1+lim(t))/2:lim(t)*(1-loss);
        return [p.base+p.draw(lim,green,2,'6 4')+p.draw(f)+p.mark(u,f(u)),
          'η = '+fmt(f(u))+(bad?' > ':' ≤ ')+fmt(lim(u)),
          bad?tr('代入 Qᶜ/Qᴴ = Tᶜ/(2Tᴴ)，算术上会超出上界。这组数违反第二定律，不能据此制造热机。','Set Qᶜ/Qᴴ = Tᶜ/(2Tᴴ). These numbers exceed the bound algebraically and violate the second law. No physical engine is implied.'):
            tr('调到 f = 0 即达可逆上界。','Set f = 0 to reach the reversible bound.'),!bad&&!loss];
      }
    },
    'SS-01':{
      name:['晶面的反射','Bragg diffraction'],formula:'2d sin θ = nλ   ↔   q = 2πn/d',
      controls:[['入射角 θ','Glancing angle θ',10,80,1,30,'°'],['晶面间距 d','Plane spacing d',.3,2,.01,1,' Å']],
      assumptions:[['晶面间距为正','Positive spacing','hd']],
      description:['固定 λ = 1 Å，n = 1。θ 从晶面量起，箭头示意两束平行入射光的反射。','Set λ = 1 Å and n = 1. Measure θ from the plane. The rays show reflection at two lattice planes.'],
      calc([a,spacing],[bad]){
        const d=bad?0:spacing, y=94+60*d, s=Math.sin(a*rad), r=Math.min(145,78/Math.tan(a*rad)), dy=r*Math.tan(a*rad);
        const plane=v=>line(24,v,416,v,ink,1)+seq(13,i=>dot(40+i*30,v,3,ink));
        const ray=(v,c)=>path('M'+(220-r)+' '+(v-dy)+'L220 '+v+'L'+(220+r)+' '+(v-dy),c,2)+
          seq(2,i=>`<path transform="translate(${220+(2*i-1)*r*.55} ${v-dy*.55})rotate(${(1-2*i)*a})" d="M-7 -4L4 0L-7 4Z" fill="${c}"/>`);
        const delta=2*d*s, exact=Math.abs(delta-1)<1e-10;
        return [plane(94)+plane(y)+ray(94,ink)+ray(y,red)+line(392,94,392,y,red,1.4)+text(405,(94+y)/2+5,'d',red)+
          text(220,255,'2d sin θ = '+fmt(delta)+' Å'),
          bad?'d = 0   ·   2π/d —':'q = '+fmt(4*pi*s)+'   '+(exact?'=':'≠')+'   '+fmt(2*pi/d)+' Å⁻¹',
          bad?tr('两晶面重合，通常的倒空间距离 2π/d 无定义。这是模型边界，不构成对 Lean 等价式的反例。','The planes coincide. The usual reciprocal distance 2π/d is undefined. This domain boundary is not a counterexample to the Lean equivalence.'):
            tr('q = 4π sin θ/λ。取 d = 1 Å、θ = 30° 时两种一阶衍射条件同时满足。','q = 4π sin θ/λ. Both first-order conditions hold for d = 1 Å at 30°.'),exact];
      }
    },
    'SS-05':{
      name:['交替跃迁与能隙','SSH bands'],formula:'E± = ±√(t₁² + t₂² + 2t₁t₂ cos ka)',
      controls:[['波数 ka/π','Wave number ka/π',0,1,.01,1,''],['跃迁比 t₂/t₁','Hopping ratio t₂/t₁',.1,2,.01,.55,'']],
      assumptions:[['跃迁幅度的模不同','Unequal magnitudes','ht']],
      description:['以 t₁ = 1 为单位。上下两条曲线表示两个能带，红线表示同一波数的直接能隙。','Use t₁ = 1 as the energy unit. The two curves are the bands. Red marks the direct gap at a fixed wave number.'],
      calc([u,r],[bad]){
        const p=plot(-3,3,'ka','E','0','π'), t=bad?1:r;
        const e=x=>Math.sqrt(Math.max(0,1+t*t+2*t*Math.cos(pi*x))), v=e(u);
        const svg=p.base+p.draw(e)+p.draw(x=>-e(x),green)+line(p.x(u),p.y(v),p.x(u),p.y(-v),red,2)+dot(p.x(u),p.y(v))+dot(p.x(u),p.y(-v));
        return [svg,'Δ(k) = '+fmt(2*v)+'   ·   Δₘᵢₙ = '+fmt(2*Math.abs(1-t)),
          t===1?tr('t₁ = t₂ 时，将 ka 调到 π，能隙闭合。严格正的结论在这里失效。','With t₁ = t₂, set ka to π. The gap closes and strict positivity fails.'):
            tr('最小能隙为 2|t₁ − t₂|。这里两种跃迁都为正。','Here the hoppings are positive, and the minimum gap is 2|t₁ − t₂|.')];
      }
    },
    'RT-01':{
      name:['两温度的速率比','Rates at two temperatures'],formula:'ln(k₂/k₁) = (Eₐ/R)(1/T₁ − 1/T₂)',
      controls:[['温度 T₂','Temperature T₂',250,600,1,400,' K'],['活化温度 Eₐ/R','Activation temperature Eₐ/R',300,3000,30,1200,' K']],
      assumptions:[['两次测量共用指前因子','Common prefactor','A₂ = A₁']],
      description:['取 T₁ = 300 K，活化能固定。沿曲线移动，观察升温对速率比的影响。','Fix T₁ = 300 K. At fixed activation energy, move along the curve to see how warming changes the rate ratio.'],
      calc([t,b],[bad]){
        const p=plot(-2,6,'T₂ / K','ln(k₂/k₁)','250','600'),u=(t-250)/350;
        const f=x=>b*(1/300-1/(250+350*x)),g=x=>f(x)+(bad?Math.LN2:0);
        return [p.base+(bad?p.draw(f,green,1.5,'5 4'):'')+p.draw(g)+p.mark(u,g(u)),
          'ln(k₂/k₁) = '+fmt(g(u))+'   ·   k₂/k₁ = '+fmt(Math.exp(g(u))),
          bad?tr('第二次测量用两倍的指前因子。实线比虚线高 ln 2。此处改变了 Lean 两次调用共用的 A。','Double the second prefactor. The solid curve sits ln 2 above the dashed one. This changes the A shared by both calls in Lean.'):
            tr('同一正指前因子在比值中消去。两温度相同时，速率比为一。','The common positive prefactor cancels. Equal temperatures give a rate ratio of one.'),!bad&&t===300];
      }
    },
    'TH-09':{
      name:['两相之间的杠杆','The lever rule'],formula:'L = (xᵥ − x)/(xᵥ − xₗ)',
      controls:[['总摩尔分数 x','Overall mole fraction x',0,1,.01,.5,'']],
      assumptions:[['两相组成不同','Distinct compositions','xᵥ ≠ xₗ']],
      description:['取液相组成 xₗ = 0.2，气相组成 xᵥ = 0.8。实线表示液相份额 L，虚线表示气相份额。','Liquid composition xₗ = 0.2 and vapour composition xᵥ = 0.8. The solid line gives the liquid fraction L and the dashed line the vapour fraction.'],
      calc([x],[bad]){
        const p=plot(-.5,1.5,'x','L, V','0','1'),f=t=>(.8-t)/.6;
        if(bad)return [p.base+line(p.x(.2),p.y(0),p.x(.2),p.y(1),red,3)+text(264,122,'xₗ = xᵥ = 0.2',red),
          'xᵥ − xₗ = 0',x===.2?tr('两相组成均为 0.2。任意液相份额都能重构当前组成。','Both phases have composition 0.2. Every liquid fraction reproduces this composition.'):
            tr('令两相组成均为 0.2。任意混合比例都给出 0.2，无法重构当前组成。','Both phases have composition 0.2. Every mixture gives 0.2, so none gives the selected composition.')];
        return [p.base+p.draw(f)+p.draw(t=>1-f(t),green,1.5,'5 4')+p.mark(x,f(x)),
          'L = '+fmt(f(x))+'   ·   V = '+fmt(1-f(x)),
          x<.2||x>.8?tr('代数等式仍成立，但有一个份额为负。给定的两相无法配出这种组成。','The algebraic identity holds but one fraction is negative. No physical mixture of these phases gives this composition.'):
            tr('用 L × 0.2 + V × 0.8 重构总组成。两相等量时，x = 0.5。','Recover the overall composition as L × 0.2 + V × 0.8. Equal fractions give x = 0.5.'),x===.5];
      }
    },
    'MD-01':{
      name:['相平面上的一小格','A cell in phase space'],formula:'det DΦₕ = 1',
      controls:[['时间步长 h','Time step h',0,1,.01,.5,'']],
      assumptions:[['采用速度 Verlet 单步','Velocity Verlet step','verletStep']],
      description:['一维谐振子，质量与角频率均取一。虚线单位正方形经一次时间步变为实线四边形。','A one-dimensional oscillator with unit mass and angular frequency. A single step maps the dashed unit square to the solid quadrilateral.'],
      calc([h],[bad]){
        const a=bad?1:1-h*h/2,c=bad?-h:-h*(1-h*h/4),det=a*a-h*c;
        const point=(x,y)=>[220+98*x,138-98*y];
        const shape=(v,w,z)=>[[-.5,-.5],[.5,-.5],[.5,.5],[-.5,.5]].map(([q,p],i)=>
          (i?'L':'M')+point(v*q+w*p,z*q+v*p).join(' ')).join('')+'Z';
        const grid=line(60,138,380,138,ink,1)+line(220,16,220,258,ink,1)+text(392,142,'q')+text(235,22,'p');
        return [grid+path(shape(1,0,0),ink,1.8,'5 4')+path(shape(a,h,c),red,2.3)+dot(...point((a+h)/2,(a+c)/2),4),
          'det DΦₕ = '+fmt(det,4),
          bad?tr('改用显式 Euler 单步，面积乘以 1 + h²。这是积分方法的对照，未改变原定理。','Switch to explicit Euler. Area scales by 1 + h². This compares two different integrators.'):
            tr('两次半步更新动量，中间更新位置。三次剪切都保持面积，形状却可以改变。','Two half kicks surround a drift. All three shears preserve area even as the shape changes.')];
      }
    },
    'SP-02':{
      name:['谱峰的宽度','Width of a spectral line'],formula:'A(Δω) = T₂ / (1 + T₂² Δω²)',
      controls:[['角频率偏移 Δω','Detuning Δω',-4,4,.01,1,''],['弛豫时间 T₂','Relaxation time T₂',.5,3,.05,1,'']],
      assumptions:[['弛豫时间为正','Positive relaxation time','hT']],
      description:['以同一时间单位及其倒数表示 T₂ 和 Δω。横线连接洛伦兹线型的两个半高点。','T₂ and Δω use reciprocal time scales. The horizontal segment joins the two half-height points of the Lorentzian.'],
      calc([w,t],[bad]){
        const a=bad?-t:t,p=plot(bad?-3:0,bad?0:3,'Δω','A','−4','4'),u=(w+4)/8;
        const f=x=>a/(1+(a*(8*x-4))**2),y=p.y(a/2),l=p.x(.5-.125/t),r=p.x(.5+.125/t);
        return [p.base+p.draw(f)+line(l,y,r,y,green,2)+dot(l,y,4,green)+dot(r,y,4,green)+p.mark(u,f(u)),
          'A = '+fmt(f(u))+'   ·   '+(bad?'2/T₂ = ':'FWHM = ')+fmt(2/a),
          bad?tr('令 T₂ 为负，峰变成谷，两个端点次序颠倒。负的 2/T₂ 不能解释为物理线宽。','Negative T₂ turns the peak into a trough and reverses the endpoints. A negative 2/T₂ cannot represent a physical linewidth.'):
            tr('半高点在 Δω = ±1/T₂。弛豫时间加倍，半高全宽减半。','Half height occurs at Δω = ±1/T₂. Doubling the relaxation time halves the full width at half maximum.')];
      }
    },
    'PS-06':{
      name:['沉降平衡的高度','Sedimentation equilibrium'],formula:'n(z)/n(0) = exp(−z/H)',
      controls:[['高度 z','Height z',0,5,.01,1,''],['标高 H','Scale height H',.5,3,.05,1,'']],
      assumptions:[['基准浓度非零','Nonzero reference density','hn']],
      description:['H = kᵦT/(Δm g) 取正，z 与 H 使用同一长度单位。以 n(0) = 1 为参照。','Use positive H = kᵦT/(Δm g) and the same length unit for z and H. The reference density at zero is one.'],
      calc([z,h],[bad]){
        const p=plot(0,1,'z','n','0','5'),u=z/5,f=x=>Math.exp(-5*x/h),g=x=>bad?0:f(x);
        return [p.base+(bad?p.draw(f,green,1.5,'5 4'):'')+p.draw(g)+p.mark(u,g(u)),
          bad?'n(z)/n(0) = 0/0':'n(z)/n(0) = '+fmt(g(u),5),
          bad?tr('令基准浓度为零，整条实线落在零轴上。通常的浓度比无定义，虚线保留原分布。','With zero reference density the solid profile vanishes. The usual density ratio is undefined. The dashed curve retains the reference profile.'):
            tr('每上升一个标高，浓度就变为原先的 1/e。','Each rise of one scale height reduces the density by a factor of e.')];
      }
    },
    'SS-06':{
      name:['立方晶格的填充率','Cubic packing fractions'],formula:'φ = N (4πr³/3) / a³',
      controls:[['球半径 r','Sphere radius r',.1,2,.05,1,' Å']],
      assumptions:[['半径为正','Positive radius','hr']],
      description:['等球相切。简单立方、体心立方和面心立方的每胞球数依次为 1、2、4。','Equal spheres in contact. Simple, body-centred and face-centred cubic cells contain one, two and four spheres respectively.'],
      calc([r],[bad]){
        if(bad)return [text(220,138,'r = a = 0   ·   0 / 0',red),'V = 0',
          tr('半径和晶胞边长同时缩为零，通常的体积分数无定义。正半径时的极限不能直接代入。','The radius and cell edge both vanish. The usual volume fraction is undefined at zero even though a positive-radius limit exists.')];
        const edges=[2*r,4*r/Math.sqrt(3),2*Math.sqrt(2)*r];
        const fractions=edges.map((a,i)=>2**i*4*pi*r**3/(3*a**3));
        return [bars(fractions,['SC','BCC','FCC']),'a = ('+edges.map(a=>fmt(a,2)).join(', ')+') Å',
          tr('改变半径会同比改变三种晶胞边长，柱高保持不变。这三种结构中，面心立方填充率最高。','All three cell edges scale with radius, so bar heights stay fixed. FCC has the largest fraction among these three structures.')];
      }
    }
  };

  // Each worked case uses the model's default inputs. The declaration is the
  // source for the original result; the accompanying calculation checks its scope.
  const cases = {
    'QM-02':[
      {proposition:'QM-02.1', verdict:'fails',
        change:['固定 θ = 45°，把 H = diag(0, 1) 换成 H = [[0, −2], [0, 1]]。下界 R(ψ) ≥ λₘᵢₙ 还成立吗？',
                'At θ = 45°, replace H = diag(0, 1) with H = [[0, −2], [0, 1]]. Does R(ψ) ≥ λₘᵢₙ still hold?'],
        evidence:['上三角矩阵的本征值仍为 0、1。取 ψ = (1, 1)/√2，有 ‖ψ‖² = 1 且 ⟨ψ,Hψ⟩ = (−2 + 1)/2 = −1/2，因此 R(ψ) < 0。',
                  'The triangular matrix still has eigenvalues 0 and 1. For ψ = (1, 1)/√2, ‖ψ‖² = 1 and ⟨ψ,Hψ⟩ = (−2 + 1)/2 = −1/2, so R(ψ) < 0.']},
      {proposition:'QM-02.1', verdict:'undefined',
        change:['保持 H = diag(0, 1)，把试探态换成 ψ = (0, 0)。在通常的数学意义下，还能用 Rayleigh 商比较能量吗？',
                'Keep H = diag(0, 1) and set ψ = (0, 0). Can the ordinary Rayleigh quotient still be used to compare energies?'],
        evidence:['⟨ψ,Hψ⟩ = 0 且 ‖ψ‖² = 0，通常的商 0/0 无定义。Lean 对除法采用全定义约定，原声明明确保留 ψ ≠ 0。',
                  'Both ⟨ψ,Hψ⟩ and ‖ψ‖² vanish, so the ordinary quotient 0/0 is undefined. Lean uses total division and the original statement explicitly assumes ψ ≠ 0.']}
    ],
    'SM-01':[
      {proposition:'SM-01.1', verdict:'holds',
        change:['保持五个能级 Eᵢ = i，把 β = 1 改为 β = −1。比值公式 p₁/p₀ = exp[−β(E₁ − E₀)] 还成立吗？',
                'Keep the five levels Eᵢ = i and change β from 1 to −1. Does p₁/p₀ = exp[−β(E₁ − E₀)] still hold?'],
        evidence:['五个权重皆正，Z = 1 + e + e² + e³ + e⁴ > 0。于是 p₁/p₀ = (e/Z)/(1/Z) = e，等于公式右侧。这个消去过程只用到了这里的有限和及正权重。',
                  'All five weights are positive and Z = 1 + e + e² + e³ + e⁴ > 0. Thus p₁/p₀ = (e/Z)/(1/Z) = e, as predicted by the formula. The cancellation uses the finite sum and positive weights in this model.']}
    ],
    'SM-07':[
      {proposition:'SM-07.1', verdict:'undefined',
        change:['保持 β = 1，把相邻能级间距 ε 从 1 改为 0。所有能级的 Boltzmann 权重之和还有有限值吗？',
                'Keep β = 1 and set the spacing ε to zero. Does the sum of Boltzmann weights over all levels still have a finite value?'],
        evidence:['ε = 0 时 Eₙ = 0，每一项 exp(−βEₙ) 都等于 1。前 N 项之和为 N，随 N 增大无界，故级数发散。原闭式的分母也变为 0。',
                  'When ε = 0, every level has Eₙ = 0 and each exp(−βEₙ) is 1. The sum of the first N terms is N, so the series diverges. The denominator in the original closed form also vanishes.']}
    ],
    'SF-01':[
      {proposition:'SF-01.1', verdict:'fails',
        change:['令 kₐ = kd = p = 1，保留速率平衡。把占据与空位之和从 1 改为 1/2，覆盖量 θ 仍等于 Kp/(1 + Kp) 吗？',
                'Set kₐ = kd = p = 1 and keep rate balance. If the occupied and vacant amounts sum to 1/2 instead of 1, does θ still equal Kp/(1 + Kp)?'],
        evidence:['速率平衡给出 θ = θᵥ。两者之和为 1/2 时，θ = θᵥ = 1/4；原公式给出 1/2。',
                  'Rate balance gives θ = θᵥ. With total 1/2, both are 1/4, whereas the original formula gives 1/2.']}
    ],
    'SS-01':[
      {proposition:'SS-01.2', verdict:'undefined',
        change:['固定 n = 1、λ = 1 Å、θ = 30°。把晶面间距 d 改为 0，仍能在通常的倒空间意义下比较两条衍射方程吗？',
                'Fix n = 1, λ = 1 Å and θ = 30°. If d is set to zero, can the two diffraction equations still be compared in ordinary reciprocal space?'],
        evidence:['d = 0 时，Bragg 式左端为 0、右端为 1 Å，而倒空间一侧含 2π/d，通常意义下无定义。Lean 的等价声明以 d > 0 为前提。',
                  'At d = 0 the Bragg equation reads 0 = 1 Å, but the reciprocal-space equation contains 2π/d, which is undefined in ordinary division. The Lean equivalence assumes d > 0.']}
    ]
  };
  const outcomes = {
    holds:['结论在本例成立','Holds in this example'],
    fails:['结论在本例失效','Fails in this example'],
    undefined:['无定义或无有限值','Undefined or no finite value'],
    unknown:['未知','Unknown']
  };

  const has=key=>Object.hasOwn(demos,key)&&api.byId.has(key);
  const defaults=()=>demos[id].controls.map(c=>c[5]);
  const newTrial=condition=>({condition,prediction:'',revealed:false});
  function init(bindings) {
    api=bindings;
    tr=api.tr;
    book=document.createElement('dialog');
    book.className='experimentum';
    book.setAttribute('aria-labelledby','exp-title');
    document.body.append(book);
    book.onclose=()=>{drag=null;};
  }
  function open(tab,star) {
    const selected=star?.id||star||api.selected()?.id;
    const entries=Object.keys(demos).filter(has);
    const pool=tab==='limits'&&!has(selected)?entries.filter(k=>Object.hasOwn(cases,k)):entries;
    const choice=AtlasSelection.pick('lab',pool.map(k=>api.byId.get(k)),selected);
    id=choice?.id;
    if(!id)return;
    mode=tab;
    book.innerHTML=`<header><i aria-hidden="true">☙　✧　❧</i><h2 id="exp-title"></h2>
      <button data-close aria-label="${tr('关闭','Close')}" autofocus>×</button></header>
      <div class="exp-paper"><div class="exp-nav">
        <select data-experiment aria-label="${tr('选择实验','Choose experiment')}">${entries.map(k=>`<option value="${k}">${k} · ${tr(...demos[k].name)}</option>`).join('')}</select>
        <button data-tab="lab">${tr('数学实验室','Experimentum')}</button>
        <button data-tab="limits">${tr('假设的边界','Quid Si')}</button>
      </div><small data-suggestion>${AtlasSelection.notice(choice,selected)}</small><div class="exp-spread"></div>
      <footer><small>${tr('数值演示与手算示例 · 未在浏览器中运行 Lean','Numerical models and worked examples · Lean does not run in the browser')}</small>
      <button data-read>${tr('翻阅手稿','Read folio')}</button>
      <button data-formula>${tr('公式与 Lean','Formula & Lean')} ↗</button></footer></div>`;
    const picker=book.querySelector('[data-experiment]');
    picker.value=id;
    picker.onchange=()=>{id=picker.value;book.querySelector('[data-suggestion]').textContent='';reset();};
    book.querySelector('[data-close]').onclick=()=>book.close();
    for(const b of book.querySelectorAll('[data-tab]')){
      AtlasGuide.tag(b,b.dataset.tab);
      b.onclick=()=>{if(mode!==b.dataset.tab){mode=b.dataset.tab;renderModel();}};
    }
    for(const action of ['formula','read']){
      book.querySelector('[data-'+action+']').onclick=()=>{
        book.close();
        (action==='formula'?api.formula:api.select)(api.byId.get(id));
      };
    }
    reset();
    if(!book.open)book.showModal();
    book.querySelector('.exp-paper').scrollTop=0;
  }
  function reset() {
    values=defaults();
    trial=newTrial(0);
    renderModel();
  }
  function evidenceLink(worked) {
    const prop=api.byId.get(id).propositions?.find(p=>p.id===worked.proposition);
    if(!prop)return '';
    const url=prop.url||`source.html?id=${id}&lang=${api.lang()}${prop.line?'#L'+prop.line:''}`;
    return `<a href="${Atlas.escape(url)}" target="_blank" rel="noopener">${prop.id} · ${tr('核对原 Lean 声明','Inspect the original Lean statement')} ↗</a>`;
  }
  function trialControls(d, worked) {
    return `<label class="exp-condition">${tr('选择要撤去的假设','Choose a hypothesis to remove')}
      <select data-condition>${d.assumptions.map(([z,e,code],i)=>`<option value="${i}" ${trial.condition===i?'selected':''}>${tr(z,e)} · ${Atlas.escape(code)}</option>`).join('')}</select></label>
      <p>${worked ? tr(...worked.change) : tr('这项改动尚无经过核对的案例。','This change has no checked case in the lab.')}</p>
      ${trial.prediction?`<p>${tr('你的猜想','Your prediction')} · <strong>${tr(...outcomes[trial.prediction])}</strong></p>`:''}
      ${trial.revealed?
        `<div class="exp-evidence" tabindex="-1"><h3>${tr(...outcomes[worked?.verdict||'unknown'])}</h3>
          ${worked?`<p>${tr(...worked.evidence)}</p>${evidenceLink(worked)}`:
            `<p>${tr('模型保留原条件。现有证据不足以判断撤去该条件后的结论。','The plot retains the original assumptions. The available evidence does not determine what happens after the change.')}</p>`}
        </div><button data-retry>${tr('重新猜想','Try again')}</button>`:
        `${trial.prediction?`<button data-retry>${tr('修改猜想','Edit prediction')}</button>`:
          `<form class="exp-prediction"><fieldset><legend>${tr('记录你的猜想','Record your prediction')}</legend>
            ${Object.entries(outcomes).map(([key,labels])=>`<label><input name="prediction" type="radio" value="${key}"> ${tr(...labels)}</label>`).join('')}
            </fieldset><button data-record disabled>${tr('记录猜想','Record prediction')}</button></form>`}
          <button data-reveal>${trial.prediction?tr('揭晓结果','Reveal outcome'):tr('直接揭晓','Reveal without a prediction')}</button>`}`;
  }
  function bindTrial() {
    const controls=book.querySelector('.exp-spread section');
    controls.querySelector('[data-condition]').onchange=e=>{
      trial=newTrial(+e.target.value);
      renderModel();
      book.querySelector('[data-condition]').focus({preventScroll:true});
    };
    const form=controls.querySelector('form');
    if(form){
      form.onchange=()=>{form.querySelector('[data-record]').disabled=false;};
      form.onsubmit=e=>{
        e.preventDefault();
        const prediction=new FormData(form).get('prediction');
        if(!Object.hasOwn(outcomes,prediction))return;
        trial.prediction=prediction;
        renderModel();
        book.querySelector('[data-reveal]').focus({preventScroll:true});
      };
    }
    const reveal=controls.querySelector('[data-reveal]');
    if(reveal)reveal.onclick=()=>{
      trial.revealed=true;
      renderModel();
      book.querySelector('.exp-evidence').focus();
    };
    const retry=controls.querySelector('[data-retry]');
    if(retry)retry.onclick=()=>{
      trial=newTrial(trial.condition);
      renderModel();
      book.querySelector('[name=prediction]').focus({preventScroll:true});
    };
  }
  function renderModel() {
    const d=demos[id], limits=mode==='limits';
    const worked=limits&&cases[id]?.[trial.condition];
    const altered=!!(worked&&trial.revealed);
    book.querySelector('h2').textContent=limits?tr('假设的边界','Quid Si'):tr('数学实验室','Experimentum');
    book.querySelector('[data-formula]').hidden=!Research.hasFormula(id);
    book.querySelectorAll('[data-tab]').forEach(b=>b.setAttribute('aria-pressed',String(mode===b.dataset.tab)));
    book.querySelector('.exp-spread').innerHTML=`<figure>
      <figcaption>${tr(...d.name)}</figcaption>
      <svg viewBox="0 0 440 280" role="img" aria-label="${tr(...d.name)}"><defs>
        <pattern id="exp-hatch" width="6" height="6" patternUnits="userSpaceOnUse"><path d="M0 6L6 0" stroke="${ink}" stroke-width=".75"/></pattern>
      </defs><g></g></svg>
      <small class="exp-reference" ${altered?'':'hidden'}>${tr('原模型公式','Reference formula')}</small><math display="block"><mtext>${d.formula}</mtext></math>
      <output aria-live="polite"></output>
      ${altered?`<p class="exp-reference">${tr('保留假设时','With the hypothesis')} · ${d.calc(defaults(),[])[1]}</p>`:''}
      </figure><section>
      ${limits?trialControls(d,worked):`<p>${tr(...d.description)}</p>
      ${d.controls.map(([z,e,min,max,step],i)=>`<label class="exp-adjust"><span>${tr(z,e)}</span>
        <b></b><input type="range" min="${min}" max="${max}" step="${step}" value="${values[i]}" data-slider="${i}"></label>`).join('')}
      <p class="exp-note"></p>
      <button data-reset>↺ ${tr('还原参数','Reset values')}</button>`}</section>`;
    if(limits){
      bindTrial();
      draw(defaults(),altered ? d.assumptions.map((_,i)=>i===trial.condition) : []);
      return;
    }
    book.querySelectorAll('[data-slider]').forEach(input=>input.oninput=()=>{
      values[input.dataset.slider]=+input.value;
      draw();
    });
    book.querySelector('[data-reset]').onclick=()=>{
      values=defaults();renderModel();book.querySelector('[data-reset]').focus({preventScroll:true});
    };
    const svg=book.querySelector('svg');
    const sphere=id==='QM-10';
    if(sphere||['RT-01','TH-09','SP-02','PS-06','QM-02','QM-04','SF-01','TH-10','SS-05'].includes(id)){
      svg.classList.add('exp-drag');
      const move=e=>{
        if(drag!==e.pointerId)return;
        const pos=new DOMPoint(e.clientX,e.clientY).matrixTransform(svg.getScreenCTM().inverse());
        const adjust=(i,t)=>{
          const input=book.querySelector('[data-slider="'+i+'"]');
          input.value=+input.min+(input.max-input.min)*Math.min(1,Math.max(0,t));
          values[i]=+input.value;
        };
        if(sphere){adjust(0,(pos.y-32)/210);adjust(1,(pos.x-115)/210);}
        else adjust(0,(pos.x-50)/360);
        draw();
      };
      svg.onpointerdown=e=>{if(!e.isPrimary||e.button!==0)return;drag=e.pointerId;svg.setPointerCapture(drag);move(e);};
      svg.onpointermove=move;
      svg.onlostpointercapture=()=>{drag=null;};
    }
    draw();
  }
  function draw(inputs=values, omitted=[]) {
    const d=demos[id];
    const [image,result,note,exact]=d.calc(inputs,omitted);
    book.querySelector('svg g').innerHTML=image;
    const output=book.querySelector('output');
    output.textContent=omitted.some(Boolean)?tr('撤去假设后','Without the hypothesis')+' · '+result:result;
    output.classList.toggle('exp-exact',!!exact);
    book.querySelector('math').classList.toggle('exp-exact',!!exact);
    book.querySelector('[data-formula]').classList.toggle('exp-lit',!!exact);
    const margin=book.querySelector('.exp-note');
    if(margin)margin.textContent=note;
    for(const input of book.querySelectorAll('[data-slider]')){
      const i=+input.dataset.slider;
      const displayed=values[i]+d.controls[i][6];
      input.setAttribute('aria-valuetext',displayed);
      input.previousElementSibling.textContent=displayed;
    }
  }
  return {init,open,has};
})();
