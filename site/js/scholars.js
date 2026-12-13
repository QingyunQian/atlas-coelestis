// Portraits are illustrations. Only explicit author strings from the bibliography
// are matched. Never infer an author from a catalogue title or a theorem name.
window.Scholars=(()=>{
  const esc=Atlas.escape, page=document.createElement('dialog');
  const st='https://mathshistory.st-andrews.ac.uk/Biographies/';
  const ri='https://www.rigb.org/explore-science/explore/person/';
  const authors=[
    ['J. Willard Gibbs','1839–1903','Gibbs, J. Willard',st+'Gibbs/','耶鲁大学 · 系综与热力学平衡','Yale · Ensembles and thermodynamic equilibrium'],
    ['Ludwig Boltzmann','1844–1906','Boltzmann, Ludwig',st+'Boltzmann/','维也纳大学 · 气体与扩散','Vienna · Gases and diffusion'],
    ['James Clerk Maxwell','1831–1879','Maxwell, James Clerk|Clerk-Maxwell, J.',st+'Maxwell/','剑桥大学 · 电磁场与热学','Cambridge · Electromagnetism and heat'],
    ['Albert Einstein','1879–1955','Einstein, A.',st+'Einstein/','普林斯顿高等研究院 · 相对论与布朗运动','Institute for Advanced Study · Relativity and Brownian motion'],
    ['Emmy Noether','1882–1935','Noether, Emmy',st+'Noether_Emmy/','哥廷根大学 · 变分问题与对称性','Göttingen · Variational problems and symmetry'],
    ['Svante Arrhenius','1859–1927','Arrhenius, Svante','https://collection.sciencemuseumgroup.org.uk/people/cp37120/svante-august-arrhenius','斯德哥尔摩 · 温度与反应速率','Stockholm · Temperature and reaction rates'],
    ['William Henry Bragg','1862–1942','Bragg, William Henry',ri+'william-henry-bragg-1862-1942','利兹大学 · 晶体对 X 射线的反射','Leeds · Reflection of X-rays by crystals'],
    ['William Lawrence Bragg','1890–1971','Bragg, William Lawrence',ri+'william-lawrence-bragg-1890-1971','曼彻斯特大学 · 晶体结构与合金有序性','Manchester · Crystal structure and order in alloys']
  ];
  let api,tr,catalogue,index=0;
  function init(ctx){
    api=ctx;tr=api.tr;
    page.id='scholars';page.className='atlas-instrument';page.setAttribute('aria-labelledby','sages-title');
    document.body.append(page);
  }
  function medallion(i,src){
    return `<svg viewBox="0 0 120 120" aria-hidden="true"><defs><clipPath id="medallion"><ellipse cx="60" cy="60" rx="51" ry="58"/></clipPath></defs>
      <g clip-path="url(#medallion)"><image href="${src}" width="480" height="240" x="${-120*(i%4)}" y="${-120*Math.floor(i/4)}"/></g>
      <ellipse cx="60" cy="60" rx="52" ry="59" fill="none" stroke="#ba9355" stroke-width="1.5"/></svg>`;
  }
  async function exportPlate(i){
    const [name,life]=authors[i];
    const file=await fetch('assets/scholars.webp');
    if(!file.ok)throw Error(file.status);
    const reader=new FileReader();
    reader.onload=()=>{
      const image=medallion(i,reader.result).replace('<svg ','<svg x="80" y="102" width="260" height="260" ');
      const svg=`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 420 560" width="420" height="560">
      <rect width="420" height="560" fill="#f5e6cc"/><g fill="none" stroke="#926334"><rect x="14" y="14" width="392" height="532"/><rect x="20" y="20" width="380" height="520"/></g>
      ${image}<g font-family="Georgia,serif" text-anchor="middle" fill="#423021">
      <text x="210" y="76" font-size="17" letter-spacing="4">EX LIBRIS</text>
      <text x="210" y="406" font-size="24">${esc(name)}</text><text x="210" y="445" font-size="18">${life}</text>
      <text x="210" y="492" font-size="13" letter-spacing="2">ATLAS COELESTIS</text>
      <text x="210" y="516" font-size="11">AI illustration · Study copy</text></g></svg>`;
      Atlas.download(name+' - Ex libris.svg',svg,'image/svg+xml');
    };
    reader.readAsDataURL(await file.blob());
  }
  function draw(){
    const [name,life,,url,cn,en]=authors[index],{papers,ids}=catalogue[index];
    const stars=ids.map(id=>api.byId.get(id)),count=stars.filter(t=>Atlas.covered(t.status)).length;
    const related=catalogue.map((r,i)=>{
      if(i===index)return '';
      const shared=r.papers.filter(p=>papers.includes(p));
      const matches=r.ids.filter(id=>ids.includes(id));
      if(!matches.length)return '';
      return `<button data-person="${i}">${esc(authors[i][0])} · ${shared.length?tr('合著','Coauthor')+' '+shared.map(p=>esc(p.year)).join(', '):tr('同条目','Same entry')+' '+matches.join(', ')}</button>`;
    }).join('');
    const body=page.querySelector('article');
    body.innerHTML=`<div class="sage-dial"><div>${medallion(index,'assets/scholars.webp')}</div>
      ${stars.map((t,j)=>{
        const a=2*Math.PI*j/stars.length,r=stars.length>12&&j%2?32:42;
        return `<button data-star="${t.id}" title="${esc(t.name)}" style="left:${50+r*Math.sin(a)}%;top:${50-r*Math.cos(a)}%">${t.id}</button>`;
      }).join('')}</div>
      <section><small>EX LIBRIS　·　${life}</small><h3>${name}</h3>
      <a target="_blank" rel="noopener" href="${url}">${tr(cn,en)} ↗</a>
      <p>${tr('所引著作关联条目的完整覆盖','Full coverage among linked entries')}　${count} / ${stars.length}</p>
      <button data-show ${stars.length?'':'disabled'}>${tr('点亮星图','Show on map')}</button>
      <button data-save>${tr('保存藏书票','Save bookplate')} ↓</button><output></output>
      <aside>${related}</aside>
      ${papers.map(p=>`<p><b>${esc(p.year)}</b>　${p.doi?`<a href="https://doi.org/${encodeURI(p.doi)}" target="_blank" rel="noopener">${esc(p.title)} ↗</a>`:esc(p.title)}
        <small>${esc(p.author)}</small>${p.ids.filter(id=>ids.includes(id)).map(id=>`<button data-star="${esc(id)}">${esc(id)}</button>`).join('')}</p>`).join('')}
      </section>`;
    page.querySelector('select').value=index;
    page.querySelector('[data-show]').onclick=()=>{page.close();api.project(name,ids);};
    page.querySelector('[data-save]').onclick=()=>exportPlate(index).catch(e=>page.querySelector('output').textContent=e.message);
    body.scrollTop=0;
  }
  async function open(){
    page.innerHTML=`<header><span>✦</span><h2 id="sages-title">${tr('群贤星座','Scholars')}</h2><button aria-label="${tr('关闭','Close')}">×</button></header>
      <select aria-label="${tr('人物','Scholar')}">${authors.map(([name],i)=>`<option value="${i}">${name}</option>`).join('')}</select>
      <small>${tr('肖像为 AI 艺术重绘。按所引版本署名关联，年份为出版年。','AI portrait studies. Links follow signed works and dates refer to cited editions.')}</small><article></article>`;
    page.querySelector('header button').onclick=()=>page.close();page.showModal();
    try{
      const {papers:all}=await api.libraryData();
      catalogue=authors.map(a=>{
        const papers=all.filter(p=>p.author.split(/\s+and\s+/).some(n=>a[2].split('|').includes(n.trim()))).sort((a,b)=>a.year-b.year);
        return {papers,ids:[...new Set(papers.flatMap(p=>p.ids))].filter(id=>api.byId.has(id))};
      });
      const found=catalogue.findIndex(r=>r.ids.includes(api.selected()?.id));
      if(found>=0)index=found;
      page.querySelector('select').onchange=e=>{index=Number(e.target.value);draw();};
      page.querySelector('article').onclick=e=>{
        const b=e.target.closest('button');if(!b)return;
        if(b.dataset.person){index=Number(b.dataset.person);draw();}
        if(b.dataset.star){page.close();api.select(api.byId.get(b.dataset.star));}
      };
      draw();
    }catch(e){page.querySelector('article').textContent=e.message;}
  }
  return {init,open};
})();
