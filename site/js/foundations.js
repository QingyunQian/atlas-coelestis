// Reverse the observed edges only. A physical theory may have several proof roots.
window.Foundations=(()=>{
  let api,tr,reverse;
  const esc=Atlas.escape;
  const dialog=document.createElement('dialog');
  const get=s=>dialog.querySelector(s);
  function init(context){
    api=context;tr=api.tr;dialog.id='foundations';
    dialog.setAttribute('aria-labelledby','foundation-heading');
    document.body.append(dialog);
  }
  function index({roots,nodes}){
    const result=new Map();
    for(const [id,names] of Object.entries(roots)){
      if(!api.byId.has(id))continue;
      const direct=new Set(names.flatMap(name=>nodes[name].deps));
      const all=new Set([...direct,...[...direct].flatMap(name=>nodes[name].deps)]);
      for(const name of all){
        if(!result.has(name))result.set(name,{name,module:nodes[name].module,uses:new Map()});
        result.get(name).uses.set(id,direct.has(name)?1:2);
      }
    }
    return [...result.values()].sort((a,b)=>b.uses.size-a.uses.size||a.name.localeCompare(b.name));
  }
  function foundations(body,data){
    reverse??=index(data);
    body.innerHTML=`<p>${tr('按引用条目数排列。Ⅰ 为直接引用，Ⅱ 为经一条引理间接引用。仅覆盖所选证明的前两层。','Ranked by distinct entries in the two-layer snapshot. Ⅰ direct, Ⅱ via one intermediate lemma.')}</p>
      <label><input type="checkbox" checked> ${tr('仅 Mathlib','Mathlib only')}</label>
      <input type="search" aria-label="${tr('检索定理或公理','Search theorems and axioms')}" placeholder="${tr('声明名或模块名','Declaration or module')}">
      <label><output></output><select size="6"></select></label><section></section>`;
    const list=get('select'),search=get('[type=search]'),math=get('[type=checkbox]');
    let rows;
    function detail(){
      const row=rows[list.selectedIndex],section=get('section');
      if(!row){section.replaceChildren();return;}
      const ids=[...row.uses.keys()].sort((a,b)=>row.uses.get(a)-row.uses.get(b)||a.localeCompare(b));
      const kind=data.nodes[row.name].kind==='axiom'?tr('公理','Axiom'):tr('定理','Theorem');
      section.innerHTML=`<h3>${esc(row.name)}</h3><small>${kind} · ${esc(row.module)}</small>
        <p><button data-project>${tr('在星图点亮','Light up the sky')} · ${ids.length} ↗</button></p>
        <div>${ids.map(id=>`<button data-star="${esc(id)}">${row.uses.get(id)===1?'Ⅰ':'Ⅱ'}　${esc(id+' · '+api.byId.get(id).name)}</button>`).join('')}</div>`;
      get('[data-project]').onclick=()=>{dialog.close();api.project(row.name,ids);};
    }
    function filter(){
      const q=search.value.toLowerCase().trim();
      rows=reverse.filter(r=>(!math.checked||r.module.startsWith('Mathlib.'))&&
        (r.name+' '+r.module).toLowerCase().includes(q));
      get('output').textContent=tr('符合条件的引用项','Matching references')+' · '+rows.length;
      list.replaceChildren(...rows.map(r=>new Option(r.uses.size+'　'+r.name)));
      list.selectedIndex=rows.length?0:-1;detail();
    }
    list.onchange=detail;search.oninput=math.onchange=filter;filter();
  }
  async function open(key,preferred){
    dialog.innerHTML=`<button data-close aria-label="${tr('关闭','Close')}">×</button>
      <small>✦　FUNDAMENTA　✦</small>
      <h2 id="foundation-heading">${tr('数学基石','Mathematical foundations')}</h2>
      <article>${tr('正在开卷…','Opening…')}</article>`;
    dialog.onclick=e=>{
      const b=e.target.closest('button');if(!b)return;
      if(b.hasAttribute('data-close'))dialog.close();
      if(b.dataset.star){dialog.close();api.select(api.byId.get(b.dataset.star));}
    };
    Instruments.siblings(dialog,key,()=>[preferred||api.selected()]);
    dialog.showModal();dialog.scrollTop=0;
    const body=get('article');
    try{
      const data=await api.interiorData();
      if(body.isConnected&&dialog.open)foundations(body,data);
    }catch(e){body.textContent=String(e);}
  }
  return {init,open};
})();
