// A concordance links a short, editorial reading to one specific Lean result.
// Never infer the intended theorem from its file name or its position in a list.
const Notation = (() => {
  const esc = Atlas.escape;
  function source(t) {
    const m=concordance[t.id];
    if (!m || !['imported','imported-partial'].includes(t.status)) return;
    const [repo,pin]=concordancePins[m.lib];
    const url=repo+'/blob/'+pin+'/'+(m.remotePath||m.path);
    if (m.lib==='Mathlib') return {url};
    const i=t.sources.findIndex(s=>{
      if (!s.url) return false;
      const base=s.url.split('#')[0];
      return base===repo+'/blob/'+pin+'/'+(m.module||m.remotePath||m.path) ||
        (s.path && base===repo+'/tree/'+pin+'/'+s.path && m.path.startsWith(s.path+'/'));
    });
    if (i>=0) return {url,i};
  }

  async function load(t,tr) {
    const m=concordance[t.id], ref=source(t);
    const mismatch=tr('声明已变动，请复核公式。','The declaration changed. Review the notation.');
    if (!ref) throw new Error(mismatch);
    let text;
    if(m.lib==='FormalChem'){
      const archive=await formalChem(t.sources[ref.i],tr);
      const file=archive.files[m.path];
      const tail=file?.text.split('\n').slice(m.line-1).join('\n') || '';
      text=tail.slice(0,m.length);
      if (!/^\s*:=/.test(tail.slice(m.length))) throw new Error(mismatch);
    } else {
      const {excerpts}=await import('./excerpts.js');
      text=excerpts[t.id]?.[0];
    }
    if (!text || !['lemma ','theorem '].some(p=>text.startsWith(p+m.name)) || text[m.body-1]!==':')
      throw new Error(mismatch);
    return text;
  }

  function link(t,tr,lang) {
    const m=concordance[t.id], ref=source(t);
    if(!ref)return '';
    const isLocal=m.lib==='FormalChem';
    const url=isLocal?'source.html?'+new URLSearchParams({id:t.id,source:ref.i,file:m.path,lang}):ref.url;
    return `<div class="rs-anchor"><small>${tr('选读命题','Selected result')} · ${esc(m.lib)}${t.status==='imported'?'':' · '+esc(Atlas.statusLabel(t.status,tr))}</small>
      <a target="_blank" rel="noopener" href="${esc(url)}#L${m.line}">${esc(m.name)} · L${m.line} ↗</a>
      ${!isLocal?'<button data-notice>'+tr('署名与许可','Credits & licence')+'</button>':''}</div>`;
  }

  // The excerpt's own copyright lines and its library's licence (Apache-2.0 unless excerpts.js says otherwise).
  async function credits(id){
    const {excerpts,license,licenses}=await import('./excerpts.js');
    return [excerpts[id]?.[1],licenses[concordance[id].lib]??license].filter(Boolean).join('\n\n');
  }
  function notice(el,id){
    const btn=el.querySelector('[data-notice]');
    if(!btn)return;
    btn.onclick=async()=>{
      if(btn.nextElementSibling){btn.nextElementSibling.hidden=!btn.nextElementSibling.hidden;return;}
      const block=document.createElement('pre');
      btn.after(block);
      try { block.textContent=await credits(id); }
      catch(e){block.textContent=e.message;}
    };
  }

  function tokens(m){
    return m.math.split(/\s+/).map(word=>{
      const [label,alias]=word.split('@');
      const term=alias?.replaceAll('~',' ') || (label==='−'?'-':label);
      return {label,term,explicit:!!alias};
    });
  }
  function plate(t,tr) {
    if(!source(t))return '';
    return '<div class="rs-expression" dir="ltr">'+tokens(concordance[t.id]).map(({label})=>'<span>'+esc(label)+'</span>').join(' ')+'</div>'+
      '<p class="gloss">'+esc(tr(...concordance[t.id].gloss))+'</p>';
  }

  // Whole identifiers only. In particular do not match i inside "finrank".
  const ident=/[\p{L}\p{N}\p{M}_'′]/u;
  function ranges(text,term,start) {
    const result=[];
    for(let i=text.indexOf(term,start); i!==-1; i=text.indexOf(term,i+term.length)){
      const j=i+term.length;
      if(ident.test(term[0]) && ident.test(text[i-1]||''))continue;
      if(ident.test(term.at(-1)) && ident.test(text[j]||''))continue;
      if(term==='=' && ([':', '<', '>'].includes(text[i-1]) || text[j]==='>'))continue;
      result.push([i,j]);
    }
    return result;
  }

  function bind(area,t,text,tr) {
    const m=concordance[t.id], math=area.querySelector('.rs-expression');
    const pre=area.querySelector('.rs-declaration'), note=area.querySelector('[role=status]');
    const keys=area.querySelector('.rs-keys'), groups=new Map();
    pre.textContent=text;
    // Include occurrences of an explicitly bound parameter in the hypotheses.
    // Only match simple outer binders, never guess the types of free variables.
    const head=text.slice(0,m.body);
    const binders=[...head.matchAll(/[({]([\p{L}\p{M}\p{N}_'′ ]+)\s*:\s*([^(){}\n]+)[)}]/gu)];
    for(const [i,{label,term,explicit}] of tokens(m).entries()){
      if(!explicit && !/[\p{L}∑∫≤≥↔=<>∈∀∃√∧]/u.test(label))continue;
      const spans=ranges(text,term,m.body);
      if(!spans.length) {
        if(explicit)throw new Error(tr('符号待复核','Symbol needs review')+' · '+label);
        continue;
      }
      const binder=binders.find(b=>b[1].trim().split(/\s+/).includes(term));
      if(binder)spans.unshift(...ranges(head,term,0));
      if(!groups.has(term))groups.set(term,{label,spans,nodes:[],type:binder?.[2]});
      groups.get(term).nodes.push(math.children[i]);
    }
    for(const [term,{label,spans,nodes,type}] of groups){
      const key=document.createElement('button');
      key.textContent=label;
      key.title=term;
      keys.append(key);
      const select=()=>{
        for(const b of keys.children)b.setAttribute('aria-pressed',String(b===key));
        for(const x of math.children)x.classList.toggle('rs-active',nodes.includes(x));
        note.textContent=label+'　↔　'+term+(type?' : '+type:'');
        pre.replaceChildren();
        let last=0;
        for(const [i,j] of spans){
          const mark=document.createElement('mark');
          mark.textContent=text.slice(i,j);
          pre.append(text.slice(last,i),mark);
          last=j;
        }
        pre.append(text.slice(last));
      };
      for(const control of [...nodes,key]){
        control.classList.add('rs-token');
        control.onclick=control.onpointerenter=select;
      }
      key.onfocus=select;
    }
    keys.firstChild?.click();
  }
  return {source,load,link,notice,credits,plate,bind};
})();
