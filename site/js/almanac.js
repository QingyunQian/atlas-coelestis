// Years order the leaves. Only explicit catalogue dependencies form branches.
window.openAlmanac = (stars, byId, selected, tr, select) => {
  const book = document.createElement('dialog');
  book.className = 'almanac';
  book.setAttribute('aria-labelledby', 'almanac-title');
  document.body.append(book);
  function add(parent, tag, text, cls) {
    const node = document.createElement(tag);
    if (cls) node.className = cls;
    if (text) node.textContent = text;
    parent.append(node);
    return node;
  }
  const head = add(book, 'header');
  const pause = add(head,'button','Ⅱ','annual-pause');
  pause.setAttribute('aria-label',tr('暂停流光','Pause starlight'));
  pause.onclick=()=>{
    const still=book.classList.toggle('annual-still');
    pause.textContent=still?'▷':'Ⅱ';
    pause.setAttribute('aria-label',still?tr('继续流光','Resume starlight'):tr('暂停流光','Pause starlight'));
  };
  const close = add(head, 'button', '×');
  close.setAttribute('aria-label', tr('合上年鉴','Close almanac'));
  close.onclick = () => book.close();
  add(head,'h2',tr('星河年鉴','The Celestial Almanac')).id='almanac-title';
  add(head,'p',tr('按最早所引文献的出版年排列。枝线表示目录中的前置关系，不能据此判断首创或历史影响。',
    'Ordered by earliest cited publication. Branches show catalogue prerequisites. Neither establishes priority or historical influence.'));
  const tools = add(head,'div',null,'annual-tools');
  const focus = add(tools,'select'), jump = add(tools,'select');
  focus.setAttribute('aria-label',tr('选择谱系中心','Focus theory'));
  jump.setAttribute('aria-label',tr('跳至年份','Jump to year'));
  const all = tr('全部条目','All entries');
  focus.add(new Option(all,''));
  for (const t of stars) focus.add(new Option(t.id+' · '+t.name,t.id));
  focus.value=selected?.id||AtlasSelection.suggest('almanac',t=>t.referenceYear&&(t.depends.length||t.requiredBy.length))?.id||'';
  const roll = add(book,'div',null,'annual-roll');
  const tree = add(roll,'div',null,'annual-tree');
  const svg = document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.setAttribute('aria-hidden','true');
  const undated = tr('未纪年','Undated');
  const sections = new Map();
  jump.onchange = () => {
    const leaf = sections.get(jump.value);
    if (leaf) roll.scrollTop = leaf.offsetTop;
  };
  function branches() {
    svg.replaceChildren();
    const root = tree.querySelector('.annual-root');
    const width=tree.clientWidth, narrow=width<570;
    const center=narrow?width*.135:width*.5;
    const amplitude=narrow?width*.064:width*.082;
    const leaves=[...tree.querySelectorAll('.annual-leaf')];
    const points=leaves.map((leaf,i)=>{
      const y=leaf.offsetTop+leaf.offsetHeight/2;
      const x=center+amplitude*Math.sin(i*1.13-.6);
      leaf.style.setProperty('--star-x',x+'px');
      return {x,y};
    });
    function line(d,cls) {
      const p=document.createElementNS(svg.namespaceURI,'path');
      p.setAttribute('d',d);
      p.setAttribute('class',cls);
      svg.append(p);
      return p;
    }
    // Match tangents across stars so each current flows through the bend.
    function segment(i,k,offsetA,offsetB) {
      const a=points[i], b=points[k], dy=(b.y-a.y)/3;
      const slope=n=>amplitude*1.13*Math.cos(n*1.13-.6)/leaves[n].offsetHeight;
      return ` C${a.x+offsetA+slope(i)*dy} ${a.y+dy} ${b.x+offsetB-slope(k)*dy} ${b.y-dy} ${b.x+offsetB} ${b.y}`;
    }
    if(!points.length)return;
    for(let j=-3;j<=3;j++){
      const offset=i=>j*(narrow?1.6:3.6)*Math.cos(i*.78);
      const x=points[0].x+offset(0);
      let d=`M${x-amplitude*.46} 0 L${x} ${points[0].y}`;
      for(let i=1;i<points.length;i++)d+=segment(i-1,i,offset(i-1),offset(i));
      line(d,j===0?'stream-haze':'stream-thread');
    }
    if(!root)return;
    const start=leaves.indexOf(root);
    for(const [i,leaf] of leaves.entries()){
      if(i===start)continue;
      const before=leaf.classList.contains('annual-before');
      const from=before?i:start,to=before?start:i,step=from<to?1:-1;
      const spread=(narrow?2:5)*(i%7-3);
      let d='M'+points[from].x+' '+points[from].y;
      for(let k=from;k!==to;k+=step){
        d+=segment(k,k+step,k===from?0:spread,k+step===to?0:spread);
      }
      const colour=before?'upstream':'downstream';
      line(d,'tributary '+colour);
      const ray=line(d,'annual-ray '+colour);
      ray.setAttribute('pathLength','1000');
      ray.style.animationDelay=(-i*1.37)+'s';
      ray.style.animationDuration=(5+Math.abs(to-from)*.8)+'s';
      leaf.onpointerenter=()=>ray.classList.add('lit');
      leaf.onpointerleave=()=>ray.classList.remove('lit');
    }
  }
  function render() {
    tree.replaceChildren(svg);
    sections.clear();
    jump.replaceChildren(new Option(tr('跳至年份','Jump to year'),''));
    const root=byId.get(focus.value);
    const list=stars.filter(t=>!root || t===root || root.depends.includes(t.id) || t.depends.includes(root.id));
    list.sort((a,b)=>(a.referenceYear||Infinity)-(b.referenceYear||Infinity));
    for (const t of list) {
      const year=String(t.referenceYear||undated);
      const before=root?.depends.includes(t.id);
      const leaf=add(tree,'div',null,'annual-leaf'+(root===t?' annual-root':before?' annual-before':''));
      if (!sections.has(year)) {
        sections.set(year,leaf);
        jump.add(new Option(year,year));

      }
      const title=add(leaf,'button',null,'annual-name');
      add(title,'em',year,'annual-year');
      const relation=!root?'':t===root?tr('本篇','Focus'):before?tr('前置','Prerequisite'):tr('后续','Dependent');
      add(title,'small',[t.id,relation].filter(Boolean).join('  ·  '));
      add(title,'span',t.name);
      title.onclick=()=>{book.close();select(t);};
      const link=add(leaf,'button',t===root?all:tr('看分支','Branches'),'annual-link');
      link.setAttribute('aria-label',t.id+' · '+link.textContent);
      link.onclick=()=>{focus.value=t===root?'':t.id;render();focus.focus();};
    }
    roll.scrollTop=0;
    branches();
  }
  const observer=new ResizeObserver(branches);
  book.onclose=()=>{observer.disconnect();book.remove();};
  focus.onchange=render;
  Instruments.siblings(book,'almanac',()=>[byId.get(focus.value)]);
  book.showModal();
  render();
  observer.observe(tree);
};
