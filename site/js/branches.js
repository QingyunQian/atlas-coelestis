// Catalogue relations only. A branch can be opened without leaving the current theorem.
window.atlasBranches = (() => {
  // Each heading describes the neighbouring star relative to the current branch point.
  const keys = {
    prior:   ['前置理论', 'Prerequisites', Atlas.edgeColors.prior, '#285b78', '6 4'],
    next:    ['后续理论', 'Builds on this', Atlas.edgeColors.next, '#85501b', '9 4 2 4'],
    broader: ['更一般的理论', 'Generalizations', '#a3e6c5', '#22634d', ''],
    case:    ['特例', 'Special cases', '#a3e6c5', '#22634d', ''],
    model:   ['近似理论', 'Approximations', '#ffb0b5', '#8b4044', '1 4'],
    target:  ['近似所对应的理论', 'Theory being approximated', '#ffb0b5', '#8b4044', '1 4'],
    equal:   ['等价表述', 'Equivalent formulations', '#d8beff', '#634272', '']
  };
  const open = new Set();
  let stars, neighbours, label;
  const visible = new Map(), lines = [];
  let api, page, root, preview;
  function clear() {
    open.clear();
    visible.clear();
    lines.length = 0;
    page = root = preview = null;
  }

  function init(options) {
    clear();
    api = options;
    ({byId:stars,neighbours,tr:label}=api);
  }

  // Visit opened stars in breadth-first order. Shared stars expand only at their
  // nearest occurrence, but every distinct catalogue edge is still shown once.
  function trace() {
    visible.clear();
    lines.length = 0;
    const seen = new Set();
    visible.set(root.id, {depth: 0, links: []});
    for (const [id, node] of visible) {
      if (!open.has(id)) continue;
      for (const link of neighbours.get(id)) {
        if (seen.has(link.edge)) continue;
        seen.add(link.edge);
        node.links.push(link);
        lines.push({link, depth: node.depth});
        if (!visible.has(link.id)) {
          visible.set(link.id, {depth: node.depth + 1, owner: link, links: []});
        }
      }
    }
    for (const id of open) if (!visible.get(id)?.links.length) open.delete(id);
    return [...visible.keys()].filter(id =>
      !open.has(id) && neighbours.get(id).some(link => !seen.has(link.edge)));
  }

  function element(tag, cls, text) {
    const el = document.createElement(tag);
    el.className = cls;
    if (text != null) el.textContent = text;
    return el;
  }

  function button(cls, text, action) {
    const b = element('button', cls, text);
    b.type = 'button';
    b.onclick = action;
    return b;
  }

  function heading(kind, count) {
    const [zh, en, , ink, dash] = keys[kind];
    const h = element('h3', 'branch-key');
    h.style.color = ink;
    const back = kind === 'prior' || kind === 'broader' || kind === 'target';
    // The branch point is the left end of each printed key.
    h.innerHTML = `<svg width="38" height="12" viewBox="0 0 38 12" aria-hidden="true"
      fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round">
      <path d="${kind === 'equal' ? 'M1 4H37M1 8H37' : 'M1 6H37'}" stroke-dasharray="${dash || 'none'}"/>
      ${kind === 'equal' ? '' : `<path d="${back ? 'M8 2L2 6L8 10' : 'M30 2L36 6L30 10'}"/>`}
      </svg>`;
    h.append(label(zh, en), element('span', 'branch-count', count));
    return h;
  }

  function fitRelations() {
    api.fit([...visible.keys()].map(id => stars.get(id)));
  }

  function render() {
    const more = trace();
    const layer = Math.max(...[...open].map(id => visible.get(id).depth));
    const fragment = document.createDocumentFragment();
    const title = element('div', 'branch-title', label('目录中的理论关系', 'Catalogue relations'));
    const n = visible.size - 1;
    const overview = button('branch-overview',
      label(`总览 ${n} 颗关联星`, `View ${n} linked ${n === 1 ? 'star' : 'stars'}`), fitRelations);
    overview.dataset.action = 'overview';
    title.append(overview);
    fragment.append(title);
    const controls = element('div', 'branch-tools');
    function tool(name, text, action, disabled = false) {
      const b = button('branch-tool', text, action);
      b.dataset.action = name;
      b.disabled = disabled;
      controls.append(b);
    }
    if (more.length || layer > 0) {
      tool('expand', label('＋ 展开一层', '+ Expand layer'), () => {
        more.forEach(id => open.add(id));
        update('[data-action="expand"]');
      }, !more.length);
      tool('collapse', label('− 收回一层', '− Fold layer'), () => {
        for (const id of open) if (visible.get(id).depth === layer) open.delete(id);
        update('[data-action="collapse"]');
      }, layer === 0);
    }
    tool('focus', label('◎ 回到焦点', '◎ Recenter'), () => api.fit([root]));
    fragment.append(controls);

    function appendLinks(container, node) {
      for (const kind of Object.keys(keys)) {
        const group = node.links.filter(link => link.kind === kind);
        if (!group.length) continue;
        const list = element('ul', 'branch-list');
        container.append(heading(kind, group.length), list);
        for (const link of group) {
          const {id} = link, star = stars.get(id), child = visible.get(id);
          const item = element('li', 'branch-item');
          const row = element('div', 'branch-row');
          const jump = button('branch-jump', null, () => api.select(star));
          jump.dataset.id = id;
          jump.append(element('span', 'branch-id', id), element('span', 'branch-name', star.name));
          jump.onmouseenter = jump.onfocus = () => { preview = link; api.redraw(); };
          jump.onmouseleave = jump.onblur = () => { preview = null; api.redraw(); };
          row.append(jump);
          item.append(row);
          list.append(item);
          if (child.owner !== link || (!open.has(id) && !more.includes(id))) continue;
          const expanded = open.has(id);
          const toggle = button('branch-toggle', expanded ? '−' : '＋', () => {
            if (expanded) open.delete(id);
            else open.add(id);
            update(`[data-expand="${id}"]`);
          });
          toggle.dataset.expand = id;
          toggle.setAttribute('aria-expanded', expanded);
          toggle.title = (expanded ? label('收回分支', 'Fold branch') : label('展开分支', 'Expand branch')) + ' · ' + id;
          toggle.setAttribute('aria-label', toggle.title);
          row.append(toggle);
          if (expanded) {
            const nested = element('div', 'branch-nested');
            nested.append(element('div', 'branch-from', label(`从 ${id} 出发`, `From ${id}`)));
            appendLinks(nested, child);
            item.append(nested);
          }
        }
      }
    }
    appendLinks(fragment, visible.get(root.id));
    page.replaceChildren(fragment);
  }

  function update(selector) {
    preview = null;
    render();
    const control = page.querySelector(selector);
    (control && !control.disabled ? control : page.querySelector('.branch-tool:enabled'))?.focus({preventScroll: true});
    fitRelations();
    api.redraw();
  }

  function mount(container, th) {
    if (root !== th) clear();
    page = container;
    root = th;
    preview = null;
    page.classList.add('branches');
    if (!neighbours.get(th.id)?.length) {
      page.textContent = label('目录尚未标注相关理论。', 'No related theories recorded yet.');
      return;
    }
    open.add(root.id);
    render();
  }

  function draw(ctx, selected, px, py, tsec, k) {
    if (!selected || selected !== root) return false;
    ctx.save();
    ctx.lineCap = ctx.lineJoin = 'round';
    for (const {link, depth} of lines) {
      const {from, to, type} = link.edge;
      const reverse = type === 'depends' || type === 'approximates';
      const a = stars.get(reverse ? to : from), b = stars.get(reverse ? from : to);
      const x = px(a), y = py(a), dx = px(b) - x, dy = py(b) - y;
      const length = Math.hypot(dx, dy), bow = Math.min(65, length * .14);
      const [, , color, , dash] = keys[link.kind];
      ctx.save();
      ctx.translate(x, y);
      ctx.rotate(Math.atan2(dy, dx));
      ctx.globalAlpha = preview ? (preview === link ? 1 : .23) : depth ? .68 : .95;
      ctx.lineWidth = preview === link ? 2.6 : depth ? 1.25 : 1.65;
      ctx.strokeStyle = color;
      ctx.setLineDash(dash ? dash.split(' ').map(Number) : []);
      ctx.lineDashOffset = -tsec * 7;
      ctx.beginPath();
      for (const shift of type === 'equivalent' ? [-2, 2] : [0]) {
        ctx.moveTo(0, shift);
        ctx.quadraticCurveTo(length / 2, shift - bow, length, shift);
      }
      ctx.stroke();
      ctx.setLineDash([]);
      if (length > 34 && type !== 'equivalent') Atlas.chevron(ctx, length / 2, -bow / 2);
      if (visible.get(link.id).owner === link || preview === link) {
        ctx.beginPath();
        ctx.arc(link.id === a.id ? 0 : length, 0, preview === link ? 12 : k < .4 ? 6 : 9, 0, Math.PI * 2);
        ctx.stroke();
      }
      ctx.restore();
    }
    ctx.restore();
    return true;
  }

  return {init, mount, draw, clear, has: id => id !== root?.id && visible.has(id)};
})();
