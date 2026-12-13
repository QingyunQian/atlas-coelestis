/* Bilingual editorial notes for a folio. Data is fetched only when a note opens. */
const ReadingNotes = (() => {
  const getExplanations = readingData('explain.json');
  const getConcepts = readingData('concepts.json');

  const el = (tag, cls, text) => {
    const node = document.createElement(tag);
    if (cls) node.className = cls;
    if (text != null) node.textContent = text;
    return node;
  };

  function inline(parent, source, open) {
    // Recognize a small, safe Markdown subset. All unrecognized text stays text.
    const pattern = /(\*\*[^*]+\*\*|`[^`]+`|\$[^$]+\$|\b[A-Z]{2,4}-\d{2}(?:\.\d+)?\b)/g;
    let at = 0;
    for (const match of source.matchAll(pattern)) {
      if (match.index > at) parent.append(document.createTextNode(source.slice(at, match.index)));
      const token = match[0];
      if (token.startsWith('**')) parent.append(el('strong', '', token.slice(2, -2)));
      else if (token.startsWith('`')) parent.append(el('code', '', token.slice(1, -1)));
      else if (token.startsWith('$')) parent.append(el('span', 'rn-math', token));
      else {
        const button = el('button', 'rn-ref', token);
        button.type = 'button';
        button.addEventListener('click', () => open(token));
        parent.append(button);
      }
      at = match.index + token.length;
    }
    if (at < source.length) parent.append(document.createTextNode(source.slice(at)));
  }

  function markdown(parent, source, open) {
    const lines = String(source || '').split(/\r?\n/);
    let list;
    for (const line of lines) {
      if (!line.trim()) { list = null; continue; }
      const heading = /^(#{1,3})\s+(.+)$/.exec(line);
      const bullet = /^\s*[-*]\s+(.+)$/.exec(line);
      if (heading) {
        list = null;
        const p = el('p', 'rn-heading'); inline(p, heading[2], open); parent.append(p);
      } else if (bullet) {
        if (!list) { list = el('ul'); parent.append(list); }
        const li = el('li'); inline(li, bullet[1], open); list.append(li);
      } else {
        list = null;
        const p = el('p'); inline(p, line, open); parent.append(p);
      }
    }
  }

  function mount(container, th, tr, open) {
    const ids = Array.isArray(th.conceptIds) ? th.conceptIds : [];
    if (!th.explained && !ids.length) return null;

    const root = el('section', 'reading-notes');
    const outer = el('details', 'rn-shell');
    const summary = el('summary', 'rn-title');
    summary.append(el('span', '', tr('旁注与概念','Reading notes')));
    summary.append(el('span', 'rn-mark', '＋'));
    outer.append(summary);
    const body = el('div', 'rn-body');

    if (th.explained) {
      const section = el('details', 'rn-section rn-explanation');
      section.append(el('summary', '', tr('概念讲解','Conceptual explanation')));
      const content = el('div', 'rn-content');
      section.append(content);
      let attempted = false;
      section.addEventListener('toggle', async () => {
        if (!section.open || attempted) return;
        attempted = true;
        content.append(el('p', 'rn-status', tr('载入讲解…','Loading explanation…')));
        try {
          const data = await getExplanations();
          content.replaceChildren();
          const item = data?.[th.id];
          const language = tr('zh','en');
          const text = item?.[language] || item?.en || item?.zh;
          if (!text) {
            content.append(el('p', 'rn-status', tr('此理论暂无讲解文本。','No explanation text is available for this theory.')));
            return;
          }
          if (!item.reviewed) content.append(el('p', 'rn-draft', tr('未经审核的讲解草稿','Unreviewed explanation draft')));
          markdown(content, text, open);
        } catch (_) {
          content.replaceChildren(el('p', 'rn-error', tr('讲解暂时无法载入，请稍后再试。','The explanation could not be loaded. Please try again later.')));
          attempted = false;
        }
      });
      body.append(section);
    }

    if (ids.length) {
      const section = el('details', 'rn-section rn-concepts');
      section.append(el('summary', '', tr('相关概念','Related concepts')));
      const content = el('div', 'rn-content');
      section.append(content);
      let attempted = false;
      section.addEventListener('toggle', async () => {
        if (!section.open || attempted) return;
        attempted = true;
        content.append(el('p', 'rn-status', tr('载入概念…','Loading concepts…')));
        try {
          const data = await getConcepts();
          content.replaceChildren();
          const matches = data.filter(item => ids.includes(item.id));
          if (!matches.length) {
            content.append(el('p', 'rn-status', tr('暂无可显示的相关概念。','No related concepts are available.')));
            return;
          }
          for (const item of matches) {
            const card = el('article', 'rn-concept');
            const name = item[tr('zh','en')] || item.en || item.zh || item.id;
            card.append(el('h4', '', name));
            if (!item.reviewed) card.append(el('p', 'rn-draft', tr('未经审核的概念定义', 'Unreviewed concept definition')));
            else card.append(el('p', 'rn-meta', tr('概念审核：', 'Concept reviewed by: ') + item.reviewed));
            const definition = item.definition?.[tr('zh','en')] || item.definition?.en || item.definition?.zh;
            if (definition) markdown(card, definition, open);
            const meta = [item.symbol, item.unit].filter(Boolean).join(' · ');
            if (meta) card.append(el('p', 'rn-meta', meta));
            card.append(el('p', 'rn-editorial', tr('编辑性关联 · 非理论依赖','Editorial association · not a theory dependency')));
            const links = el('div', 'rn-links');
            for (const key of [...(item.theories || []), ...(item.propositions || [])]) {
              const button = el('button', '', key);
              button.type = 'button';
              button.addEventListener('click', () => open(key));
              links.append(button);
            }
            if (links.childNodes.length) card.append(links);
            content.append(card);
          }
        } catch (_) {
          content.replaceChildren(el('p', 'rn-error', tr('概念暂时无法载入，请稍后再试。','Concepts could not be loaded. Please try again later.')));
          attempted = false;
        }
      });
      body.append(section);
    }
    outer.append(body);
    root.append(outer);
    container.append(root);
    return root;
  }

  return {mount};
})();
