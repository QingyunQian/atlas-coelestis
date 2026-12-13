// The reader moves the live folio into a modal so source links, bookmarks and
// expanded branches have one owner and retain their listeners on both layouts.
window.atlasBook = (() => {
  const narrow = matchMedia('(max-width: 760px)');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const paper = new Image();
  let current, dialog, direction = 0, frame;
  const tr = Atlas.translator(()=>current.lang);

  function make(tag, className, text) {
    const el = document.createElement(tag);
    el.className = className;
    if (text) el.textContent = text;
    return el;
  }

  // Render the moving sheet in narrow strips. The tangent changes along the
  // paper, so the leading edge bends before the spine and casts a moving shadow.
  function turn(sign, previous) {
    if (reduced.matches) return;
    const {folio} = current;
    cancelAnimationFrame(frame);
    folio.querySelector('.codex-turn')?.remove();
    const spread = dialog && !narrow.matches;
    const w = folio.clientWidth / (spread ? 2 : 1), h = folio.clientHeight;
    if (!w || !h) return;
    const layer = make('canvas', 'codex-turn');
    layer.setAttribute('aria-hidden', 'true');
    layer.width = folio.clientWidth; layer.height = h;
    folio.append(layer);
    const c = layer.getContext('2d');
    const sheet = make('canvas', '');
    sheet.width = w; sheet.height = h;
    const ink = sheet.getContext('2d');
    function print(book) {
      ink.fillStyle = '#efe6d3';
      ink.fillRect(0, 0, w, h);
      if (paper.naturalWidth) ink.drawImage(paper, 0, 0, w, h);
      ink.fillStyle = '#182d4499';
      ink.textAlign = 'center';
      ink.font = 'italic 15px Georgia, serif';
      ink.fillText(book.th.id + '   ·   Fol. ' + (book.pos + 1), w * .52, h * .15);
      ink.font = '34px Pinyon, Georgia, serif';
      ink.fillText(book.th.name, w * .52, h * .27, w * .76);
      ink.fillStyle = '#823f2c99';
      ink.font = '22px Georgia, serif';
      ink.fillText('☙  ✧  ❧', w * .52, h * .36);
    }
    print(previous);
    const duration = parseFloat(getComputedStyle(folio).getPropertyValue('--turn-time')) || 560;
    const start = performance.now();
    let verso = false;
    function sweep(now) {
      if (!folio.isConnected || now - start >= duration) return layer.remove();
      const t = Math.max(0, (now - start) / duration);
      const angle = Math.PI * (.5 - .5 * Math.cos(Math.PI * t));
      const lift = Math.sin(angle);
      if (!verso && t > .5) { verso = true; print(current); }
      c.clearRect(0, 0, layer.width, h);
      c.save();
      c.translate(spread ? w : sign > 0 ? 0 : w, h / 2);
      c.scale(sign, 1);
      const strips = 84, width = w / strips;
      let x = 0, z = 0, last = 0;
      c.globalAlpha = Math.min(1, t * 9, (1 - t) * 8);
      const shadow = c.createLinearGradient(-w, 0, w, 0);
      const centre = .5 + .32 * Math.cos(angle);
      shadow.addColorStop(0, 'transparent');
      shadow.addColorStop(centre, 'rgba(39,23,9,' + (.42 * lift) + ')');
      shadow.addColorStop(1, 'transparent');
      c.fillStyle = shadow;
      c.fillRect(-w, -h / 2, 2 * w, h);
      for (let i = 0; i < strips; i++) {
        const a = angle + 1.7 * lift * ((i + .5) / strips - .5);
        x += width * Math.cos(a);
        z += width * Math.sin(a);
        const scale = 1 / (1 - z / (w * 4));
        const edge = x * scale;
        const left = Math.min(last, edge), span = Math.abs(edge - last) + 1;
        const top = -h * scale / 2 + lift * (i / strips) ** 2 * 28;
        const mirrored = (edge < last) !== (sign < 0);
        const src = (mirrored ? strips - 1 - i : i) * width;
        c.drawImage(sheet, src, 0, width, h, left, top, span, h * scale);
        c.fillStyle = 'rgba(68,39,15,' + (.34 * Math.sin(a) ** 2) + ')';
        c.fillRect(left, top, span, h * scale);
        last = edge;
      }
      c.restore();
      frame = requestAnimationFrame(sweep);
    }
    frame = requestAnimationFrame(sweep);
  }

  function step(sign) {
    direction = sign;
    (sign > 0 ? current.next : current.prev)();
    direction = 0;
  }

  function side(right) {
    const {folio, switcher, leaf, appendix} = current;
    folio.classList.toggle('verso', right);
    switcher.textContent = right ? tr('← 正文', '← Text') : tr('资料与关系 →', 'Sources & links →');
    switcher.setAttribute('aria-expanded', String(right));
    (right ? appendix : leaf).focus({preventScroll: true});
  }

  function advance(sign) {
    if (dialog && narrow.matches && current.folio.classList.contains('verso') === (sign < 0)) {
      side(sign > 0);
      turn(sign, current);
    } else step(sign);
  }

  function show() {
    const {panel, folio, leaf, th, d, opener, number} = current;
    const scroll = leaf.scrollTop;
    dialog = make('dialog', 'codex');
    dialog.setAttribute('aria-label', th.name);
    panel.append(dialog);
    dialog.append(folio);
    opener.replaceWith(number);
    const exit = make('button', 'codex-exit', tr('收起书页 ↙', 'Close book ↙'));
    exit.onclick = close;
    folio.querySelector('header').append(exit);
    const appendix = make('section', 'codex-sources');
    appendix.tabIndex = 0;
    const heading = tr('资料与关系', 'Sources & relations');
    appendix.setAttribute('aria-label', heading);
    appendix.append(make('div', 'codex-heading', heading));
    const switcher = make('button', 'codex-switch');
    switcher.onclick = () => advance(folio.classList.contains('verso') ? -1 : 1);
    number.after(switcher);
    leaf.after(appendix);
    const figure = make('figure', 'codex-plate');
    figure.innerHTML = atlasPlates.svg(d.n);
    if (figure.firstChild) {
      figure.append(make('figcaption', '', d[current.lang]));
      (leaf.querySelector('.gloss') || leaf.querySelector('.ornament'))?.after(figure);
    }
    const moved = [];
    for (const item of leaf.querySelectorAll(':scope > :is(details,.source-list,.links,.caveat)')) {
      const here = document.createComment('folio');
      item.before(here);
      moved.push({item, here, open: item.open});
      appendix.append(item);
      if (item.matches('details') && item.querySelector('pre')) item.open = true;
    }
    Object.assign(current, {exit, switcher, appendix, moved, figure, scroll});
    dialog.oncancel = e => { e.preventDefault(); close(); };
    // These explicit map actions need the sky visible. Expanding a branch
    // also changes the framing, but keeps the reader on the current page.
    dialog.onclick = e => {
      if (e.target.closest('.branches [data-action="overview"], .branches [data-action="focus"]')) close();
    };
    dialog.onkeydown = e => {
      if (e.altKey || e.metaKey || e.ctrlKey || e.shiftKey) return;
      if (!['Escape', 'ArrowRight', 'ArrowLeft'].includes(e.key)) return;
      if (e.key !== 'Escape' && e.target.closest('textarea,input,select,[contenteditable]')) return;
      e.stopPropagation();
      e.preventDefault();
      if (e.key === 'Escape') close();
      else advance(e.key === 'ArrowRight' ? 1 : -1);
    };
    dialog.showModal();
    leaf.scrollTop = 0;
    side(false);
  }

  function close() {
    if (!dialog) return;
    const {folio, leaf, opener, number, moved, appendix, exit, switcher, figure, scroll} = current;
    cancelAnimationFrame(frame);
    folio.querySelector('.codex-turn')?.remove();
    dialog.close();
    dialog.before(folio);
    dialog.remove();
    dialog = null;
    for (const {item, here, open} of moved) {
      here.replaceWith(item);
      if (open !== undefined) item.open = open;
    }
    for (const el of [appendix, exit, switcher, figure]) el.remove();
    folio.classList.remove('verso');
    number.replaceWith(opener);
    leaf.scrollTop = scroll;
    opener.focus({preventScroll: true});
  }

  function mount(options) {
    if (!paper.src) paper.src = 'assets/notebook-leaf.webp';
    const previous = current, full = Boolean(dialog);
    // A panel may be replaced while its modal is open. Close the old modal
    // before creating a new one, while its original folio is still current.
    if (full) close();
    const {panel, th} = options;
    const folio = panel.querySelector('.folio');
    const leaf = folio.querySelector('.leaf');
    const number = folio.querySelector('.nearby span');
    const opener = make('button', 'codex-open');
    current = {...options, folio, leaf, number, opener};
    opener.textContent = tr('全屏阅读', 'Open book');
    opener.title = number.textContent;
    opener.setAttribute('aria-haspopup', 'dialog');
    opener.onclick = show;
    number.replaceWith(opener);
    folio.querySelector('#prevStar').onclick = () => step(-1);
    folio.querySelector('#nextStar').onclick = () => step(1);
    let touch;
    folio.addEventListener('pointerdown', e => {
      if (!e.isPrimary || e.pointerType === 'mouse' || e.target.closest('a,button,pre,summary,select,input,textarea')) {
        touch = null;
        return;
      }
      touch = e;
    });
    folio.addEventListener('pointerup', e => {
      if (touch?.pointerId !== e.pointerId) return;
      const dx = e.clientX - touch.clientX, dy = e.clientY - touch.clientY;
      touch = null;
      if (Math.abs(dx) > 56 && Math.abs(dx) > Math.abs(dy) * 1.6) advance(dx < 0 ? 1 : -1);
    });
    folio.addEventListener('pointercancel', () => { touch = null; });
    if (full) show();
    if (previous && previous.th !== th && (full || direction)) turn(direction || 1, previous);
  }

  return {mount, close};
})();
