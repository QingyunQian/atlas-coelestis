// Share the planisphere's projection, motion clock and catalogue graph.
window.Celestial = (() => {
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const clamp = n => Math.min(1, Math.max(0, n));
  let api, panel, veil, departure, wave;
  const active = () => !!wave && api.selected() === wave.root;
  const has = id => active() && wave.depths.get(id)?.depth <= wave.progress;

  function init(bindings) {
    api = bindings;
    panel = document.getElementById('panel');
    veil = document.createElement('div');
    veil.className = 'celestial-veil';
    veil.setAttribute('aria-hidden', 'true');
    document.body.prepend(veil);
    reduced.addEventListener('change', () => {
      if (wave) {
        wave.progress = wave.limit;
        wave.playing = false;
        render();
      }
      api.redraw();
    });
    addEventListener('resize', () => {
      if (active()) requestAnimationFrame(() => { if (active()) fit(); });
    });
  }

  function depth(time, animated) {
    const {parallax, view} = api;
    if (!animated) {
      if (reduced.matches) veil.style.transform = '';
      return;
    }
    // The far field trails the rotating dust lane, even during touch panning.
    const x = 9 * Math.sin(time / 28) - 11 * Math.tanh(view.x / 900) - parallax.x * .65;
    const y = 6 * Math.sin(time / 19) - 10 * Math.tanh(view.y / 900) - parallax.y * .65;
    const zoom = clamp(Math.log2(view.k / .22) / 3);
    veil.style.transform = `translate3d(${x.toFixed(2)}px,${y.toFixed(2)}px,0) scale(${1 + .055 * zoom})`;
    veil.style.setProperty('--veil-shade', (.68 * zoom).toFixed(2));
  }

  function depart(from, to, fly) {
    if (wave && (wave.root !== to || fly)) dismiss(false);
    departure = fly && from && from !== to && !reduced.matches ? {from,to} : null;
  }

  function fly(target) {
    if (!target || !departure) return;
    const distance = Math.hypot(target.x-target.from.x, target.y-target.from.y);
    const span = Math.max(210, Math.min(innerWidth, innerHeight) * .58);
    const scale = distance * Math.min(target.from.k, target.k) / span;
    target.flight = {...departure, lift: Math.log1p(scale * .72), progress:0};
    target.duration = 860 + 570 * clamp(scale / 3);
    // Leave the book's own page turn intact when moving between adjacent leaves.
    if (scale > .6 && !panel.querySelector('.codex-turn')) {
      const leaf = panel.querySelector('.folio .leaf');
      if (leaf) {
        leaf.style.animationFillMode = 'backwards';
        leaf.style.animationDelay = Math.round(target.duration * .62) + 'ms';
      }
    }
    departure = null;
  }

  function arc(target, p) {
    if (!target.flight) return;
    const flight = target.flight;
    flight.progress = p * p * (3 - 2 * p);
    // Pull back through the middle of long journeys, preserving both endpoints.
    api.view.k *= Math.exp(-flight.lift * Math.sin(Math.PI * p) ** 2);
  }

  function thread(ctx, a, b, progress, flight) {
    const {px, py} = api;
    const x = px(a), y = py(a), dx = px(b)-x, dy = py(b)-y;
    const length = Math.hypot(dx,dy);
    if (length < 1) return;
    const bend = Math.min(flight ? 85 : 30, length * .12);
    const point = t => [length*t, -4*bend*t*(1-t)];
    ctx.save();
    ctx.translate(x,y);
    ctx.rotate(Math.atan2(dy,dx));
    ctx.lineWidth = flight ? 1.45 : 1;
    ctx.beginPath();
    ctx.moveTo(0,0);
    ctx.quadraticCurveTo(length * progress / 2, -2*bend*progress, ...point(progress));
    ctx.stroke();
    if (progress < 1) {
      ctx.shadowColor = ctx.strokeStyle;
      ctx.shadowBlur = 10;
      ctx.fillStyle = '#fff7d7';
      ctx.beginPath(); ctx.arc(...point(progress), flight ? 3 : 2, 0, Math.PI*2); ctx.fill();
    } else if (!flight && length > 40) {
      Atlas.chevron(ctx,length/2,-bend);
    }
    ctx.restore();
  }

  function draw(ctx, time, target, animated) {
    depth(time, animated);
    if (target?.flight && animated) {
      const {from,to,progress} = target.flight;
      ctx.save();
      ctx.strokeStyle = '#ffdc96';
      ctx.globalAlpha = Math.sin(Math.PI * progress) ** .5;
      thread(ctx,from,to,progress,true);
      ctx.restore();
    }
    if (!wave) return;
    if (!active()) { dismiss(false); return; }
    if (!wave.page.isConnected) render();
    if (wave.playing && animated && !target) {
      const elapsed = Math.min(.1, Math.max(0, time-wave.time));
      wave.progress = Math.min(wave.limit, wave.progress + elapsed / 1.18);
      if (wave.progress === wave.limit) wave.playing = false;
      update();
    }
    wave.time = time;
    ctx.save();
    ctx.strokeStyle = Atlas.edgeColors[wave.kind === 'prior' ? 'prior' : 'next'];
    for (const {a,b,depth} of wave.edges) {
      const p = clamp(wave.progress - depth + 1);
      if (!p) continue;
      ctx.globalAlpha = p === 1 ? .72 : .97;
      thread(ctx,a,b,p,false);
    }
    for (const [id,{depth}] of wave.depths) {
      if (depth > wave.progress) break;
      const star = api.byId.get(id);
      const age = wave.progress - depth;
      const flash = wave.playing ? 1-clamp(age*2) : 0;
      ctx.globalAlpha = .82;
      ctx.beginPath();
      ctx.arc(api.px(star),api.py(star),(depth ? 7 : 15) + flash*7,0,Math.PI*2);
      ctx.stroke();
    }
    ctx.restore();
  }

  function fit() {
    api.fit(wave.layers.flat());
  }

  function open(star, kind='next') {
    const root = api.byId.get(star?.id || star) ||
      AtlasSelection.suggest('ripple',t=>api.neighbours.get(t.id).some(link=>link.kind===kind));
    if (!root) return;
    dismiss(false);
    if (root !== api.selected() || panel.classList.contains('covered')) api.select(root);
    const depths = api.walk(root.id,kind);
    const layers = [], edges = [];
    // Preserve parallel routes to the same layer. Every line is a recorded dependency.
    for (const [id,{depth}] of depths) {
      const a = api.byId.get(id);
      (layers[depth] ??= []).push(a);
      for (const link of api.neighbours.get(id)) {
        if (link.kind === kind && depths.get(link.id)?.depth === depth+1)
          edges.push({a,b:api.byId.get(link.id),depth:depth+1});
      }
    }
    const page = document.createElement('section');
    page.className = 'folio ripple-page';
    const limit = layers.length-1;
    wave = {root,kind,depths,layers,edges,limit,page,time:0,
      progress:reduced.matches ? limit : 0, playing:!!limit && !reduced.matches};
    render();
    fit();
    page.querySelector('[data-back]').focus({preventScroll:true});
  }

  function dismiss(restore = true) {
    if (!wave) return false;
    const {root,page} = wave;
    wave = null;
    page.remove();
    if (restore && api.selected() === root) {
      api.frame(root,true);
      panel.querySelector('#closeP')?.focus({preventScroll:true});
    }
    api.redraw();
    return true;
  }

  function update() {
    const {tr} = api, {page,playing,progress,limit} = wave;
    const play = page.querySelector('[data-play]');
    const text = playing ? tr('Ⅱ 暂停','Ⅱ Pause') : progress >= limit ? tr('↻ 重播','↻ Replay') : tr('▷ 继续','▷ Resume');
    if (play.textContent !== text) play.textContent = text;
    const shown = Math.floor(progress);
    if (page.dataset.shown === String(shown)) return;
    page.dataset.shown = shown;
    page.querySelector('output').textContent = tr(`层 ${shown}/${limit}`,`Layer ${shown}/${limit}`);
    page.querySelector('input').value = shown;
    for (const item of page.querySelectorAll('[data-level]'))
      item.classList.toggle('lit',Number(item.dataset.level)<=shown);
  }

  function render() {
    if (!active()) return;
    const {tr} = api, esc = Atlas.escape;
    const {root,page,kind,layers,limit,depths} = wave;
    if (!page.isConnected) panel.append(page);
    delete page.dataset.shown;
    page.innerHTML = `
      <header>
        <button data-back>← ${tr('返回手稿','Back to folio')}</button>
        <span>${esc(root.id)} ✦ ${depths.size-1} ${tr('颗关联星','related stars')}</span>
      </header>
      <div class="leaf">
        <h2>${tr('理论涟漪','Ripples of Thought')}</h2>
        <p class="ripple-name">${esc(root.name)}</p>
        <div class="ripple-choices">
          <button data-way="next" aria-pressed="${kind==='next'}">${tr('衍生 →','Dependents →')}</button>
          <button data-way="prior" aria-pressed="${kind==='prior'}">${tr('← 上溯','← Prerequisites')}</button>
        </div>
        <p class="caveat">${tr('沿目录依赖逐层探索。箭头表示探索方向。点条目可改换起点。','Arrows follow exploration through catalogue dependencies. Pick an entry as the new origin.')}</p>
        ${limit ? layers.slice(1).map((group,i)=>`
          <section data-level="${i+1}">
            <h3>${tr(`第 ${i+1} 层`,`Layer ${i+1}`)} · ${group.length}</h3>
            ${group.map(star=>`<button data-origin="${esc(star.id)}"><code>${esc(star.id)}</code><span>${esc(star.name)}</span></button>`).join('')}
          </section>`).join('') : `<p>${tr('这个方向暂无记录，试试另一方向。','No links recorded in this direction. Try the other direction.')}</p>`}
      </div>
      <footer class="nearby" ${limit ? '' : 'hidden'}>
        <output></output>
        <input type="range" min="0" max="${limit}" aria-label="${tr('探索层数','Exploration depth')}">
        <button data-fit>${tr('全览','Fit all')}</button>
        <button data-play ${reduced.matches ? 'hidden' : ''}></button>
      </footer>`;
    page.querySelector('input').oninput = e => {
      wave.playing = false;
      wave.progress = Number(e.target.value);
      update();
      api.redraw();
    };
    page.onclick = e => {
      const button = e.target.closest('button');
      if (!button) return;
      const data = button.dataset;
      if ('back' in data) dismiss();
      if (data.way) {
        open(root,data.way);
        wave.page.querySelector('[aria-pressed="true"]').focus({preventScroll:true});
      }
      if (data.origin) open(data.origin,kind);
      if ('fit' in data) fit();
      if ('play' in data) {
        if (wave.progress >= limit) wave.progress = 0;
        wave.playing = !wave.playing;
        update();
        api.redraw();
      }
    };
    update();
    api.redraw();
  }

  return {init, open, depart, fly, arc, draw, active, has, dismiss, refresh:render};
})();
