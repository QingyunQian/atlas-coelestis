// Exercise the public UI handlers with an injectable Web Storage implementation.
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const path = require('node:path');
const {test} = require('node:test');
const vm = require('node:vm');

const routeKey = 'atlas-itinerary-v1';
const favoritesKey = 'atlas-voyage-favorites';
const visitedKey = 'atlas-voyage-visited';
const draftKey = 'atlas-manuscript-v1:QM-02.2:explore';
const stars = [{id: 'QM-02', name: 'Variational bounds'}, {id: 'QM-03', name: 'Another theory'}];
const tr = (_, en) => en;
const route = title => JSON.stringify({title, preface: '', ids: []});

class Element extends EventTarget {
  constructor(tag = '') {
    super();
    this.tag = tag;
    this.dataset = {};
    this.nodes = new Map();
    this.children = [];
    this.attributes = new Map();
    this.textContent = '';
    this.value = '';
  }
  setAttribute(key, value) { this.attributes.set(key, value); }
  querySelector(selector) {
    if (!this.nodes.has(selector)) this.nodes.set(selector, new Element());
    return this.nodes.get(selector);
  }
  querySelectorAll() { return []; }
  append(...children) { this.children.push(...children); }
  prepend(child) { this.children.unshift(child); }
  replaceChildren(...children) { this.children = children; }
  focus() {}
  showModal() { this.open = true; }
}

function launch(initial = {}, {locksEnabled = true, shared} = {}) {
  const values = shared?.values || new Map(Object.entries(initial));
  const readErrors = new Set(), writeErrors = new Set();
  const body = new Element('body'), listeners = new Map(), downloads = [];
  const manuscriptFields = [];
  let queue = Promise.resolve();
  const locks = locksEnabled ? (shared?.locks || {request: (_name, _options, callback) => { const result = queue.then(callback); queue = result.catch(() => {}); return result; }}) : undefined;
  const context = vm.createContext({
    window: {}, navigator: {locks},
    addEventListener(type, listener) {
      if (!listeners.has(type)) listeners.set(type, []);
      listeners.get(type).push(listener);
    },
    localStorage: {
      getItem(key) {
        if (readErrors.has(key)) throw new Error('Unreadable');
        return values.get(key) ?? null;
      },
      setItem(key, value) {
        if (writeErrors.has(key)) throw new Error('Quota exceeded');
        values.set(key, value);
      },
      removeItem(key) { values.delete(key); }
    },
    document: {
      body, hidden: true,
      createElement: tag => new Element(tag),
      addEventListener() {},
      getElementById: () => new Element(),
      querySelector: () => null,
      querySelectorAll: () => manuscriptFields
    },
    MutationObserver: class { observe() {} },
    matchMedia: () => ({matches: true, addEventListener() {}}),
    location: {hash: ''},
    Option: class {},
    Instruments: {siblings() {}},
    Atlas: {
      escape: value => String(value ?? ''), statusLabel: value => value,
      download: (_, value) => downloads.push(value)
    }
  });
  vm.runInContext(readFileSync(path.join(__dirname, '../../site/js/atomic-storage.js'), 'utf8'), context);
  context.AtlasAtomicStorage = context.window.AtlasAtomicStorage;
  for (const name of ['bibliotheca', 'voyage', 'manuscript']) {
    vm.runInContext(readFileSync(path.join(__dirname, `../../site/js/${name}.js`), 'utf8'), context, {filename: name});
  }
  const bindings = {stars, selected: () => stars[0], byId: new Map(stars.map(s => [s.id, s])), tr};
  return {
    values, readErrors, writeErrors, downloads, flush: () => new Promise(resolve => setImmediate(resolve)),
    isolated: key => 'atlas-atomic-v2:' + key,
    storageEvent(key) { for (const callback of listeners.get('storage')) callback({key}); },
    async openRoute() {
      const api = context.window.Bibliotheca;
      if (!body.children.some(node => node.className === 'bib-desk')) {
        api.init({...bindings, voyage: {isFavorite: () => false}});
      }
      await api.open('routes');
      const sheet = body.children.find(node => node.className === 'bib-desk').querySelector('.bib-sheet');
      return {
        status: () => sheet.querySelector('[data-save]').textContent,
        change: value => sheet.querySelector('[data-title]').oninput({target: {value}}),
        export: () => sheet.onclick({target: {closest: () => ({dataset: {bib: 'json'}})}})
      };
    },
    openVoyage() {
      return context.window.initVoyage({...bindings, dirs: [], lang: () => 'en'});
    },
    voyageStatus() {
      return body.children.find(node => node.className === 'voyage-storage-status').textContent;
    },
    openManuscript() {
      const leaf = new Element(), ornament = leaf.querySelector('.ornament');
      const folio = new Element();
      let root;
      ornament.after = node => { root = node; };
      leaf.closest = () => folio;
      vm.runInContext('Manuscript', context).mount(leaf, stars[0], tr);
      const drafts = root.children.slice(2).map(activity => activity.children.find(node => node.className === 'manuscript-draft'));
      manuscriptFields.splice(0, manuscriptFields.length, ...drafts.map(node => node.children[1]));
      const field = manuscriptFields.find(node => node.dataset.manuscriptDraft === draftKey);
      const status = drafts.find(node => node.children.includes(field)).children[2];
      return {
        field,
        status: () => status.textContent,
        change(value) { field.value = value; field.dispatchEvent(new Event('input')); }
      };
    }
  };
}

test('an unreadable or malformed saved route survives a new exportable draft', async () => {
  for (const raw of ['', 'null', '{"ids":"bad"}', '{"ids":[],"reasons":[]}', '{"ids":["retired-id"]}', '{"ids":[],"futureField":true}']) {
    const page = launch({[routeKey]: raw});
    const editor = await page.openRoute();
    editor.change('Current draft');
    await editor.export();
    assert.equal(page.values.get(routeKey), raw);
    assert.match(editor.status(), /saved itinerary could not be read/);
    assert.equal(JSON.parse(page.downloads.at(-1)).title, 'Current draft');
  }
  const page = launch({[routeKey]: route('Earlier draft')});
  page.readErrors.add(routeKey);
  const editor = await page.openRoute();
  page.readErrors.delete(routeKey);
  editor.change('Still only in memory');
  assert.equal(page.values.get(routeKey), route('Earlier draft'));
});

test('legacy route stays intact, isolated edits save, and old-tab updates block later edits', async () => {
  const page = launch({[routeKey]: route('Legacy draft')});
  const editor = await page.openRoute();
  editor.change('Saved here');
  await page.flush();
  assert.equal(page.values.get(routeKey), route('Legacy draft'));
  assert.equal(JSON.parse(JSON.parse(page.values.get(page.isolated(routeKey))).value).title, 'Saved here');
  page.values.set(routeKey, route('Old tab'));
  page.storageEvent(routeKey);
  editor.change('Unsaved here');
  await page.flush();
  assert.match(editor.status(), /older page changed/i);
  assert.equal(page.values.get(routeKey), route('Old tab'));
  const reopened = await page.openRoute();
  await reopened.export();
  assert.equal(JSON.parse(page.downloads.at(-1)).title, 'Unsaved here');
});

test('favorite and visit changes preserve unreadable data and old-tab revisions', async () => {
  const page = launch({[favoritesKey]: '["QM-02",4]'});
  const voyage = page.openVoyage();
  page.values.set(visitedKey, '["QM-03"]');
  voyage.visit(stars[0]);
  voyage.toggleFavorite(stars[0]);
  await page.flush();
  assert.equal(page.values.get(favoritesKey), '["QM-02",4]');
  assert.equal(page.values.get(visitedKey), '["QM-03"]');
  assert.match(page.voyageStatus(), /Visit history changed elsewhere/);
  assert.match(page.voyageStatus(), /Favorites could not be saved/);
  assert.equal(voyage.isFavorite(stars[0]), true);
});

test('favorites preserve legacy data and detect a later old-tab change', async () => {
  const page = launch({[favoritesKey]: '["older-catalogue-id"]'});
  const voyage = page.openVoyage();
  voyage.toggleFavorite(stars[0]);
  await page.flush();
  assert.equal(page.values.get(favoritesKey), '["older-catalogue-id"]');
  assert.equal(JSON.parse(page.values.get(page.isolated(favoritesKey))).value, '["older-catalogue-id","QM-02"]');
  page.values.set(favoritesKey, '["QM-03"]');
  page.storageEvent(favoritesKey);
  assert.match(page.voyageStatus(), /Favorites changed elsewhere/);
  assert.equal(voyage.isFavorite(stars[0]), true);
});

test('route and favorites never write without Web Locks', async () => {
  const page = launch({[routeKey]: route('Old'), [favoritesKey]: '[]'}, {locksEnabled: false});
  const editor = await page.openRoute();
  editor.change('Unsaved');
  const voyage = page.openVoyage();
  voyage.toggleFavorite(stars[0]);
  await page.flush();
  assert.equal(page.values.get(routeKey), route('Old'));
  assert.equal(page.values.has(page.isolated(routeKey)), false);
  assert.equal(page.values.has(page.isolated(favoritesKey)), false);
  assert.match(editor.status(), /cannot save/i);
  assert.match(page.voyageStatus(), /could not be saved/i);
});

test('two route tabs cannot overwrite each other when edits race', async () => {
  let queue = Promise.resolve();
  const shared = {values: new Map([[routeKey, route('Initial')]]), locks: {
    request: (_name, _options, callback) => { const result = queue.then(callback); queue = result.catch(() => {}); return result; }
  }};
  const a = launch({}, {shared}), b = launch({}, {shared});
  const first = await a.openRoute(), second = await b.openRoute();
  first.change('From A'); second.change('From B');
  await a.flush(); await b.flush();
  assert.equal(JSON.parse(JSON.parse(shared.values.get(a.isolated(routeKey))).value).title, 'From A');
  assert.match(second.status(), /changed elsewhere/);
  await second.export();
  assert.equal(JSON.parse(b.downloads.at(-1)).title, 'From B');
});

test('reopening after an old tab edited the legacy route does not erase either copy', async () => {
  const page = launch({[routeKey]: route('Original')});
  const first = await page.openRoute();
  first.change('New-version draft');
  await page.flush();
  page.values.set(routeKey, route('Late old-tab draft'));
  const oldVersion = page.values.get(page.isolated(routeKey));
  const reopened = launch(Object.fromEntries(page.values));
  const editor = await reopened.openRoute();
  assert.match(editor.status(), /older page changed/i);
  editor.change('Unsaved replacement');
  await reopened.flush();
  assert.equal(reopened.values.get(routeKey), route('Late old-tab draft'));
  assert.equal(reopened.values.get(reopened.isolated(routeKey)), oldVersion);
});

test('manuscript conflicts protect disk from stale writes and preserve unsaved text on remount', async () => {
  const page = launch({[draftKey]: 'Initial draft'});
  const editor = page.openManuscript();
  editor.change('Saved first');
  await page.flush();
  assert.equal(page.values.get(draftKey), 'Initial draft');
  assert.equal(JSON.parse(page.values.get(page.isolated(draftKey))).value, 'Saved first');
  page.values.set(draftKey, 'Other tab');
  page.storageEvent(draftKey);
  assert.match(editor.status(), /older page changed/i);
  editor.change('');
  await page.flush();
  assert.equal(page.values.get(draftKey), 'Other tab');
  const reopened = page.openManuscript();
  assert.equal(reopened.field.value, '');
  assert.match(reopened.status(), /older page changed/i);
});

test('a manuscript can retry a failed write against the same revision', async () => {
  const page = launch({[draftKey]: 'Saved draft'});
  const editor = page.openManuscript();
  page.writeErrors.add(page.isolated(draftKey));
  editor.change('Unsaved prose');
  await page.flush();
  assert.match(editor.status(), /saving is unavailable/i);
  page.writeErrors.delete(page.isolated(draftKey));
  const reopened = page.openManuscript();
  assert.equal(reopened.field.value, 'Unsaved prose');
  reopened.change('Saved on retry');
  await page.flush();
  assert.equal(page.values.get(draftKey), 'Saved draft');
  assert.equal(JSON.parse(page.values.get(page.isolated(draftKey))).value, 'Saved on retry');
  assert.match(reopened.status(), /stays in this browser/);
});
