const {test} = require('node:test');
const assert = require('node:assert/strict');
const vm = require('node:vm');
const fs = require('node:fs');
const key = 'atlas-manuscript-v1:QM-02.1:explore';
const v2 = 'atlas-atomic-v2:' + key;
const store = () => {
  const values = new Map(); let queue = Promise.resolve();
  const locks = {request(_name, _opts, fn) { const result = queue.then(fn); queue = result.catch(() => {}); return result; }};
  const localStorage = {getItem(k) { return values.get(k) ?? null; }, setItem(k,v) { values.set(k,v); }};
  return {values, locks, localStorage};
};
class Element extends EventTarget {
  constructor() { super(); this.dataset = {}; this.children = []; this.value = ''; this.textContent = ''; }
  setAttribute() {} append(...x) { this.children.push(...x); }
}
function page(shared, locks = shared.locks) {
  const listeners = []; const fields = [];
  const context = vm.createContext({window: {}, navigator: {locks}, localStorage: shared.localStorage,
    addEventListener(type, fn) {if(type==='storage') listeners.push(fn);},
    document: {createElement: () => new Element(), querySelectorAll: () => fields}});
  vm.runInContext(fs.readFileSync('site/js/atomic-storage.js','utf8'),context);
  vm.runInContext(fs.readFileSync('site/js/manuscript.js','utf8').replace('return {mount};','return {mount, draft};'),context);
  const box = vm.runInContext('Manuscript',context).draft('explore',{proposition:'QM-02.1'},(_, en)=>en);
  const field=box.children[1], status=box.children[2]; fields.push(field);
  return {field,status, change(value) {field.value=value;field.dispatchEvent(new Event('input'));}, event(key) {listeners.forEach(fn=>fn({key}));}};
}
const settle = () => new Promise(resolve=>setImmediate(resolve));
test('simultaneous tabs preserve one saved and one recoverable draft', async () => {
  const shared=store(); shared.values.set(key,'legacy');
  const a=page(shared), b=page(shared); a.change('A'); b.change('B'); await settle();
  assert.equal(shared.values.get(key),'legacy');
  assert.equal(JSON.parse(shared.values.get(v2)).value,'A');
  assert.equal(b.field.value,'B'); assert.match(b.status.textContent,/changed elsewhere/);
});
test('legacy edits are preserved and stop new writes', async () => {
  const shared=store();shared.values.set(key,'legacy');const a=page(shared);a.change('new');await settle();
  shared.values.set(key,'old-tab-edit');a.event(key);a.change('draft');await settle();
  assert.equal(shared.values.get(key),'old-tab-edit');assert.equal(JSON.parse(shared.values.get(v2)).value,'new');
  assert.equal(a.field.value,'draft');assert.match(a.status.textContent,/older page changed/);
});
test('without locks the legacy value is readable but edits remain unsaved', async () => {
  const shared=store();shared.values.set(key,'legacy');const a=page(shared,null);a.change('draft');await settle();
  assert.equal(shared.values.get(key),'legacy');assert.equal(shared.values.has(v2),false);
  assert.equal(a.field.value,'draft');assert.match(a.status.textContent,/Safe saving is unavailable/);
});
test('rapid input is serialized without losing the latest value', async () => {
  const shared=store();const a=page(shared);a.change('first');a.change('latest');await settle();await settle();
  assert.equal(JSON.parse(shared.values.get(v2)).value,'latest');
});
