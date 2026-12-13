const {test} = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {webcrypto} = require('node:crypto');
const vm = require('node:vm');
const core = readFileSync('site/js/atomic-storage.js', 'utf8');
const source = readFileSync('site/js/library.js', 'utf8');
const key = 'atlas-observationes-v1';
const star = {id:'QM-01', name:'First', dir:1};
function environment(withLocks = true) {
  const values = new Map();
  let queue = Promise.resolve();
  const locks = withLocks ? {request(_key, _options, action) {
    const result = queue.then(action); queue = result.catch(() => {}); return result;
  }} : undefined;
  const storage = {
    getItem(k) { return values.get(k) ?? null; },
    setItem(k,v) { values.set(k,v); },
    removeItem(k) { values.delete(k); }
  };
  function page() {
    const fields = Object.fromEntries(['title','text','refs','type'].map(k => [k,{value:'',setCustomValidity(){}}]));
    const form = {elements:fields,reportValidity:()=>true};
    const nodes = new Map([['[data-journal-editor]',form]]);
    const dialog = new EventTarget();
    Object.assign(dialog, {dataset:{},setAttribute(){},showModal(){this.open=true;},querySelector(selector){
      if (selector === '[data-index]') return null;
      if (!nodes.has(selector)) nodes.set(selector,{focus(){},querySelector:this.querySelector});
      return nodes.get(selector);
    }});
    const listeners = new Map();
    const window = {addEventListener(type, fn) { listeners.set(type, fn); }};
    const context = vm.createContext({window,navigator:{locks},localStorage:storage,Event,crypto:webcrypto,
      Atlas:{escape:v=>String(v??''),download(){}},
      document:{createElement:tag=>tag==='dialog'?dialog:{},body:{append(){}}}});
    vm.runInContext(core,context); vm.runInContext(source,context);
    const lib=context.window.Library;
    lib.init({stars:[star],dirs:[{n:1}],byId:new Map([[star.id,star]]),selected:()=>star,tr:(_,en)=>en,voyage:{isFavorite:()=>false}});
    lib.open('notes');
    return {storageEvent(key) { listeners.get('storage')?.({key}); }, async submit(text) { fields.text.value=text; fields.type.value='question'; await form.onsubmit({preventDefault(){}}); return dialog.querySelector('[data-entry-status]').textContent; }};
  }
  return {values,page};
}
test('two new journal tabs cannot overwrite each other concurrently', async () => {
  const env=environment(), a=env.page(), b=env.page();
  const statuses=await Promise.all([a.submit('first'), b.submit('second')]);
  assert.deepEqual(statuses.sort(), ['Entry kept on this page.', 'Entry saved.'].sort());
  const saved=JSON.parse(JSON.parse(env.values.get('atlas-atomic-v2:'+key)).value);
  assert.equal(saved.entries.length,1);
});
test('old tab changes after migration are retained and prevent new journal write after reload', async () => {
  const env=environment(); env.values.set(key,JSON.stringify({notes:[],trail:[]}));
  assert.equal(await env.page().submit('new'),'Entry saved.');
  const oldEdit=JSON.stringify({notes:[['QM-01',{text:'old edit',question:false}]],trail:[]});
  env.values.set(key,oldEdit);
  assert.equal(await env.page().submit('uncommitted'),'Entry kept on this page.');
  assert.equal(env.values.get(key),oldEdit);
  const saved=JSON.parse(JSON.parse(env.values.get('atlas-atomic-v2:'+key)).value);
  assert.equal(saved.entries[0].text,'new');
});
test('journal edits stay unsaved when Web Locks are unavailable', async () => {
  const env=environment(false), a=env.page();
  assert.equal(await a.submit('draft'),'Entry kept on this page.');
  assert.equal(env.values.size,0);
});

test('open new page protects an old-tab edit signaled by a storage event', async () => {
  const env=environment(); env.values.set(key,JSON.stringify({notes:[],trail:[]}));
  const a=env.page(); assert.equal(await a.submit('new'),'Entry saved.');
  const oldEdit=JSON.stringify({notes:[['QM-01',{text:'legacy',question:false}]],trail:[]});
  env.values.set(key,oldEdit); a.storageEvent(key);
  assert.equal(await a.submit('unsaved'),'Entry kept on this page.');
  assert.equal(env.values.get(key),oldEdit);
  const saved=JSON.parse(JSON.parse(env.values.get('atlas-atomic-v2:'+key)).value);
  assert.equal(saved.entries.length,1);
});
