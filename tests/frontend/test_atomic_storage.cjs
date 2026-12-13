const {test} = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const vm = require('node:vm');
const source = readFileSync('site/js/atomic-storage.js', 'utf8');
function setup(locks) {
  const values = new Map();
  const context = {window: {}, navigator: {locks}, localStorage: {
    getItem: key => values.get(key) ?? null,
    setItem: (key, value) => values.set(key, value),
    removeItem: key => values.delete(key)
  }};
  vm.runInNewContext(source, context);
  return {api: context.window.AtlasAtomicStorage, values};
}
function serialLocks() {
  let queue = Promise.resolve();
  return {request: (_name, _opts, callback) => {
    const result = queue.then(callback);
    queue = result.catch(() => {});
    return result;
  }};
}
test('simultaneous stale writers cannot both commit', async () => {
  const {api, values} = setup(serialLocks());
  values.set('key', 'legacy');
  const a = api.read('key'), b = api.read('key');
  const results = await Promise.all([api.write('key', a, 'first'), api.write('key', b, 'second')]);
  assert.deepEqual(results.map(x => x.status), ['saved', 'changed']);
  assert.equal(api.read('key').value, 'first');
  assert.equal(values.get('key'), 'legacy');
});
test('old tab edits after migration remain intact and block further writes after reload', async () => {
  const {api, values} = setup(serialLocks());
  values.set('key', 'old');
  assert.equal((await api.write('key', api.read('key'), 'new')).status, 'saved');
  values.set('key', 'old tab edit');
  const reloaded = api.read('key');
  assert.equal(reloaded.legacyChanged, true);
  assert.equal(reloaded.value, 'new');
  assert.equal((await api.write('key', reloaded, 'newer')).status, 'legacy-changed');
  assert.equal(values.get('key'), 'old tab edit');
});
test('old tab edits before migration block migration', async () => {
  const {api, values} = setup(serialLocks());
  values.set('key', 'old');
  const initial = api.read('key');
  values.set('key', 'later');
  assert.equal((await api.write('key', initial, 'draft')).status, 'legacy-changed');
  assert.equal(values.has(api.keyFor('key')), false);
});
test('without Web Locks never writes', async () => {
  const {api, values} = setup(undefined);
  assert.equal((await api.write('key', api.read('key'), 'draft')).status, 'unavailable');
  assert.equal(values.size, 0);
});
test('clearing remains distinct from a missing isolated record', async () => {
  const {api, values} = setup(serialLocks());
  values.set('key', 'old');
  assert.equal((await api.write('key', api.read('key'), '')).status, 'saved');
  assert.equal(api.read('key').value, '');
  assert.equal(values.get('key'), 'old');
});
test('malformed isolated data fails closed', async () => {
  const {api, values} = setup(serialLocks());
  values.set(api.keyFor('key'), 'broken');
  const state = api.read('key');
  assert.equal(state.error, 'unavailable');
  assert.equal((await api.write('key', state, 'draft')).status, 'unavailable');
  assert.equal(values.get(api.keyFor('key')), 'broken');
});
