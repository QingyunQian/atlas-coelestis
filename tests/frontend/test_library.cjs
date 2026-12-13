// Exercise the journal's public API and dialog handlers without a browser dependency.
const assert = require('node:assert/strict');
const {webcrypto} = require('node:crypto');
const {readFileSync} = require('node:fs');
const path = require('node:path');
const {test} = require('node:test');
const vm = require('node:vm');

const source = readFileSync(path.join(__dirname,'../../site/js/library.js'),'utf8');
const storageKey = 'atlas-observationes-v1';
const stars = [{id:'QM-01',name:'First theory',dir:1},{id:'QM-02',name:'Second theory',dir:1}];
const knownEntry = {
  id:'first',type:'question',title:'Saved entry',text:'Readable research',refs:['QM-01'],updatedAt:'2026-12-01'
};

function launch(initial, {readError = false, writeError = false} = {}) {
  let stored = initial, reads = 0, race;
  const writes = [], downloads = [];
  const field = () => ({setCustomValidity() {}, value:''});
  const elements = {title:field(), text:field(), refs:field(), type:field()};
  const form = {elements, reportValidity:()=>true};
  const dialog = new EventTarget();
  const nodes = new Map([['[data-journal-editor]',form]]);
  Object.assign(dialog,{
    dataset:{}, setAttribute() {}, showModal() { this.open = true; },
    querySelector(selector) {
      if (selector === '[data-index]') return null;
      if (!nodes.has(selector)) nodes.set(selector,{focus() {},querySelector:this.querySelector});
      return nodes.get(selector);
    }
  });
  const context = vm.createContext({
    window:{}, Event, crypto:webcrypto,
    Atlas:{escape:value=>String(value ?? ''), download:(name,content)=>downloads.push({name,content})},
    localStorage:{
      getItem(key) {
        assert.equal(key,storageKey);
        if (readError) throw new Error('Storage could not be read');
        reads++;
        if (race?.at === reads) stored = race.value;
        return stored;
      },
      setItem(key,value) {
        assert.equal(key,storageKey);
        writes.push(value);
        if (writeError) throw new Error('Storage quota exceeded');
        stored = value;
      }
    },
    document:{createElement:tag=>tag==='dialog' ? dialog : {}, body:{append() {}}}
  });
  context.window.AtlasAtomicStorage = {
    read() {
      if (readError) return {error:'unavailable'};
      reads++;
      return {value:stored,version:stored,legacy:null,legacyChanged:false};
    },
    async write(_key,state,next) {
      if (race) { stored = race.value; race = null; }
      if (stored !== state.version) return {status:'changed'};
      writes.push(next);
      if (writeError) return {status:'unavailable'};
      stored = next;
      return {status:'saved',state:{value:next,version:next,legacy:null,legacyChanged:false}};
    }
  };
  vm.runInContext(source,context,{filename:'site/js/library.js'});
  const library = context.window.Library;
  library.init({
    stars, dirs:[{n:1}], byId:new Map(stars.map(star=>[star.id,star])),
    selected:()=>stars[0], tr:(_,en)=>en, voyage:{isFavorite:()=>false}
  });
  function click(dataset) {
    dialog.onclick({target:{closest:()=>({dataset, hasAttribute:()=>false})}});
  }
  return {
    library, dialog, writes, downloads, click,
    get stored() { return stored; },
    set stored(value) { stored = value; },
    changeBetweenReadAndSave(value) { race = {at:reads+2,value}; },
    async submit(text) {
      elements.text.value = text;
      elements.type.value = 'question';
      await form.onsubmit({preventDefault() {}});
      return dialog.querySelector('[data-entry-status]').textContent;
    },
    export(format) {
      click({export:format});
      return downloads.at(-1);
    },
    async import(backup) {
      dialog.querySelector('[data-journal-file]').onchange({
        target:{files:[{text:async ()=>JSON.stringify(backup)}]}
      });
      await new Promise(resolve=>setImmediate(resolve));
      return dialog.querySelector('[data-transfer-status]').textContent;
    }
  };
}

test('a journal written by the old annotation-only version remains writable', async () => {
  const legacy = {notes:[['QM-01',{text:'Earlier annotation',question:false}]],trail:['QM-01']};
  const page = launch(JSON.stringify(legacy));
  page.library.visit(stars[1]);
  await new Promise(resolve=>setImmediate(resolve));
  page.library.open('notes');
  assert.match(page.dialog.innerHTML,/data-journal-warning hidden/);
  assert.equal(await page.submit('New research entry'),'Entry saved.');
  assert.equal(page.writes.length,2);
  const saved = JSON.parse(page.stored);
  assert.deepEqual(saved.notes,legacy.notes);
  assert.deepEqual(saved.trail,['QM-01','QM-02']);
  assert.equal(saved.entries[0].text,'New research entry');
});

test('unknown entries protect the raw journal while readable entries and edits can be backed up', async () => {
  const raw = JSON.stringify({entries:[knownEntry,{...knownEntry,id:'new',type:'future-category'}]},null,2);
  const page = launch(raw);
  page.library.visit(stars[1]);
  page.library.open('notes');
  assert.match(page.dialog.innerHTML,/Some saved journal data could not be read/);
  assert.equal(page.library.journalView('QM-01',()=>{}).note.text,'Readable research');
  assert.equal(await page.submit('Temporary research'),'Entry kept on this page.');

  const imported = {...knownEntry,id:'imported',text:'From a backup'};
  assert.equal(await page.import({format:'atlas-observationes',version:1,annotations:[],entries:[imported]}),
    'Added 1 entry to this page.');
  assert.deepEqual(page.export('raw'),{name:'Atlas-Observationes-original.txt',content:raw});
  const backup = JSON.parse(page.export('json').content);
  assert.deepEqual(backup.entries.map(entry=>entry.text),['Readable research','Temporary research','From a backup']);
  assert.equal(page.stored,raw);
  assert.deepEqual(page.writes,[]);
});

test('malformed data, unknown versions and unknown visits remain intact', async t => {
  for (const [name,raw] of [
    ['malformed JSON','{"notes":['],
    ['empty string',''],
    ['unexpected root','null'],
    ['unknown version','{"version":2,"entries":[]}'],
    ['unknown annotation property','{"notes":[["QM-01",{"text":"Kept","labels":["new"]}]]}'],
    ['unknown catalogue visit','{"trail":["QM-01","QM-99"]}']
  ]) await t.test(name,()=>{
    const page = launch(raw);
    page.library.visit(stars[1]);
    page.library.open('notes');
    assert.match(page.dialog.innerHTML,/Download original data/);
    assert.match(page.dialog.innerHTML,/data-journal-warning>/);
    assert.equal(page.export('raw').content,raw);
    assert.equal(page.stored,raw);
    assert.deepEqual(page.writes,[]);
  });
});

test('a concurrent update between reading and writing preserves both copies', async () => {
  const page = launch(null);
  page.library.open('notes');
  const concurrent = JSON.stringify({entries:[knownEntry]});
  page.changeBetweenReadAndSave(concurrent);
  assert.equal(await page.submit('Kept from this tab'),'Entry kept on this page.');
  assert.match(page.dialog.querySelector('[data-journal-warning]').querySelector('output').textContent,/Another tab updated the journal/);
  assert.equal(page.stored,concurrent);
  assert.deepEqual(page.writes,[]);
  assert.equal(page.export('raw').content,concurrent);
  assert.equal(JSON.parse(page.export('json').content).entries[0].text,'Kept from this tab');
});

test('editing an entry updated by another tab saves both versions', async () => {
  const page = launch(JSON.stringify({entries:[knownEntry]}));
  page.library.open('notes');
  page.click({editEntry:knownEntry.id});
  page.stored = JSON.stringify({entries:[{...knownEntry,text:'Kept from another tab'}]});
  assert.equal(await page.submit('Kept from this tab'),'The original changed elsewhere. Saved a separate entry.');
  assert.deepEqual(JSON.parse(page.stored).entries.map(entry=>entry.text),['Kept from another tab','Kept from this tab']);
});

test('a stale annotation editor keeps the other tab’s changes in the browser', async () => {
  const page = launch(null);
  page.library.open('notes');
  page.click({journalTab:'annotations'});
  const concurrent = JSON.stringify({notes:[['QM-01',{text:'From another tab',question:false}]]});
  page.stored = concurrent;
  const textarea = page.dialog.querySelector('textarea');
  textarea.value = 'From this page';
  await textarea.oninput();
  assert.equal(page.dialog.querySelector('[data-annotation-status]').textContent,'Annotation changes are kept on this page.');
  assert.equal(page.stored,concurrent);
  assert.deepEqual(page.writes,[]);
  assert.equal(JSON.parse(page.export('json').content).annotations[0][1].text,'From this page');
});

test('storage errors leave changes available for backup without reporting a save', async t => {
  for (const error of ['readError','writeError']) await t.test(error,async ()=>{
    const raw = JSON.stringify({entries:[knownEntry]});
    const page = launch(raw,{[error]:true});
    page.library.open('notes');
    assert.equal(await page.submit('Available in backup'),'Entry kept on this page.');
    assert.match(page.dialog.querySelector('[data-journal-warning]').querySelector('output').textContent || page.dialog.innerHTML,/Browser storage is unavailable/);
    assert.equal(page.stored,raw);
    assert.equal(page.writes.length,error==='readError' ? 0 : 1);
    assert.ok(JSON.parse(page.export('json').content).entries.some(entry=>entry.text==='Available in backup'));
  });
});

test('rapid consecutive entries are queued and both reach the saved journal', async () => {
  const page = launch(null);
  page.library.open('notes');
  const first = page.submit('First');
  const second = page.submit('Second');
  await Promise.all([first, second]);
  assert.deepEqual(JSON.parse(page.stored).entries.map(entry => entry.text), ['First', 'Second']);
});
