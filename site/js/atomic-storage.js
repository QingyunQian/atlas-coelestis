// Old versions write the legacy key without locks. New versions never write it:
// keep a legacy baseline inside the isolated value and fail closed on changes.
window.AtlasAtomicStorage = (() => {
  const keyFor = key => 'atlas-atomic-v2:' + key;
  function read(key) {
    try {
      const legacyNow = localStorage.getItem(key);
      const version = localStorage.getItem(keyFor(key));
      if (version === null) return {value: legacyNow, version: null, legacy: legacyNow, legacyChanged: false};
      const record = JSON.parse(version);
      if (!record || typeof record !== 'object' || Array.isArray(record) || record.format !== 1 ||
          Object.keys(record).some(field => !['format', 'value', 'legacy'].includes(field)) ||
          typeof record.value !== 'string' || !(record.legacy === null || typeof record.legacy === 'string')) {
        return {error: 'unavailable'};
      }
      return {value: record.value, version, legacy: record.legacy, legacyChanged: legacyNow !== record.legacy};
    } catch (_) { return {error: 'unavailable'}; }
  }
  async function write(key, state, next) {
    if (!navigator.locks || typeof navigator.locks.request !== 'function' ||
        !state || state.error || typeof next !== 'string') return {status: 'unavailable'};
    try {
      return await navigator.locks.request('atlas-storage:' + keyFor(key), {mode: 'exclusive'}, () => {
        if (localStorage.getItem(keyFor(key)) !== state.version) return {status: 'changed'};
        if (localStorage.getItem(key) !== state.legacy) return {status: 'legacy-changed'};
        const version = JSON.stringify({format: 1, value: next, legacy: state.legacy});
        localStorage.setItem(keyFor(key), version);
        return {status: 'saved', state: {value: next, version, legacy: state.legacy, legacyChanged: false}};
      });
    } catch (_) { return {status: 'unavailable'}; }
  }
  return {keyFor, read, write};
})();
