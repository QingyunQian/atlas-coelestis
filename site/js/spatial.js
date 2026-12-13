// A snapshot of the chart in layout units. No viewport, input device or DOM.
const AtlasSpatial = (() => {
  function create({stars, graph, select, focus, open}) {
    const nodes = stars.map(({id,x,y,z,dir,status}) => ({id,x,y,z:z ?? 0,dir,status}));
    const edges = [], seen = new Set();
    for (const star of stars) {
      // Atlas.graph stores each relation at both ends. Keep its catalogue direction.
      for (const {edge} of graph.neighbours.get(star.id)) {
        const {from,to,type} = edge;
        if (from !== star.id) continue;
        const key = JSON.stringify([from,to,type]);
        if (seen.has(key)) continue;
        seen.add(key);
        edges.push({from,to,type});
      }
    }

    const index = new Map();
    function add(key, record) {
      if (typeof key === 'string' && key) index.set(key,index.has(key) ? null : record);
    }
    for (const star of stars) {
      add(star.id,{theoryId:star.id,propositionId:null,lean:null});
      for (const prop of star.propositions || []) {
        if (prop.retired) continue;
        const record = {theoryId:star.id,propositionId:prop.id,lean:prop.lean ?? null};
        add(prop.id,record);
        // Preserve Unicode and root declarations. Source names identify files or modules.
        add(prop.lean,record);
      }
    }
    function resolve(key) {
      const record = index.get(key);
      return record ? {...record} : null;
    }
    const callbacks = new Map(Object.entries({select,focus,open}));
    function dispatch(action,key) {
      const callback = callbacks.get(action), record = resolve(key);
      if (!record || typeof callback !== 'function') return false;
      callback(record);
      return true;
    }
    return {nodes,edges,resolve,dispatch};
  }
  return {create};
})();
