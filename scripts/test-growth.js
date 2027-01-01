/* Compare every simulated edge, its birth round and the next tips against
   an independent implementation. The model runs without reading any tables. */
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {spawnSync} = require('node:child_process');
const G = require('../explorer/growth.js');
const N = 130;
const data = G.model(N);
const applegate = fs.readFileSync('checks/applegate.csv','utf8').trim().split(/\r?\n/).slice(1);
const series = {
  F:data.full, W:data.wide, N:data.narrow, P:G.grow('plus',10)
};
const reference = spawnSync('python3',['-B','-c',`
import json
from itertools import islice
from check_charts import process
for kind,limit in [('F',130),('W',130),('N',132),('P',10)]:
    for n,(tips,edges,*_) in enumerate(islice(process(kind),limit),1):
        print(json.dumps([kind,n,list(edges),list(tips.items())]))
`],{cwd:'checks',encoding:'utf8',maxBuffer:16*1024*1024});
assert.equal(reference.status,0,reference.stderr);
const lines=reference.stdout.trim().split('\n');
assert.equal(lines.length,Object.values(series).reduce((s,a)=>s+a.length-1,0));
for(const line of lines){
  const [kind,n,edges,tips]=JSON.parse(line);
  const a=series[kind][n], where=kind+' at '+n;
  assert.equal(edges.length,a.edges.length,where);
  assert.deepEqual(new Set(a.edges.map(G.key)),new Set(edges.map(G.key)),where);
  assert.deepEqual(new Set(a.tips.map(String)),new Set(tips.map(String)),where);
}
for (const [n,f] of data.full.entries()) {
  assert.deepEqual(applegate[n].split(',').map(Number),[n,f.edges.length,f.total]);
  const m = G.mosaic(data,n);
  if(n<3) { assert.equal(m,null); continue }
  assert.equal(m.sum-16,f.edges.length);
  if(n===3) {
    assert.deepEqual(m.values,[2,4,4]);
    assert.equal(m.copies.size,0);
    continue;
  }
  const copies = [...m.copies.values()];
  assert.equal(copies.length,f.edges.length);
  assert.equal(copies.filter(ids=>ids.length===2).length,16);
  assert(copies.every(ids=>ids.length===1 || (ids.length===2 && ids[0]===0 && ids[1]!==0)));
  for (const [i,v] of m.values.entries()) {
    assert.equal(copies.filter(ids=>ids.includes(i)).length,(i?2:4)*v);
  }
  if ([10,18,34,66,130].includes(n)) {
    assert.equal(f.edges.length,32);
    assert.equal(data.full[n-1].tips.length,16);
    assert(data.full[n-1].tips.every(([,d]) => d%2===1));
  }
}
// The dots in picture n belong to round n-1. Round 18 leaves a different set.
assert.equal(data.full[17].tips.length,16);
assert.equal(data.full[18].tips.length,24);
assert.equal(data.full[19].edges.length,48);
assert.equal(data.full[56].edges.length,392);
assert.equal(data.full[56].total,7757);
console.log('Simulator matches the Python edge and tip sets for all displayed rounds.');
console.log('All 127 wedge placements, the round 3 base case and the recorded increments agree.');
