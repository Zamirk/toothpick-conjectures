// Check the examples against the coordinate classification in Power §4.
'use strict';
const assert = require('node:assert/strict');
const {edge, key} = require('../explorer/growth.js');
const {powers, compare, example} = require('../explorer/proof-model.js');
const ids = edges => new Set(edges.map(key));
const boundary = i => [i,1-Math.floor((i-1)/2)];
for (let t = 2; t <= Math.max(...powers)+1; t++) {
  const {overlap, matches} = compare(t);
  const seam = [];
  for (let x=3; x<t; x++) seam.push(edge(boundary(x),boundary(x+1)));
  assert.deepEqual(ids(overlap), ids(seam));
  for (const [i,match] of matches.entries()) {
    const [dx,dy] = i ? [-1,2] : [1,1];
    assert.equal(match.round,t+(i ? 1 : -1));
    assert.deepEqual(ids(match.piece.map(e=>e.map(([x,y])=>[x+dx,y+dy]))),ids(match.target));
  }
}
for (const d of powers) {
  const {east,tips,edges,arms,matches} = example(d);
  const m = d / 2;
  const pairs = [
    [[d+1,m+1], [d,m]], [[d+1,1-m], [d,2-m]],
    [[d,-m], [d-1,1-m]], [[d-2,-m], [d-1,1-m]]
  ];
  assert.deepEqual(east, pairs.map(([tip])=>tip));
  assert.deepEqual(matches[0].tips, [east[0]]);
  assert.deepEqual(new Set(matches[1].tips.map(String)), new Set(east.slice(2).map(String)));
  const sources = new Set(), branches = new Set();
  for (const f of [(x,y)=>[x,y],(x,y)=>[y,x],(x,y)=>[1-x,1-y],(x,y)=>[1-y,1-x]]) {
    for (const [tip,parent] of pairs) {
      const p = f(...tip), [x,y] = p, q = f(...parent);
      sources.add(String(p));
      assert.deepEqual(edges.filter(e=>e.some(r=>String(r)===String(p))), [edge(p,q)]);
      branches.add(key(edge(p,[2*x-q[0],y])));
      branches.add(key(edge(p,[x,2*y-q[1]])));
    }
  }
  assert.equal(tips.length,16);
  assert.deepEqual(new Set(tips.map(String)),sources);
  assert.equal(arms.length,32);
  assert.deepEqual(ids(arms),branches);
}
console.log('Checked both translations, the shared zigzag, the 16 tip-parent pairs and all 32 branches.');
