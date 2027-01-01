/* The diagonal and the plus sign grow independently. Every highlighted edge
   comes from one of those histories. The translations below are in Power §3. */
'use strict';
const ProofModel = (() => {
  const {grow, key} = typeof module === 'undefined' ? Growth : require('./growth.js');
  const powers = [8, 16, 32];
  const limit = Math.max(...powers) + 2;
  const single = grow('full', limit);
  const plus = grow('plus', limit);
  const history = (frames, t) => frames.slice(1, t + 1).flatMap(f => f.edges);
  const regions = [
    {age: -1, shift: [1, 1],
     inside: ([x,y]) => x + 2*y >= 3 && 2*x + y >= 3,
     interior: ([x,y]) => x + 2*y >= 5 && 2*x + y >= 5},
    {age: 1, shift: [-1, 2],
     inside: ([x,y]) => x + 2*y <= 4 && 2*x + y >= -1 && x - y >= 2,
     interior: ([x,y]) => x + 2*y <= 2 && 2*x + y >= 1 && x - y >= 4}
  ];
  const quarter = ([x,y]) => x >= y && x + y >= 1;
  function compare(t) {
    if (!Number.isInteger(t) || t < 2 || t >= limit) throw RangeError('Round outside the comparison');
    const edges = history(single, t);
    const matches = regions.map(({age, shift, inside, interior}) => {
      const [dx,dy] = shift;
      const move = ([x,y]) => [x+dx,y+dy];
      const source = history(plus, t + age);
      const piece = source.filter(e => e.every(p => inside(move(p))));
      const target = edges.filter(e => e.every(inside));
      const ids = new Set(target.map(key));
      const translated = new Set(piece.map(e => key(e.map(move))));
      if (ids.size !== translated.size || [...ids].some(k => !translated.has(k))) {
        throw Error('The translated edges disagree in round ' + t);
      }
      // Tip transfer applies in the strict interior. Check the incoming
      // direction as well as the location, with the zigzag handled separately.
      const keep = ([p]) => quarter(p) && interior(p);
      const original = single[t].tips.filter(keep);
      const moved = plus[t+age].tips.map(([p,d]) => [move(p),d]).filter(keep);
      const arrivals = new Set(moved.map(String));
      if (arrivals.size !== original.length || original.some(tip => !arrivals.has(String(tip)))) {
        throw Error('The interior tips disagree in round ' + t);
      }
      return {round:t+age, shift, source, piece, target, tips:original.map(([p])=>p)};
    });
    const overlap = matches[0].target.filter(e => e.every(regions[1].inside));
    return {t, edges, matches, overlap};
  }

  function example(d) {
    if (!powers.includes(d)) throw RangeError('Choose a power shown in the walkthrough');
    const t = d + 1;
    const tips = single[t].tips.map(([p]) => p);
    const east = tips.filter(quarter).sort((a,b) => b[1]-a[1] || b[0]-a[0]);
    const arms = single[t+1].edges;
    return {...compare(t), d, tips, east, arms};
  }
  return {powers, compare, example};
})();
if (typeof module !== 'undefined') module.exports = ProofModel;
