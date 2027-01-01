/* Integer lattice model. The same code drives the simulator and the SVG figures.
   The three growth processes know nothing about the target counts. */
const Growth = (() => {
  const directions = [[1,0],[1,1],[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1]];
  function edge(p, q) {
    return p[0] < q[0] || (p[0] === q[0] && p[1] < q[1]) ? [p,q] : [q,p];
  }
  const key = ([p,q]) => p + '/' + q;
  function opposite([[x,y],[u,v]]) {
    return x === u || y === v ? null : key(edge([x,v], [u,y]));
  }
  function eligible(kind, [x,y]) {
    if (kind === 'wide') return x >= 2 * Math.abs(y);
    if (kind === 'narrow') return x <= 2*y && y <= 2*x;
    return true;
  }
  function grow(kind, limit) {
    if (!['full','wide','narrow','plus'].includes(kind)) throw Error('Unknown seed');
    const frames = [{edges: [], tips: [], total: 0}];
    const origin = [0,0];
    const starts = kind === 'plus' ? [0,2,4,6] : [kind === 'wide' ? 0 : 1];
    let tips = starts.map(d => [directions[d],d]);
    let edges = tips.map(([p]) => edge(origin,p));
    if (kind === 'full') tips.push([origin,5]);
    const old = new Set(edges.map(key));
    const seen = new Set(edges.flat().map(String));
    for (let n = 1; n <= limit; n++) {
      frames.push({edges, tips, total: old.size});
      if (n === limit) break;
      // Build the entire batch before testing simultaneous crossings.
      const free = new Map();
      for (const [p,d] of tips) {
        for (const turn of [-1,1]) {
          const dir = (d + turn + 8) % 8;
          const [dx,dy] = directions[dir];
          const q = [p[0]+dx, p[1]+dy];
          const e = edge(p,q), id = key(e), cross = opposite(e);
          if (!old.has(id) && !old.has(cross)) free.set(id, {e, cross, q, dir});
        }
      }
      edges = [];
      const arrivals = new Map();
      for (const [id,{e,cross,q,dir}] of free) {
        if (free.has(cross)) continue;
        old.add(id);
        edges.push(e);
        // Reverse proposals join existing vertices. Only a new, singly
        // reached vertex can become a tip in the following round.
        const end = String(q);
        if (!seen.has(end)) arrivals.set(end, arrivals.has(end) ? null : [q,dir]);
      }
      tips = [];
      for (const [end,tip] of arrivals) {
        seen.add(end);
        if (tip && eligible(kind,tip[0])) tips.push(tip);
      }
    }
    return frames;
  }
  function model(limit) {
    return { full: grow('full',limit), wide: grow('wide',limit),
             narrow: grow('narrow',limit+2) };
  }
  const sym = [(x,y) => [x,y], (x,y) => [y,x],
               (x,y) => [1-x,1-y], (x,y) => [1-y,1-x]];

  // Place *new edges* only. The histories behind these eight pieces differ.
  function mosaic({wide,narrow,full}, n) {
    if (n < 3) return null;
    const pieces = [wide[n-1].edges, narrow[n].edges, narrow[n+2].edges];
    const values = pieces.map(part => part.length);
    const sum = 4*values[0] + 2*values[1] + 2*values[2];
    const copies = new Map();
    if (n === 3) return {values,sum,copies}; // separate base case
    function add(group, transform) {
      for (const [p,q] of pieces[group]) {
        const id = key(edge(transform(...p),transform(...q)));
        if (!copies.has(id)) copies.set(id,[]);
        copies.get(id).push(group);
      }
    }
    for (const f of sym) add(0, (x,y) => f(x+1,y+1));
    for (const i of [0,2]) add(1,sym[i]);
    for (const i of [0,1]) add(2,(x,y) => sym[i](x-2,3-y));
    if (copies.size !== full[n].edges.length || full[n].edges.some(e => !copies.has(key(e)))) {
      throw Error('Growth and wedge placement disagree at round ' + n);
    }
    return {values,sum,copies};
  }
  return {grow,model,mosaic,edge,key,opposite};
})();
if (typeof module !== 'undefined') module.exports = Growth;
