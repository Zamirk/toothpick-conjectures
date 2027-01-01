"""Compare every edge and birth stage with David Applegate's A194270 generator.
Run with python3 -B compare.py /path/to/applegate.html (Node.js required).
Use the OEIS animation at https://oeis.org/A139250/a139250.anim.html
"""
from pathlib import Path
import json
import subprocess
import sys
from audit import Run

# The algorithm and coordinate descriptions are in the pinned OEIS code.
# Use the exact slice and digest audited for check-applegate.cjs.
script = r"""
const fs = require('node:fs'), crypto = require('node:crypto'), vm = require('node:vm');
const lines = fs.readFileSync(process.argv[1],'utf8').replace(/\r/g,'').split('\n');
const code = lines.slice(11,541).concat(lines.slice(1610,1707)).join('\n') + '\n';
const digest = crypto.createHash('sha256').update(code).digest('hex');
if (digest !== 'cb1585dc6aec6257b7a4e38bde38998872434f209f002bf1b5a60fded72bfd2d') throw Error('Source changed');
const ctx = vm.createContext({});
vm.runInContext(code, ctx);
const model = new ctx.A194270();
let n = 1;
const out = [];
model.iterate(56,ctx.TileType.NORMAL,{},(_,p) => {
  const tips = model.get_neighbors(p,ctx.TileType.NORMAL);
  out.push([n,...tips.map(([x,y])=>[(p.x+x+1)/2,(p.y+y+1)/2])]);
}, (_,i) => { n=i+2; });
console.log(JSON.stringify(out));
"""
page = sys.argv[1] if len(sys.argv)>1 else Path('applegate.html')
rows = json.loads(subprocess.check_output(['node','-e',script,str(page)]))
old = {}
for n,p,q in rows:
    edge = frozenset([complex(*p),complex(*q)])
    assert edge not in old
    old[edge] = n
new = Run().run(56).edges
assert old == new
print(len(old), 'edges agree on both endpoints and birth stage through 56')
