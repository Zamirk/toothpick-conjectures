// Run David Applegate's original OEIS A194270 generator from a local page copy.
// curl -fsSL https://oeis.org/A139250/a139250.anim.html -o applegate.html
// node check-applegate.cjs applegate.html 514 > applegate.csv
// Only the audited, hash-pinned calculation is evaluated. No UI, external scripts or network.
const fs = require('node:fs'), crypto = require('node:crypto'), vm = require('node:vm');
const lines = fs.readFileSync(process.argv[2] || 'applegate.html','utf8').replace(/\r/g,'').split('\n');
const code = lines.slice(11,541).concat(lines.slice(1610,1707)).join('\n') + '\n';
const digest = crypto.createHash('sha256').update(code).digest('hex');
if (digest !== 'cb1585dc6aec6257b7a4e38bde38998872434f209f002bf1b5a60fded72bfd2d') throw Error('Source changed. Inspect before re-running.');
const ctx = vm.createContext({});
vm.runInContext(code, ctx);
const model = new ctx.A194270();
let total = 0, added = 0;
const maxStage = Number(process.argv[3] || 514);
console.log('stage,increment,total\n0,0,0');
model.iterate(maxStage, ctx.TileType.NORMAL, {}, () => { added++; }, (_, i) => {
    total += added;
    console.log([i+1,added,total].join(','));
    added = 0;
});
