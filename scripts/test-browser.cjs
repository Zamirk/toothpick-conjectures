// Optional local integration checks. Run after building the Pages directory.
'use strict';
const {chromium} = require('playwright-core');
const {pathToFileURL} = require('node:url');
const path = require('node:path');
const assert = require('node:assert/strict');

(async() => {
  const browser = await chromium.launch({channel:'chrome', args:['--disable-background-networking']});
  try {
    for (const [file,width,height] of [
      ['explorer/index.html',1280,920],
      [process.argv[2] || "dist/index.html",390,844],
      [process.argv[2] || "dist/index.html",320,720],
      [process.argv[2] || "dist/index.html",810,980]
    ]) {
      const p = await browser.newPage({viewport:{width,height}});
      const errors = [];
      p.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
      p.on('pageerror',e=>errors.push(String(e)));
      p.on('request',req=>{if(/^https?:/.test(req.url()))errors.push(req.url())});
      await p.route(/^https?:/,route=>route.abort());
      await p.goto(pathToFileURL(path.resolve(file)).href);
      const click = q => p.locator(q).click({timeout:4000});
      const read = q => p.locator(q).textContent();
      const round = async n=> {
        await p.locator('#slider').evaluate((el,n)=>{el.value=n;el.dispatchEvent(new Event('input'))},n);
        assert.equal(await read('#round'),String(n));
      };
      const fits = async () => {
        assert(await p.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
        assert(await p.evaluate(()=>[...document.querySelectorAll('button')].every(b=>b.scrollWidth<=b.clientWidth+1)));
      };
      assert.equal(await read('#added'),'32');
      assert.equal(await read('#tips'),'16');
      assert.equal(await read('#total'),'209');
      await fits();
      const note = await p.locator('header a[href$=".pdf"]').evaluate(el=>el.href);
      assert(require('node:fs').existsSync(require('node:url').fileURLToPath(note)));
      await click('#back');
      assert.equal(await read('#round'),'9');
      await p.keyboard.press('ArrowRight');
      assert.equal(await read('#round'),'10');
      await click('#next');
      assert.match(await read('#why'),/Another 32/);
      await round(18);
      assert.equal(await read('#middle'),'Tips from 17');
      assert.equal(await read('#tips'),'16');
      assert.equal(await read('#added'),'32');
      assert.match(await read('#why'),/24 fresh tips/);
      await click('#next');
      assert.equal(await read('#middle'),'Tips from 18');
      assert.equal(await read('#tips'),'24');
      assert.equal(await read('#added'),'48');
      await round(1);
      assert(await p.locator('#back').isDisabled());
      await click('#wedges');
      assert.match(await read('#why'),/Before the formula/);
      await round(3);
      assert.match(await read('#why'),/24/);
      await round(13);
      assert.equal(await read('#tips'),'90');
      assert.equal(await read('#added'),'74');
      await fits();
      const draw = ()=>p.locator('#figure').evaluate(el=>el.toDataURL().slice(-8000));
      const original=await draw();
      for(let i=0;i<4;i++){
        const b=p.locator('.layers button').nth(i);
        await b.click(); assert.equal(await b.getAttribute('aria-pressed'),'true');
        assert.notEqual(await draw(),original);
        await b.click(); assert.equal(await b.getAttribute('aria-pressed'),'false');
        assert.equal(await draw(),original);
      }
      await click('#in');assert.equal(await p.locator('#out').isDisabled(),false);
      await p.locator('#figure').scrollIntoViewIfNeeded();
      const r=await p.locator('#figure').boundingBox();
      const prior=await draw();
      await p.mouse.move(r.x+r.width/2,r.y+r.height/2);
      await p.mouse.down();await p.mouse.move(r.x+r.width/2+40,r.y+r.height/2+45);await p.mouse.up();
      assert.notEqual(await draw(),prior);await click('#fit');
      assert.equal(await draw(),original);
      await click('#discrepancy');
      assert.equal(await read('#added'),'392');
      assert.match(await read('#why'),/376/);
      await click('.jump button:last-child'); assert.equal(await read('#round'),'130');
      assert(await p.locator('#next').isDisabled());
      await click('#play');
      await p.locator('#round').filter({hasText: /^2$/}).waitFor({timeout:4000});
      await click('#play');
      assert.equal(await p.locator('#play').getAttribute('aria-label'),'Play rounds');
      await p.locator('#chart').scrollIntoViewIfNeeded();
      const rect=await p.locator('#chart').boundingBox();
      await p.mouse.click(rect.x+rect.width*33.5/130,rect.y+10);
      assert.equal(await read('#round'),'34');
      assert.equal(await read('#added'),'32');
      await fits();
      await click('summary');
      for(const n of [1,9,13]) {
        await click('[data-example="'+n+'"]');
        assert.equal(await read('#round'),String(n));
        assert.equal(await p.locator(n===13?'#wedges':'#growth').getAttribute('aria-pressed'),'true');
        await fits();
      }
      assert.equal(await p.locator('.layers canvas').count(),3);
      await click('header a[href="proof.html"]');
      await p.waitForURL('**/proof.html');
      if (width!==1280) await p.emulateMedia({reducedMotion:'reduce'});
      const move = async value => {
        await p.locator('#position').evaluate((el,n)=>{
          el.value=n;
          el.dispatchEvent(new Event('input'));
        },value);
      };
      const count = async n => assert.equal(await p.locator('#geometry circle').count(),n);
      // Compare the actual rendered line segments in screen coordinates.
      const aligned = async () => p.evaluate(()=>{
        const segments = el => {
          const matrix = el.getScreenCTM();
          return el.getAttribute('d').split('M').slice(1).map(pair=>pair.split('L').flatMap(p=>{
            const [x,y] = p.split(',').map(Number);
            const q = new DOMPoint(x,y).matrixTransform(matrix);
            return [q.x,q.y];
          })).sort((a,b)=>a[0]-b[0] || a[1]-b[1] || a[2]-b[2] || a[3]-b[3]);
        };
        const target = segments(document.querySelector('#target'));
        const overlay = segments(document.querySelector('#overlay'));
        // The SVG matrices store floating-point translations. Compare absolute
        // distances in CSS pixels to avoid rounding across decimal boundaries.
        return target.length>0 && target.length===overlay.length &&
          target.every((edge,i)=>edge.every((v,j)=>Math.abs(v-overlay[i][j])<.001));
      });
      await count(16);
      await click('#choices button:first-child');
      await count(0);
      await click('#choices button:last-child');
      await count(4);
      await fits();
      await p.keyboard.press('ArrowRight');
      for (const n of [71,29]) {
        assert.equal(await read('#value'),n+' matching edges');
        await move(42);
        assert.equal(await aligned(),false);
        await p.locator('#position').press('ArrowRight');
        assert.equal(await p.locator('#position').inputValue(),'43');
        await click('#action');
        await p.getByRole('button',{name:'Separate',exact:true}).waitFor({timeout:4000});
        assert(await aligned());
        await count(n===71 ? 1 : 2);
        await fits();
        for (const power of [2,3]) {
          await click('#powers button:nth-of-type('+power+')');
          assert(await aligned());
        }
        await click('#powers button:first-of-type');
        await click('#advance');
      }
      assert.equal(await read('#value'),'6 shared edges');
      await click('#action');
      assert.equal(await read('#value'),'1 shared edge');
      await click('#action');
      assert.equal(await read('#caption'),'Round 5 of 9');
      await move(8);
      assert.equal(await read('#value'),'5 shared edges');
      await click('#advance');
      await count(4);
      await click('#advance');
      await count(16);
      await click('#advance');
      assert.equal(await read('#value'),'4 × 4 × 2 = 32');
      for (const [i,n] of [[1,10],[2,18],[3,34]]) {
        await click('#powers button:nth-of-type('+i+')');
        assert.equal(await read('#caption'),'Round '+n);
        await count(16);
        assert(await p.locator('#detail').isVisible());
        const arms = await p.locator('#detail path').last().getAttribute('d');
        assert.equal(arms.split('M').length-1,2);
        await fits();
      }
      await click('summary');
      assert((await read('#general')).includes('Count.lean'));
      await click('#advance');
      await click('.chapters button:nth-child(3)');
      await click('#previous');
      assert.equal(await read('#value'),'1085 matching edges');
      await fits();
      await click('header a[href="index.html"]');
      await p.waitForURL('**/index.html');
      assert.equal(await read('#added'),'32');
      assert.deepEqual(errors,[]);
      console.log(width+'px: navigation, base cases, layers, pan, fit, chart, playback, guide, note link, all five proof steps, overlay alignment, layout and no external requests passed.');
      await p.close();
    }
  } finally {await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1});
