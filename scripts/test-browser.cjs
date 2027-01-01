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
      const note = await p.locator('header a').evaluate(el=>el.href);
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
      assert.deepEqual(errors,[]);
      console.log(width+'px: navigation, base cases, layers, pan, fit, chart, playback, guide, note link, layout and no external requests passed.');
      await p.close();
    }
  } finally {await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1});
