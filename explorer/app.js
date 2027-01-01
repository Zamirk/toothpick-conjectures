'use strict';

const $ = id => document.getElementById(id);
const limit = Number($('slider').max);
const data = Growth.model(limit);
const {full} = data;
const dyadic = n => n >= 10 && Number.isInteger(Math.log2(n-2));
const number = n => n.toLocaleString('en-US');
const colours = ['#007a74','#2368b3','#834aa5','#d54e1e'];
const labels = ['Wide','Narrow','Later','Shared'];
const jump = [...document.querySelectorAll('.jump button')];
let round = 10, mode = 'growth', selected = -1, timer = null, parts;
let zoom = 1, pan = [0,0], drag = null;

function setup(canvas) {
  const {width:w, height:h} = canvas.getBoundingClientRect();
  const ratio = window.devicePixelRatio || 1;
  canvas.width = Math.round(w * ratio);
  canvas.height = Math.round(h * ratio);
  const c = canvas.getContext('2d');
  c.scale(ratio,ratio);
  return {c,w,h};
}

function draw() {
  const canvas = $('figure');
  const {c,w,h} = setup(canvas);
  const unit = Math.min(w-48,h-132) / Math.max(6,2*round-1) * zoom;
  const cx = w/2 + pan[0], cy = h/2 + 5 + pan[1];
  const px = x => cx + (x-0.5)*unit;
  const py = y => cy - (y-0.5)*unit;
  const frame = full[round];
  const split = mode === 'wedges' && round >= 4;
  const sources = full[round-1].tips;
  const thin = Math.max(.62,Math.min(3.2,unit*.087));
  const thick = Math.max(1.7,Math.min(7,unit*.21));
  c.lineCap = 'round';
  c.lineJoin = 'round';
  if (unit >= 11) {
    c.fillStyle = '#d4dfdc';
    for (let x=px(0)%unit; x<w; x+=unit) {
      for (let y=py(0)%unit; y<h; y+=unit) {
        c.beginPath(); c.arc(x,y,1,0,Math.PI*2); c.fill();
      }
    }
  }
  function lines(edges,colour,width) {
    c.beginPath();
    for (const [[x,y],[u,v]] of edges) {
      c.moveTo(px(x),py(y)); c.lineTo(px(u),py(v));
    }
    c.strokeStyle = colour; c.lineWidth = width; c.stroke();
  }
  // Stroke in small batches to keep highly zoomed figures inexpensive.
  for (let i=1;i<round;i++) {
    lines(full[i].edges, split ? '#becdce' : '#93a9af',thin);
  }
  if (round>1) lines(full[1].edges,'#18394a',thin*1.6);
  if (split) {
    const groups = [[],[],[],[],[]];
    for (const e of frame.edges) {
      const ids = parts.copies.get(Growth.key(e));
      const layer = ids.length===2 ? 3 : ids[0];
      const active = selected === -1 || (selected===3 ? layer===3 : ids.includes(selected));
      groups[active ? layer : 4].push(e);
    }
    lines(groups[4],'#ced7d6',thin*1.25);
    for (let i=0;i<4;i++) lines(groups[i],colours[i],thick);
  } else {
    lines(frame.edges,colours[3],thick);
    for (const [[x,y]] of sources) {
      c.beginPath(); c.arc(px(x),py(y),Math.max(1.15,thick*1.02),0,Math.PI*2);
      c.fillStyle='#006c68'; c.fill();
      if (unit>=10) {c.strokeStyle='#fff'; c.lineWidth=1.4; c.stroke()}
    }
  }
  $('in').disabled = zoom>=8;
  $('out').disabled = zoom<=1;
  canvas.style.cursor = zoom > 1 ? (drag ? 'grabbing' : 'grab') : 'default';
  canvas.style.touchAction = zoom > 1 ? 'none' : 'auto';
  const info = split ? '16 orange edges lie in two wedges.' :
    (round>1 ? sources.length+' teal dots mark fresh tips from round '+(round-1)+'.' : 'The seed is a single diagonal.');
  const focus = selected===-1 ? '' : ' Focus on '+labels[selected].toLowerCase()+' edges.';
  canvas.setAttribute('aria-label', 'Round '+round+'. '+frame.edges.length+' new edges, '+frame.total+' in total. '+info+focus);
}

function chart(hover = round) {
  const {c,w,h} = setup($('chart'));
  const step = w/limit, bottom = h-23;
  const peak = Math.max(...full.map(f => f.edges.length));
  const bar = n => (n-.5)*step;
  c.fillStyle = '#e0edeb';
  c.fillRect(bar(round)-Math.max(3,step*.55),4,Math.max(6,step*1.1),bottom-4);
  for (let i=1;i<=limit;i++) {
    const height = Math.max(2,(bottom-10)*full[i].edges.length/peak);
    c.fillStyle = i===round ? '#142f42' : dyadic(i) ? '#d54e1e' : '#8ca8af';
    c.fillRect(bar(i)-step*.4,bottom-height,step*.8,height);
    if (dyadic(i)) {
      c.beginPath(); c.arc(bar(i),bottom-height-3,2.1,0,Math.PI*2);
      c.fillStyle='#c13e14'; c.fill();
    }
  }
  c.font='12px Arial'; c.textAlign='center'; c.fillStyle='#485f6e';
  for (const i of [1,10,18,34,56,66,100,130]) {
    c.fillText(i,Math.max(5,Math.min(w-11,bar(i))),h-5);
  }
  if (hover!==round) {
    c.fillStyle='#006c68'; c.fillRect(bar(hover)-1,4,2,bottom-4);
  }
  $('readout').textContent='Round '+hover+' · '+number(full[hover].edges.length)+' new';
}

function growthText() {
  const count = full[round].edges.length;
  const tips = full[round-1].tips.length;
  if (round===1) return ['One diagonal','Start at (0, 0) and draw to (1, 1). Both ends are fresh tips. Each can send out two branches in round 2.'];
  if (round===2) return ['Two ends, four branches','From each dot, turn 45° left and right from the forward direction. Each arm reaches the next lattice point. All four appear together.'];
  if (round===56) return ['Why 392 instead of 376?','The OEIS table lists 376. The 196 tips in round 55 each send two distinct arms, giving <b>392</b>. The wedge sum agrees. The cause of the mismatch is unknown.'];
  if (dyadic(round)) return ['Why exactly 32?',
    'This is 2<sup>'+Math.log2(round-2)+'</sup> + 2. The teal dots mark the <b>16 fresh tips from round '+(round-1)+'</b>. Each adds two orange edges in round '+round+'.',
    'Round '+round+' leaves <b>'+full[round].tips.length+' fresh tips</b>.'+ (round<limit ? ' Step to round '+(round+1)+' to see them marked in teal.' : ' They can branch in round '+(round+1)+'.')];
  if (dyadic(round+1)) return ['One round before 32','Only 16 newly reached points have a single incoming edge. Step forward to see all 16 marked as dots.'];
  if (round===11) return ['Another 32','Round 11 also adds 32 edges. The theorem guarantees this count two rounds after each power of two from 8 onward. Other rounds can share the count.'];
  const gap = tips*2-count;
  return [gap ? 'Why some arms disappear' : 'Two arms per tip',
    'Round '+(round-1)+' left '+tips+' fresh tips. They propose '+tips*2+' arms together. '+
    (gap ? 'Merging duplicate proposals and rejecting crossings leaves <b>'+count+'</b> distinct new edges.' :
           'All '+count+' arms survive. Touching an endpoint is allowed. A point reached twice cannot branch.'),
    'Switch to Eight wedges to count these same edges another way.'];
}

// An individual wedge has its own clock and fixed origin. Its icon shows
// its actual outline and last increment before placement in the full graph.
function thumbnail(canvas,frames,n,colour) {
  const {c,w,h} = setup(canvas);
  let minX=0,maxX=1,minY=0,maxY=1;
  for(let k=1;k<=n;k++){
    for (const e of frames[k].edges) for(const [x,y] of e) {
      minX=Math.min(minX,x); maxX=Math.max(maxX,x);
      minY=Math.min(minY,y); maxY=Math.max(maxY,y);
    }
  }
  const u=Math.min((w-6)/(maxX-minX),(h-6)/(maxY-minY));
  const px=x=>w/2+u*(x-(minX+maxX)/2);
  const py=y=>h/2-u*(y-(minY+maxY)/2);
  c.lineCap='round';
  for(let k=1;k<=n;k++){
    c.strokeStyle=k===n ? colour : '#9eb2b6';
    c.lineWidth=k===n ? 2 : Math.max(.4,Math.min(1.3,u*.27));
    c.beginPath();
    for(const [[x,y],[a,b]] of frames[k].edges) {
      c.moveTo(px(x),py(y)); c.lineTo(px(a),py(b));
    }
    c.stroke();
  }
}

function describe() {
  const wedge = mode==='wedges', split = wedge && round>=4;
  const sourceLabel = 'Tips from '+(round-1);
  $('middle').textContent = wedge && parts ? 'Wedge sum' : sourceLabel;
  $('tips').textContent = number(wedge && parts ? parts.sum : full[round-1].tips.length);
  $('legend').innerHTML = (split ? labels.map((s,i)=>['w'+i,s]) :
    round===1 ? [['new','Seed']] : [['old','Older edges'],['dot',sourceLabel],['new','New edges']])
    .map(([cls,s])=>'<span><i class="'+cls+'"></i>'+s+'</span>').join('');
  const intro = '<p class="hint">Fix one end of the seed. Start horizontally for a wide wedge or diagonally for a narrow one. Only tips on or inside a wedge can branch.</p>';
  if (!split) {
    const [title,...body] = !wedge ? growthText() : round===3 ?
      ['The first case is special','Some boundary tips coincide. Count directly from the three growth rules. The sum is 4 × 2 + 2 × 4 + 2 × 4 = 24. Removing 16 leaves 8 new edges.','The eight separate boundaries appear in round 4.'] :
      ['Before the formula','The identity starts at round 3. Step forward to see the base case and the eight pieces that fit together from round 4 onward.'];
    $('why').innerHTML=(wedge ? intro : '')+'<h3>'+title+'</h3>'+body.map(s=>'<p>'+s+'</p>').join('');
    return;
  }
  const names = ['Wide · round '+(round-1),'Narrow · round '+round,'Narrow · round '+(round+2),'Counted twice'];
  const terms = parts.values.map((v,i)=>(i===0?4:2)+' × '+v).concat('−16');
  $('why').innerHTML=intro+'<h3>'+parts.sum+' − 16 = '+full[round].edges.length+' edges</h3>'+
    '<div class="layers">'+names.map((s,i)=>'<button aria-pressed="false"><i class="w'+i+'"></i>'+(i<3?'<canvas aria-hidden="true"></canvas>':'')+'<span>'+s+'</span><small>'+terms[i]+'</small></button>').join('')+
    '</div><p class="hint">Each of eight boundaries shares two orange edges. Select a row to isolate its contribution. Select it again to see all eight wedges.</p>';
  const buttons = [...document.querySelectorAll('.layers button')];
  buttons.forEach((b,i)=>{
    if (i<3) thumbnail(b.querySelector('canvas'),i===0?data.wide:data.narrow,[round-1,round,round+2][i],colours[i]);
    b.setAttribute('aria-pressed',String(selected===i));
    b.onclick=()=>{
      pause();
      selected=selected===i ? -1 : i;
      buttons.forEach((a,j)=>a.setAttribute('aria-pressed',String(selected===j)));
      draw();
    };
  });
}

function show(n) {
  round = Math.max(1,Math.min(n,limit));
  $('round').textContent = round;
  $('slider').value = round;
  $('back').disabled = round===1;
  $('next').disabled = round===limit;
  $('added').textContent = number(full[round].edges.length);
  $('total').textContent = number(full[round].total);
  jump.forEach(b => b.setAttribute('aria-pressed',String(Number(b.textContent)===round)));
  parts = mode === 'wedges' ? Growth.mosaic(data,round) : null;
  if (round < 4) selected = -1;
  describe(); draw(); chart();
}
function pause() {
  clearInterval(timer); timer=null;
  $('play').setAttribute('aria-label','Play rounds');
  $('play').title='Play';
  $('symbol').setAttribute('d','M3 1L15 8L3 15Z');
}
function go(n) {pause(); show(n)}
function switchTo(view) {
  pause(); selected=-1; mode=view;
  for (const id of ['growth','wedges']) $(id).setAttribute('aria-pressed',String(id===mode));
  show(round);
}
function scale(level) {
  const prior=zoom;
  zoom=Math.max(1,Math.min(8,level));
  pan=zoom===1 ? [0,0] : pan.map(x=>x*zoom/prior);
  draw();
}
$('growth').onclick=()=>switchTo('growth');
$('wedges').onclick=()=>switchTo('wedges');
$('slider').oninput=e=>go(Number(e.target.value));
$('next').onclick=()=>go(round+1);
$('back').onclick=()=>go(round-1);
$('play').onclick=()=>{
  if (timer) { pause(); return }
  if (round===limit) show(1);
  $('play').setAttribute('aria-label','Pause rounds');
  $('play').title='Pause';
  $('symbol').setAttribute('d','M3 1h4v14H3ZM10 1h4v14h-4Z');
  timer=setInterval(()=>{show(round+1); if(round===limit) pause()},680);
};
$('discrepancy').onclick=()=>{switchTo('growth'); scale(1); go(56)};
jump.forEach(b=>b.onclick=()=>{scale(1); go(Number(b.textContent))});
$('out').onclick=()=>scale(zoom/1.5);
$('in').onclick=()=>scale(zoom*1.5);
$('fit').onclick=()=>scale(1);
const diagram = $('figure');
diagram.onpointerdown = e=>{
  if (zoom===1) return;
  diagram.setPointerCapture(e.pointerId);
  drag=[e.clientX-pan[0], e.clientY-pan[1]]; draw();
};
diagram.onpointermove = e=>{
  if(!drag) return;
  const bound = (x,r)=>Math.max(-r,Math.min(r,x));
  const reach = Math.min(diagram.clientHeight-132,diagram.clientWidth-48)*zoom/2;
  pan=[bound(e.clientX-drag[0],reach),bound(e.clientY-drag[1],reach)];
  draw();
};
diagram.onlostpointercapture=()=>{drag=null;draw()};
function position(e) {
  const r=$('chart').getBoundingClientRect();
  return Math.min(limit,Math.max(1,1+Math.floor((e.clientX-r.left)*limit/r.width)));
}
$('chart').onpointermove=e=>chart(position(e));
$('chart').onpointerleave=()=>chart();
$('chart').onclick=e=>go(position(e));
document.addEventListener('keydown',e=>{
  if(e.target===$('slider') || e.altKey || e.ctrlKey || e.metaKey) return;
  if(['ArrowLeft','ArrowRight'].includes(e.key)) {
    e.preventDefault(); go(round+(e.key==='ArrowRight'?1:-1));
  }
});
document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()});
for(const button of document.querySelectorAll('[data-example]')) {
  button.onclick=()=>{
    const n=Number(button.dataset.example);
    switchTo(n===13 ? 'wedges' : 'growth');
    scale(1);go(n);
    $('next').focus({preventScroll:true});
    document.querySelector('header').scrollIntoView();
  };
}
new ResizeObserver(()=>{draw();chart()}).observe(diagram);
show(round);
