/* A diagram is an example. Power.md and the named Lean files give the argument
   for every k. Nothing on this page is loaded from the network. */
'use strict';
(() => {
  const $ = id => document.getElementById(id);
  const chapters = [...document.querySelectorAll('.chapters button')];
  const powers = [...document.querySelectorAll('#powers button')];
  const slider = $('position');
  const color = {ink:'#142f42', grey:'#aebfc2', dark:'#6a8490', pale:'#dce4e4',
                 a:'#00746d', b:'#2368b3', seam:'#c84917'};
  let step = 0, model, choice = 0, animation;
  let seamFrame, shapes;

  // Cache the paths in lattice units. During an overlay only rigid translations
  // and a common change of viewing scale vary, never the shape of the edges.
  function path(edges) {
    return edges.map(([p,q]) => `M${p}L${q}`).join('');
  }
  function paths(frame) {
    return {
      all: path(frame.edges),
      pieces: frame.matches.map(m => ({
        plus:path(m.source), region:path(m.piece), target:path(m.target)
      })),
      seam:path(frame.overlap)
    };
  }
  function group(x, y, unit, content, alpha = 1) {
    return `<g transform="translate(${x} ${y}) scale(${unit} ${-unit})" opacity="${alpha}">${content}</g>`;
  }
  function line(d, stroke, weight, extra = '') {
    return `<path d="${d}" stroke="${stroke}" stroke-width="${weight}" stroke-linecap="round"
      vector-effect="non-scaling-stroke" fill="none" ${extra}/>`;
  }
  function dots(points, fill, unit, radius) {
    return points.map(([x,y]) => `<circle cx="${x}" cy="${y}" r="${radius/unit}" fill="${fill}"
      stroke="white" stroke-width="${Math.min(1.5,radius*.3)/unit}"/>`).join('');
  }
  function label(x, y, text, fill) {
    return `<text x="${x}" y="${y}" text-anchor="middle" fill="${fill}">${text}</text>`;
  }
  const clamp = (lo, x, hi) => Math.max(lo, Math.min(x, hi));
  const weight = u => clamp(.65, u*.15, 3.2);
  const highlight = u => clamp(1.22, u*.26, 5);
  const radius = u => clamp(2.6, u*.29, 7.5);

  function paired(width, height) {
    const {matches,t} = model;
    const i = step-1;
    const {round,shift:[dx,dy]} = matches[i];
    const {plus,region,target} = shapes.pieces[i];
    const ink = i ? color.b : color.a;
    const f = slider.valueAsNumber / 100;
    const home = Math.min((width*.47-8)/(2*(t+1)), (height-64)/(2*(t+1)));
    const end = Math.min(width-32, height-52)/(2*t);
    const u = home + (end-home)*f;
    const y = height/2+9;
    const gap = width*.25*(1-f);
    const right = width/2 + gap, left = width/2 - gap;
    const x0 = right - .5*u, y0 = y+.5*u;
    const transparent = Math.max(0, 1-3*f);
    const leftGrey = line(plus,color.grey,weight(u)) + line('M-1,0H1M0,-1V1',color.ink,highlight(u));
    let svg = group(left,y,u,leftGrey,transparent);
    svg += group(x0,y0,u,line(shapes.all,color.grey,weight(u))
      + line(target,ink,highlight(u),'id="target" opacity=".42"') + line('M0,0L1,1',color.ink,highlight(u)));
    // Translate the highlighted subset of the plus sign into single coordinates.
    svg += group(left+(dx-.5)*u*f, y-(dy-.5)*u*f, u, line(region,ink,highlight(u),'id="overlay"'));
    if (f===1) {
      svg += group(x0,y0,u,dots(matches[i].tips,ink,u,radius(u)+1.5));
    }
    if (f===0) {
      svg += label(left,21,'Plus · '+round,ink) + label(right,21,'Diagonal · '+t,color.ink);
    } else {
      svg += label(width/2,21,f===1 ? 'Exact overlap' : 'Aligning the two regions',ink);
    }
    return svg;
  }

  function single(width, height) {
    const {t, tips, east, arms} = model;
    const useSeam = step===3;
    const showArms = (step===4 && choice===2);
    const quadrant = step===0 ? choice===2 : step===4 && choice===0;
    const n = useSeam ? seamFrame.t : t;
    // Keep early rounds legible, fitting longer zigzags to the same viewport.
    const u = Math.min(width-34,height-25) / (2*(useSeam ? Math.max(n,9) : t+1));
    const pen = weight(u), bold = highlight(u);
    let g = '';
    if (quadrant) {
      const r = t+.25;
      const rays = `M${r},${1-r}L.5,.5L${r},${r}`;
      g += `<path d="${rays}Z" fill="#e2f1eb"/>`
        + line(rays,'#6d938c',1.25,'stroke-dasharray="4 5"');
    }
    if (useSeam) {
      const parts = paths(seamFrame);
      const end = [n,1-Math.floor((n-1)/2)];
      g += line(parts.all,color.pale,pen) + line(parts.pieces[0].target,color.a,pen*1.35)
        + line(parts.pieces[1].target,color.b,pen*1.35) + line(parts.seam,color.seam,bold*1.3)
        + dots([end],color.seam,u,radius(u)+1);
    } else {
      g += line(shapes.all,quadrant ? color.pale : color.grey,pen);
      if (quadrant) {
        g += line(shapes.east,color.dark,pen*1.23);
      }
      if (showArms) g += line(shapes.arms,color.seam,bold*1.15);
      if (step===4 && quadrant) {
        const [upper,boundary,...lower] = east;
        g += dots([upper],color.a,u,radius(u)+1) + dots([boundary],color.seam,u,radius(u)+1)
          + dots(lower,color.b,u,radius(u)+1);
      } else if (step===4 || choice>0) {
        g += dots(quadrant ? east : tips,color.a,u,radius(u));
      }
    }
    g += line('M0,0L1,1',color.ink,bold);
    return group(width/2-.5*u,height/2+.5*u,u,g);
  }

  function draw() {
    const {width,height} = $('field').getBoundingClientRect();
    if (!width || !height) return;
    $('drawing').setAttribute('viewBox',`0 0 ${width} ${height}`);
    $('geometry').innerHTML = (step===1 || step===2) ? paired(width,height) : single(width,height);
  }

  function closeup() {
    // Use the actual incoming edge and both accepted branches at the upper tip.
    const tip = model.east[0];
    const touches = e => e.some(p => String(p)===String(tip));
    const u = 25;
    $('detail').innerHTML = group(38-tip[0]*u,38+tip[1]*u,u,
      line(path(model.edges.filter(touches)),color.dark,4)
      + line(path(model.arms.filter(touches)),color.seam,5)
      + dots([tip],color.a,u,6));
  }

  function present(value, observation, description) {
    $('value').textContent = value;
    $('observation').textContent = observation;
    $('description').textContent = description;
  }

  function update() {
    const {t, tips, arms, east, matches} = model;
    const number = slider.valueAsNumber;
    const showDetail = step===4 && choice===2;
    $('detail').toggleAttribute('hidden',!showDetail);
    if (showDetail) closeup();
    $('advance').textContent = step===4
      ? ['Show all tips →','Add arms →','Start again ↺'][choice] : 'Next step →';
    [...$('choices').children].forEach((b,i) => b.setAttribute('aria-pressed',i===choice));
    $('caption').textContent = 'Round ' + (step===4 && choice===2 ? t+1 : t);
    if (step===0) {
      const count = choice===2 ? east.length : tips.length;
      const subject = choice===2 ? 'in the right quarter' : 'in the full figure';
      present(choice===0 ? model.edges.length+' edges' : count+' fresh tips',
        ['Reveal the tips. Which points can still branch?', 'Choose one quarter to see where the proof starts.',
         'The dashed lines meet at the midpoint of the first stick.'][choice],
        `Single diagonal at round ${t}. ${choice===0 ? 'The seed is dark.' : count+' fresh tips marked '+subject+'.'}`);
    } else if (step===1 || step===2) {
      const m = matches[step-1];
      const count = m.target.length;
      const aligned = number===100;
      $('caption').textContent = 'Rounds '+m.round+' and '+t;
      $('action').textContent = aligned ? 'Separate' : 'Overlay';
      slider.setAttribute('aria-valuetext',aligned ? 'Aligned' : number+'% aligned');
      const note = step===1 ? 'The dot marks one fresh tip inside this region of the right quarter.'
                            : 'The dots mark two fresh tips inside this region of the right quarter.';
      present(count+' matching edges', aligned
        ? note
        : 'Drag the slider or choose Overlay to line up the highlighted edges.',
        `Plus at round ${m.round} and diagonal at round ${t}. ${count} corresponding edges. ${number}% aligned. ${aligned ? note : ''}`);
    } else if (step===3) {
      if (seamFrame?.t!==number) seamFrame = ProofModel.compare(number);
      const count = seamFrame.overlap.length;
      $('caption').textContent = 'Round '+number+' of '+t;
      $('action').textContent = number===t ? 'Restart' : 'Step +1';
      slider.setAttribute('aria-valuetext','Round '+number);
      present(count===1 ? '1 shared edge' : count+' shared edges',
        'The orange dot marks the end of the zigzag. Move the slider to follow it.',
        `The two regions at round ${number} share ${count} edges along the orange zigzag.`);
    } else {
      const count = [east.length,tips.length,arms.length][choice];
      const label = count+(choice===2 ? ' new edges' : ' fresh tips');
      const text = [
        'One tip in teal, one on the orange boundary and two in blue.',
        'Four symmetric quarters give four distinct sets of four tips.',
        'Each of the 16 tips adds two distinct arms, as shown here.'
      ][choice];
      present(choice===2 ? '4 × 4 × 2 = '+count : label,text,label+'. '+text);
    }
    draw();
  }

  function content() {
    const {d,t} = model;
    const sections = [
      ['Where could a tip hide?',
        `Why does round <b>${d} + 2 = ${t+1}</b> add 32 sticks? Look one round earlier. Only newly reached points with one stick attached can branch.`,
        `The <b class="a">dots</b> mark those fresh tips. Can we prove that the inside stays free of extra tips at every power of two plus one?`,
        'Write <b>d = 2ᵏ</b> with k ≥ 3. Count fresh tips at d + 1. Every incoming edge in this odd round is diagonal. Each tip proposes two branches along the grid lines.',
        'The proof tracks incoming directions as well as positions. It checks that an old tip cannot become productive again. See <b>Actual.lean</b> and <b>Single.lean</b>.'],
      ['Look one round earlier',
        `Start with a plus sign. An earlier theorem puts all its fresh tips on the outer square at round <b>${d-1}</b>. Grow one more round.`,
        `Slide the <b class="a">teal region</b> one grid step right and one up to match the diagonal at round <b>${t}</b>. Its interior contributes one tip in our quarter.`,
        'At any diagonal round t ≥ 2, take the edges whose two ends satisfy <b>x + 2y ≥ 3</b> and <b>2x + y ≥ 3</b>. Subtract (1, 1) from both ends to find the corresponding edges in plus round t − 1.',
        'An earlier boundary theorem puts every fresh plus tip at round d − 1 on the outer square. One more round leaves just two tips per side. The height calculation is in <b>Plus.lean</b>, using the boundary proof assembled in <b>Shell.lean</b>.'],
      ['Look one round later',
        `Keep the diagonal at round <b>${t}</b>. Let the plus sign grow two more rounds, to <b>${t+1}</b>.`,
        `Now the <b class="b">blue region</b> fits a different part of the drawing. Move each point one step left and two steps up. This comparison accounts for two of the four tips in our quarter.`,
        'For the second region both ends satisfy <b>x + 2y ≤ 4</b>, <b>2x + y ≥ −1</b> and <b>x − y ≥ 2</b>. Add (1, −2) to match the edges in plus round t + 1.',
        'Starting from the known tips at plus round d, the proof follows two rounds of branches. It checks previous visits, collisions and which fresh tips land strictly inside this region. See <b>PlusTwo.lean</b> and <b>Transfer.lean</b>.'],
      ['Why the match lasts',
        'The two regions share an <b class="seam">orange zigzag</b>. Its end reaches as far right as the rules allow. Only one path can get there in time.',
        'A diagonal trying to jump across this boundary would cross a stick already in place. Inside each region, the two patterns see the same neighbors and make the same growth decisions.',
        'The comparisons start at diagonal round 2. At every step the boundary path is forced. The few exceptional points near the center stay empty. See <b>Walls.lean</b> and <b>Holes.lean</b>.',
        'Matching neighbors and crossing tests preserve the match one round later. This is induction. Comparing consecutive rounds also identifies fresh tips in the strict interiors. <b>Transfer.lean</b> proves these steps for all rounds.'],
      ['From four tips to 32',
        `At round <b>${t}</b> the two comparisons and the zigzag leave just four tips in the right quarter. Symmetry gives the rest.`,
        `Each tip sends out two arms along grid lines. They cannot cross older sticks. All tips have the same checkerboard color, so no two can propose the same arm.`,
        'Write m = d/2. The four tips are <b>(d + 1, m + 1)</b>, <b>(d + 1, 1 − m)</b>, <b>(d, −m)</b> and <b>(d − 2, −m)</b>. Swapping coordinates and turning halfway around the seed’s midpoint give 16 distinct tips.',
        'Each tip is fresh with just one diagonal attached. A repeated arm would require two source points of opposite checkerboard colors. All the tips have the same color. <b>Count.lean</b> and <b>A194271.lean</b> conclude that a(2ᵏ + 2) = 32 for every k ≥ 3.']
    ];
    const [heading, first, second, left, right] = sections[step];
    $('chapter').textContent = `Why 32? · Step ${step+1} of 5`;
    $('heading').textContent = heading;
    $('explanation').innerHTML = `<p>${first}</p><p>${second}</p>`;
    $('general').innerHTML = `<p>${left}</p><p>${right}</p>`;
  }

  function show(next, keepView=false) {
    cancelAnimationFrame(animation);
    step = next;
    chapters.forEach((b,i) => {
      if (i===step) b.setAttribute('aria-current','step');
      else b.removeAttribute('aria-current');
    });
    powers.forEach(b => b.setAttribute('aria-pressed', Number(b.textContent)===model.d));
    $('previous').disabled = step===0;
    const options = step===0 ? ['Edges','Fresh tips','One quarter'] :
                    step===4 ? ['One quarter','All tips','Add arms'] : [];
    if (!keepView) choice = step===0 ? 1 : 0;
    $('choices').hidden = !options.length;
    $('choices').replaceChildren(...options.map((name,i) => {
      const b = document.createElement('button');
      b.textContent = name;
      b.addEventListener('click', () => { choice=i; update(); });
      return b;
    }));
    $('scrub').hidden = options.length>0;
    slider.min = step===3 ? 4 : 0;
    slider.max = step===3 ? model.t : 100;
    if (!keepView || step===3) slider.value = step===3 ? model.t : 0;
    slider.setAttribute('aria-label',step===3 ? 'Round of the zigzag' : 'Overlay the selected edges');
    content();
    update();
  }

  function select(d) {
    model = ProofModel.example(d);
    const east = model.edges.filter(e=>e.every(([x,y])=>x>=y && x+y>=1));
    shapes = {...paths(model), arms:path(model.arms), east:path(east)};
  }

  $('action').addEventListener('click', () => {
    cancelAnimationFrame(animation);
    const start = slider.valueAsNumber;
    if (step===3) {
      slider.value = start===model.t ? 4 : start+1;
      update();
      return;
    }
    const finish = start===100 ? 0 : 100;
    const reduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
    const begin = performance.now();
    function frame(now) {
      const elapsed = reduced ? 1 : clamp(0,(now-begin)/670,1);
      const f = elapsed*elapsed*(3-2*elapsed);
      slider.value = Math.round(start+(finish-start)*f);
      if (elapsed<1) {
        draw();
        animation = requestAnimationFrame(frame);
      } else update();
    }
    frame(begin);
  });
  slider.addEventListener('input', () => {
    cancelAnimationFrame(animation);
    update();
  });
  powers.forEach(b => b.addEventListener('click', () => {
    select(Number(b.textContent));
    show(step,true);
  }));
  function navigate(i) {
    show(i);
    if ($('field').getBoundingClientRect().top < 0) {
      document.querySelector('.chapters').scrollIntoView({block:'start'});
    }
  }
  chapters.forEach((b,i) => b.addEventListener('click', () => navigate(i)));
  $('previous').addEventListener('click', () => navigate(step-1));
  $('advance').addEventListener('click', () => {
    if (step===4 && choice<2) {
      choice++;
      update();
      if ($('field').getBoundingClientRect().top < 0) $('field').scrollIntoView({block:'start'});
    } else navigate((step+1)%5);
  });
  document.addEventListener('keydown', event => {
    if (event.target===slider || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
    const delta = {ArrowLeft:-1, ArrowRight:1}[event.key];
    if (!delta || step+delta<0 || step+delta>4) return;
    event.preventDefault();
    navigate(step+delta);
  });
  select(8);
  show(0);
  new ResizeObserver(draw).observe($('field'));
})();
