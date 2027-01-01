/* Vector figures, generated from the same graph as the explorer. No packages. */
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const G = require('../explorer/growth.js');
const {edge,key} = G;
const model = G.model(34);
const {full,wide,narrow} = model;
const plus = G.grow('plus',10);
const ink='#142f42', muted='#465f6d', old='#9bb0b7', pale='#dae3e5',
      teal='#00736d', orange='#cf4719', blue='#2368b3', violet='#834aa5';
const files = [];
let parts=[];
const put = s => parts.push(s);
const round = x => Math.round(x*100)/100;
function start(title,desc,h) {
  parts=[];
  put('<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="'+h+'" viewBox="0 0 1160 '+h+'" role="img" aria-labelledby="tit desc">');
  put('<title id="tit">'+title+'</title><desc id="desc">'+desc+'</desc>');
  put('<rect width="100%" height="100%" fill="white"/>');
  put('<g font-family="Arial, Helvetica, sans-serif">');
}
function finish(name) {
  put('</g></svg>');
  const file=path.resolve(__dirname,'../figures',name+'.svg'), content=parts.join('\n')+'\n';
  if(process.argv.includes('--check')) assert.equal(fs.readFileSync(file,'utf8')===content,true,'Regenerate '+name);
  else fs.writeFileSync(file,content);
  files.push(name);
}
function label(x,y,s,size=21,c=ink,bold=400,anchor='middle') {
  put('<text x="'+x+'" y="'+y+'" font-size="'+size+'" fill="'+c+'" font-weight="'+bold+'" text-anchor="'+anchor+'">'+s+'</text>');
}
function line(x,y,r,s,c=pale,w=1.5) {
  put('<path d="M'+[x,y].join(' ')+'L'+[r,s].join(' ')+'" stroke="'+c+'" stroke-width="'+w+'" stroke-linecap="round"/>');
}
function dot(x,y,c,r=5) {
  put('<circle cx="'+round(x)+'" cy="'+round(y)+'" r="'+r+'" fill="'+c+'" stroke="white" stroke-width="1.2"/>');
}
function diagram(cx,cy,scale,X=.5,Y=.5){
  const pos=([x,y])=>round(cx+(x-X)*scale)+' '+round(cy-(y-Y)*scale);
  return {
    edges(edges,c,w) {
      if(!edges.length)return;
      const d=edges.map(([p,q])=>'M'+pos(p)+'L'+pos(q)).join('');
      put('<path d="'+d+'" stroke="'+c+'" stroke-width="'+w+'" stroke-linecap="round" fill="none"/>');
    },
    dots(points,c,r) {for(const [x,y] of points)dot(cx+(x-X)*scale,cy-(y-Y)*scale,c,r)}
  };
}
const all=(series,n)=>series.slice(1,n+1).flatMap(f=>f.edges);
function growth(x,y,u,n,weight,thick,r){
  const d=diagram(x,y,u);
  d.edges(all(full,n-1),old,weight);
  d.edges(full[n].edges,orange,thick);
  if(n>1)d.edges(full[1].edges,ink,weight*1.65);
  d.dots(full[n-1].tips.map(([p])=>p),teal,r);
}

start('From one diagonal to 29 edges','Rounds 1 through 4 at the same scale. Orange edges are new. Dots mark fresh tips of the preceding round.',356);
for(let n=1;n<=4;n++){
  const cx=145+290*(n-1);
  if(n>1)line(cx-145,26,cx-145,322);
  label(cx,45,'Round '+n,25,ink,700);
  growth(cx,172,26,n,3.8,5.6,6);
  label(cx,304,full[n].edges.length+' new',24,orange,700);
  label(cx,334,full[n].total+' in total',20,muted);
}
finish('growth');

start('Three sizes, the same count','At rounds 10, 18 and 34 the graphs have different sizes. Each contains 32 new edges in orange. The teal dots mark the 16 fresh tips from rounds 9, 17 and 33, respectively.',465);
for(const [i,n] of [10,18,34].entries()){
  const x=[192,580,968][i];
  if(i)line(x-194,25,x-194,440);
  assert.equal(full[n].edges.length,32);
  assert.equal(full[n-1].tips.length,16);
  label(x,41,'Round '+n,26,ink,700);
  growth(x,223,308/(2*n-1),n,[2.1,1.55,1.05][i],[5,4.2,3.4][i],[5.3,4,3.05][i]);
  label(x,412,'32 new edges',24,orange,700);
  label(x,441,full[n].total.toLocaleString('en-US')+' in total',20,muted);
}
finish('powers');

start('Two ages of the plus sign','The teal part of the central pattern matches a translation from round 8 of the plus sign. The blue part matches round 10. Orange marks edges in both regions.',472);
const areaA=([x,y])=>x+2*y>=3 && 2*x+y>=3;
const areaB=([x,y])=>x+2*y<=4 && 2*x+y>=-1 && x-y>=2;
const transforms=[([x,y])=>[x-1,y-1],([x,y])=>[x+1,y-2]];
const inverse=[([x,y])=>[x+1,y+1],([x,y])=>[x-1,y+2]];
const S=all(full,9), P=[all(plus,8),all(plus,10)];
const regions=[areaA,areaB].map((fn,i)=>{
  const fromS=S.filter(e=>e.every(fn)).map(e=>edge(...e.map(transforms[i])));
  const fromP=P[i].filter(e=>e.every(p=>fn(inverse[i](p))));
  assert.deepEqual(new Set(fromS.map(key)),new Set(fromP.map(key)));
  return fromP;
});
for(const [i,n] of [8,10].entries()){
  const cx=[186,974][i],c=[teal,blue][i];
  label(cx,45,'Plus sign  ·  '+n,25,ink,700);
  const d=diagram(cx,235,15,0,0);
  d.edges(P[i],pale,2.1);
  d.edges(regions[i],c,3.4);
  d.edges(plus[1].edges,ink,4);
  label(cx,426,i?'One round ahead':'One round behind',21,c,700);
}
label(580,45,'Single diagonal  ·  9',25,ink,700);
const center=diagram(580,235,15);
center.edges(S,pale,2.1);
center.edges(S.filter(e=>e.every(areaA)),teal,3.4);
center.edges(S.filter(e=>e.every(areaB)),blue,3.4);
center.edges(S.filter(e=>e.every(areaA)&&e.every(areaB)),orange,4);
center.edges(full[1].edges,ink,4);
label(580,426,'Two matching regions',21,ink,700);
label(580,456,'Orange marks their overlap.',19,muted);
for(const x of [381,779])line(x,29,x,448);
finish('comparison');

start('Two ways to grow a triangle · round 3',
  'Both patterns start at a fixed square. The two teal tips from round 2 lie on the dashed boundaries. Each adds two orange arms. Only the ends in the shaded region can branch next round.',420);
line(580,22,580,358);
for (const [series,isWide] of [[wide,true],[narrow,false]]) {
  const x = isWide ? 146 : 761, y = isWide ? 210 : 318, scale=64;
  const px = u => x + scale*u, py = v => y - scale*v;
  const shade = isWide ? '#e2f4ef' : '#e5f0fd';
  const colour = isWide ? teal : blue;
  const ends = isWide ? [[6,3],[6,-3]] : [[3.5,7],[7,3.5]];
  // Show just the visible part of the unbounded sector.
  const rays = ends.map(([u,v])=>[px(u),py(v)]);
  const clip = isWide ? 'wideArea' : 'narrowArea';
  put('<clipPath id="'+clip+'"><rect x="'+(x-1)+'" y="58" width="330" height="306"/></clipPath>');
  put('<g clip-path="url(#'+clip+')">');
  put('<polygon points="'+[[x,y],...rays].map(p=>p.join(',')).join(' ')+'" fill="'+shade+'"/>');
  for(const [a,b] of rays) put('<path d="M'+x+' '+y+' L'+a+' '+b+'" stroke="'+colour+'" stroke-width="2.3" stroke-dasharray="7 6"/>');
  put('</g>');
  const d=diagram(x,y,scale,0,0);
  label(isWide?290:870,37,isWide?'Wide triangle  ·  b(3) = 4':'Narrow triangle  ·  c(3) = 4',25,ink,700);
  d.edges(series[1].edges,ink,6);
  d.edges(series[2].edges,'#798e98',4.5);
  d.edges(series[3].edges,orange,6.5);
  d.dots(series[2].tips.map(([p])=>p),teal,7.8);
  put('<rect x="'+(x-7)+'" y="'+(y-7)+'" width="14" height="14" fill="'+ink+'"/>');
  // The coordinate labels below are checked against the computed graph.
  const next=series[3].tips.map(([p])=>String(p)).sort();
  assert.deepEqual(next,isWide?['3,-1','3,1']:['2,3','3,2']);
  assert.equal(series[3].edges.length,4);
  assert.equal(series[2].tips.length,2);
  if(isWide) {
    assert(series[3].edges.some(e=>key(e)==='2,1/2,2'));
    label(px(2)+14,py(2)-1,'(2, 2) stops',19,muted,500,'start');
    label(px(2)-14,py(1)-8,'(2, 1)',18,teal,700,'end');
    label(px(3)+15,py(1)+14,'(3, 1) grows',19,ink,500,'start');
  } else {
    label(px(0)-15,py(3)+5,'(0, 3) stops',19,muted,500,'end');
    label(px(3)+6,py(2)-36,'(3, 2) grows',19,ink,500,'start');
  }
}
line(50,366,1110,366);
put('<rect x="160" y="387" width="13" height="13" fill="'+ink+'"/>');
label(185,401,'Fixed origin',21,ink,400,'start');
dot(420,394,teal,7.8);
label(437,401,'Tips from round 2',21,ink,400,'start');
line(735,394,760,394,orange,6.5);
label(775,401,'Edges added in round 3',21,ink,400,'start');
finish('triangles');

start('How eight wedges make round 13','Wide copies contribute 48 edges. The narrow copies contribute 16 and 26. Sixteen shared edges in orange are counted twice. There are 74 different new edges.',636);
const {values,sum,copies}=G.mosaic(model,13);
assert.deepEqual(values,[12,8,13]);
const groups=[[],[],[],[]];
for(const e of full[13].edges){
  const ids=copies.get(key(e));
  groups[ids.length===2?3:ids[0]].push(e);
}
assert.deepEqual(groups.map(s=>s.length),[32,8,18,16]);
const main=diagram(300,297,20);
main.edges(all(full,12),'#b2c4c9',2.1);
main.edges(full[1].edges,ink,4);
const colours=[teal,blue,violet,orange];
groups.forEach((g,i)=>main.edges(g,colours[i],4.7));
label(300,598,'16 shared edges in orange',24,orange,700);
line(598,30,598,606);
for(const [i,[frames,n]] of [[wide,12],[narrow,13],[narrow,15]].entries()){
  const y=97+i*158,c=colours[i];
  const edges=all(frames,n);
  const points=edges.flat();
  const bounds=[0,1].map(j=>[Math.min(...points.map(p=>p[j])),Math.max(...points.map(p=>p[j]))]);
  const unit=Math.min(...bounds.map(([a,b])=>114/(b-a)));
  const d=diagram(706,y,unit,...bounds.map(([a,b])=>(a+b)/2));
  d.edges(all(frames,n-1),'#8fa6ae',1.8);
  d.edges(frames[n].edges,c,3.8);
  d.edges(frames[1].edges,ink,3.5);
  label(810,y-13,(i===0?'Wide':'Narrow')+'  ·  round '+n,22,c,700,'start');
  const count=i===0?4:2;
  label(810,y+28,count+' × '+values[i]+' = '+(count*values[i]),29,ink,700,'start');
  line(638,y+79,1124,y+79);
}
label(639,549,'48 + 16 + 26 = '+sum+' contributions',22,muted,400,'start');
label(639,599,'90 − 16 = 74 new edges',31,ink,700,'start');
finish('wedges');

start('Three ways edges can meet','Two arrivals at the same vertex both count. Opposite proposals count once. A diagonal crossing an older one is rejected.',276);
function arrow(x,y,u,v,c) {
  const a=Math.atan2(v-y,u-x);
  line(x,y,u,v,c,4);
  for(const sign of [-1,1])line(u,v,round(u-14*Math.cos(a+sign*.5)),round(v-14*Math.sin(a+sign*.5)),c,4);
}
for (const x of [386,774]) line(x,23,x,253);
arrow(130,56,187,113,teal); arrow(254,56,197,113,teal);
dot(192,118,ink,6);
arrow(516,90,644,90,teal);arrow(644,90,516,90,teal);
line(909,143,1021,31,ink,6);
put('<path d="M909 31L1021 143" stroke="'+orange+'" stroke-width="5" stroke-dasharray="9 6"/>');
for(const [i,title] of ['Shared landing','Same edge','Interior crossing'].entries()){
  const x=[192,580,968][i];
  label(x,193,title,24,ink,700);
  label(x,229,['Both count. The point stops.','Count it once.','Reject the dashed edge.'][i],21,muted);
}
finish('contacts');
console.log((process.argv.includes('--check')?'Checked ':'Wrote ')+files.join(', '));
