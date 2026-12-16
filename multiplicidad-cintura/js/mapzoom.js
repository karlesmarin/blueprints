/* Lemmario: zoom, pan, full screen, sections and dependency highlight for the map of the results (Graphviz SVG).
   Works on every "div.mapa" of the page; no external library. The map stays generated from the data: this only changes
   the view. */
(function () {
  function init(box) {
    var svg = box.querySelector('svg');
    if (!svg || box.dataset.zoom || !box.clientWidth) return;
    box.dataset.zoom = '1';
    var vb0 = (svg.getAttribute('viewBox') || '').split(/[\s,]+/).map(Number);
    if (vb0.length !== 4 || !vb0[2]) {
      var bb = svg.getBBox(); vb0 = [bb.x, bb.y, bb.width, bb.height];
    }
    // --- controls -------------------------------------------------------------------------------------------
    var bar = document.createElement('div');
    bar.className = 'mz-bar';
    bar.innerHTML = '<button data-a="in" title="zoom in">＋</button><button data-a="out" title="zoom out">−</button>' +
      '<button data-a="fit" title="whole map">⟲</button><button data-a="full" title="full screen">⛶</button>' +
      '<a class="mz-svg" title="download the map as SVG">⤓ SVG</a><span class="mz-help">wheel or pinch: zoom · drag: move' +
      ' · hover a box: what it uses and what uses it</span><span class="mz-secs"></span>';
    box.parentNode.insertBefore(bar, box);
    var blob = new Blob([new XMLSerializer().serializeToString(svg)], {type: 'image/svg+xml'});
    var dl = bar.querySelector('.mz-svg'); dl.href = URL.createObjectURL(blob); dl.download = 'map.svg';

/* Claude Opus 5.5, agente de blueprint. Ducci III: port del constructor y del estilo de GHU X (Codex GPT-6). Sin publicación ni certificación integral. */
/* © 2026 Carles Marín. Native scroll areas for both Lemmario maps.
   This block runs inside init(box), after the original controls and SVG export.
   Viewport clipping is handled by the browser. The full graph keeps its viewBox. */
    const surface=document.createElement("div");
    surface.className="map-surface";
    box.append(surface);
    surface.append(svg);
    box.setAttribute("role","region");
    box.setAttribute("aria-label","Scrollable dependency map");
    box.tabIndex=0;
    svg.style.cssText="display:block; min-width:0; max-width:none; touch-action:none; cursor:grab;";
    svg.setAttribute('viewBox',vb0.join(" "));
    const indicator=document.createElement("output");
    indicator.className="map-percent";
    indicator.setAttribute("aria-live","polite");
    bar.querySelector('[data-a="out"]').after(indicator);
    const original=document.createElement("button");
    original.textContent="100%";
    original.dataset.a="reset";
    original.title="Actual size";
    indicator.after(original);
    bar.querySelector('.mz-help').textContent="Scroll or drag to move · Ctrl+wheel or pinch to zoom · ⟲ fits the whole map";
    let level=1, strategy="initial", selection=null, drag=null, moved=false;
    const clamp=(n,lo,hi)=>Math.max(lo,Math.min(hi,n));
    const size=()=>[box.clientWidth,box.clientHeight];
    function center(){
      const b=box.getBoundingClientRect();
      return [b.left+box.clientLeft+box.clientWidth/2,b.top+box.clientTop+box.clientHeight/2];
    }
    function position(x,y) {
      const r=svg.getBoundingClientRect();
      return [(x-r.left)/r.width,(y-r.top)/r.height];
    }
    function place(point,anchor) {
      const r=svg.getBoundingClientRect();
      box.scrollLeft+=r.left+r.width*point[0]-anchor[0];
      box.scrollTop+=r.top+r.height*point[1]-anchor[1];
    }
    function dimension(scale) {
      level=clamp(scale,.03,8);
      svg.style.width=Math.max(1,Math.floor(vb0[2]*level))+"px";
      svg.style.height=Math.max(1,Math.floor(vb0[3]*level))+"px";
      indicator.textContent=Math.round(100*level)+"%";
      box.dataset.scale=level.toFixed(6);
    }
    function choose(kind,group=null){
      strategy=kind;
      selection=group;
      box.dataset.view=kind;
    }
    function fit(){
      choose("fit");
      dimension(.03);
      const [w,h]=size();
      dimension(Math.min((w-2)/vb0[2],(h-2)/vb0[3]));
      box.scrollTo(0,0);
    }
    function initial(){
      choose("initial");
      dimension(.03);
      dimension(clamp((box.clientWidth-2)/vb0[2],.93,1.35));
      if(box.scrollWidth>box.clientWidth && box.clientWidth/vb0[2]>.93){
        dimension((box.clientWidth-2)/vb0[2]);
      }
      box.scrollTo(0,0);
    }
    function zoomTo(scale,anchor) {
      const point=position(...(anchor||center()));
      if(scale<Math.min(box.clientWidth/vb0[2],box.clientHeight/vb0[3]))return fit();
      choose("free");
      dimension(scale);
      place(point,anchor||center());
    }
    function section(group) {
      const r=group.getBoundingClientRect();
      if(!r.width||!r.height)return;
      const point=position(r.left+r.width/2,r.top+r.height/2);
      const next=Math.min((box.clientWidth-38)*level/r.width,(box.clientHeight-36)*level/r.height);
      choose("section",group);
      dimension(Math.min(3.2,next));
      place(point,center());
    }
    function reveal(){
      if(document.fullscreenElement)return;
      const view=box.closest(".content");
      if(!view||!box.clientWidth)return;
      const vr=view.getBoundingClientRect();
      const top=bar.getBoundingClientRect().top, bottom=box.getBoundingClientRect().bottom;
      if(top<vr.top+5 || bottom>Math.min(vr.bottom-6,window.innerHeight-45)){
        view.scrollTop+=top-vr.top-8;
      }
    }
    function barSize(){
      if(box.clientWidth)box.style.setProperty("--bar-size",Math.ceil(bar.getBoundingClientRect().height)+"px");
    }
    barSize();
    new ResizeObserver(barSize).observe(bar);
    // A mobile browser may consume the first synthetic click after a drag. A deliberate
    // touch on a control should still act once, including immediately after a pinch.
    let press=null, handled=null;
    bar.addEventListener("pointerdown",e=>{
      const button=e.target.closest("button");
      press=e.pointerType==="touch"&&button?{button,id:e.pointerId,x:e.clientX,y:e.clientY}:null;
    });
    bar.addEventListener("pointercancel",()=>{press=null});
    bar.addEventListener("pointerup",e=>{
      const tap=press;
      press=null;
      if(!tap || tap.id!==e.pointerId || Math.hypot(e.clientX-tap.x,e.clientY-tap.y)>6)return;
      handled={button:tap.button,at:performance.now()};
      tap.button.click();
      if(tap.button.dataset.a!=="full")reveal();
    });
    bar.addEventListener("click",e=>{
      if(e.isTrusted && e.detail>0 && handled && e.target.closest("button")===handled.button
          && performance.now()-handled.at<500 && e.sourceCapabilities?.firesTouchEvents!==false) {
        e.preventDefault();e.stopImmediatePropagation();handled=null;
      }
    },true);
    bar.addEventListener("click",event=>{
      const button=event.target.closest('button');
      if(!button)return;
      const a=button.dataset.a;
      if(a!=="full" && event.isTrusted)reveal();
      if(a==="fit")fit();
      else if(a==="reset")zoomTo(1);
      else if(a==="in")zoomTo(level*1.35);
      else if(a==="out")zoomTo(level/1.35);
      else if(a==="full"){
        const host=box.parentNode;
        if(document.fullscreenElement)document.exitFullscreen();
        else if(host.requestFullscreen)host.requestFullscreen();
      }else if(button.dataset.sec){
        const group=svg.querySelector("#"+CSS.escape(button.dataset.sec));
        if(group)section(group);
      }
    });
    box.addEventListener("wheel",e=>{
      if(!e.ctrlKey&&!e.metaKey)return;
      e.preventDefault();
      zoomTo(level*Math.exp(-clamp(e.deltaY,-150,150)*.0025),[e.clientX,e.clientY]);
    },{passive:false});
    box.addEventListener("keydown",e=>{
      if(e.key==="+"||e.key==="=")zoomTo(level*1.35);
      else if(e.key==="-")zoomTo(level/1.35);
      else if(e.key==="0")fit();
      else if(e.key==="Home")box.scrollTo(0,0);
      else if(e.key==="End")box.scrollTo(box.scrollWidth,box.scrollHeight);
      else return;
      e.preventDefault();
    });
    const active=new Map();
    function gesture(){
      const [a,b]=Array.from(active.values());
      if(!a){drag=null;svg.style.cursor="grab";return}
      if(!b){drag={start:a,left:box.scrollLeft,top:box.scrollTop};return}
      const center=[(a[0]+b[0])/2,(a[1]+b[1])/2];
      drag={gap:Math.hypot(a[0]-b[0],a[1]-b[1]),level,point:position(...center)};
    }
    svg.addEventListener("pointerdown",e=>{
      if(e.button!==0)return;
      if(!active.size)moved=false;
      active.set(e.pointerId,[e.clientX,e.clientY]);
      gesture();
      svg.style.cursor="grabbing";
    });
    window.addEventListener("pointermove",e=>{
      if(!active.has(e.pointerId)||!drag)return;
      active.set(e.pointerId,[e.clientX,e.clientY]);
      const [a,b]=Array.from(active.values());
      if(b){
        const gap=Math.hypot(a[0]-b[0],a[1]-b[1]);
        if(gap>0&&drag.gap>0){
          choose("free");
          dimension(Math.max(Math.min((box.clientWidth-2)/vb0[2],(box.clientHeight-2)/vb0[3]),drag.level*gap/drag.gap));
          place(drag.point,[(a[0]+b[0])/2,(a[1]+b[1])/2]);
        }
        moved=true;
      }else{
        const dx=a[0]-drag.start[0],dy=a[1]-drag.start[1];
        if(Math.hypot(dx,dy)>3)moved=true;
        if(moved)box.scrollTo(drag.left-dx,drag.top-dy);
      }
    });
    function release(e){
      if(active.delete(e.pointerId))gesture();
    }
    window.addEventListener("pointerup",release);
    window.addEventListener("pointercancel",release);
    window.addEventListener("blur",()=>{active.clear();gesture()});
    svg.addEventListener("click",event=>{
      if(moved&&event.detail!==0){event.preventDefault();event.stopPropagation()}
    },true);
    initial();
    let before=box.getBoundingClientRect();
    new ResizeObserver(()=>{
      const now=box.getBoundingClientRect();
      if(now.width===before.width&&now.height===before.height)return;
      if(now.width>0){
        if(strategy==="fit")fit();
        else if(strategy==="initial")initial();
        else if(strategy==="section"&&selection)section(selection);
        else if(before.width>0){
          box.scrollLeft+=(before.width-now.width)/2;
          box.scrollTop+=(before.height-now.height)/2;
        }
      }
      before=now;
    }).observe(box,{box:"border-box"});

    // --- sections: one button per cluster -------------------------------------------------------------------
    var secs = bar.querySelector('.mz-secs');
    svg.querySelectorAll('g.cluster').forEach(function (g, i) {
      if (!g.id) g.id = 'mz-cluster-' + i;
      var t = g.querySelector('text');
      var name = t ? t.textContent.trim() : ('section ' + (i + 1));
      var b = document.createElement('button'); b.textContent = name; b.dataset.sec = g.id; b.title = 'zoom to ' + name;
      secs.appendChild(b);
    });

    // a link «mapa.html#sec=3» opens the map zoomed on the third section
    var hs = /sec=(\d+)/.exec(location.hash);
    if (hs) { var bt = secs.querySelectorAll('button')[Number(hs[1]) - 1]; if (bt) bt.click(); }

    // --- dependency highlight -------------------------------------------------------------------------------
    var nodes = {}, edges = [];
    svg.querySelectorAll('g.node').forEach(function (g) {
      var t = g.querySelector('title'); if (t) nodes[t.textContent.trim()] = g;
    });
    svg.querySelectorAll('g.edge').forEach(function (g) {
      var t = g.querySelector('title'); if (!t) return;
      var m = t.textContent.split('->'); if (m.length === 2) edges.push({a: m[0].trim(), b: m[1].trim(), g: g});
    });
    function light(id) {
      var keep = {}; keep[id] = 1;
      edges.forEach(function (e) {
        var on = e.a === id || e.b === id;
        e.g.classList.toggle('mz-dim', !on); e.g.classList.toggle('mz-on', on);
        if (on) { keep[e.a] = 1; keep[e.b] = 1; }
      });
      Object.keys(nodes).forEach(function (k) { nodes[k].classList.toggle('mz-dim', !keep[k]); });
    }
    function clear() {
      edges.forEach(function (e) { e.g.classList.remove('mz-dim', 'mz-on'); });
      Object.keys(nodes).forEach(function (k) { nodes[k].classList.remove('mz-dim'); });
    }
    Object.keys(nodes).forEach(function (k) {
      nodes[k].addEventListener('mouseenter', function () { if (!drag) light(k); });
      nodes[k].addEventListener('mouseleave', clear);
    });
  }

  var css = document.createElement('style');
  css.textContent = '.mz-bar{display:flex;flex-wrap:wrap;gap:.3em;align-items:center;margin:.4em 0;font:13px Arial,sans-serif}' +
    '.mz-bar button,.mz-bar a{font:13px Arial,sans-serif;border:1px solid #9fb7cf;background:#fff;border-radius:4px;' +
    'padding:.15em .6em;cursor:pointer;color:#222;text-decoration:none}.mz-bar button:hover,.mz-bar a:hover{background:#e3edf7}' +
    '.mz-help{color:#666;font-size:12px;margin:0 .4em}.mz-secs{display:flex;flex-wrap:wrap;gap:.3em;width:100%}' +
    '.mz-phone{font-size:13px;color:#456;background:#eef4fa;border:1px solid #c9d6e3;border-radius:6px;' +
    'padding:.3em .6em;margin:.3em 0}@media (max-width:700px){.mz-help{display:none}}' +
    '.mz-secs button{font-size:12px;background:#f5f8fc}' +
    'g.mz-dim{opacity:.12;transition:opacity .15s}g.edge.mz-on path{stroke-width:2.2}g.edge.mz-on polygon{stroke-width:2}' +
    'g.edge.lm-aux{opacity:.18}g.edge.lm-aux.mz-on{opacity:1}' +
    ':fullscreen{background:#fff;padding:.6em;overflow:auto}';
  document.head.appendChild(css);
  function all() { document.querySelectorAll('div.mapa').forEach(init); }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', all); else all();
  // the map in the overview sits in a <details>: initialise it when it is opened (getBBox needs it visible)
  document.addEventListener('toggle', function (e) { if (e.target.open) all(); }, true);
})();
