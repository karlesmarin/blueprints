// encaje: mapa de dependencias de una prueba (estilo blueprint), SVG puro y sin bibliotecas. Con ≤ 20 nodos basta un
//   trazado por capas propio (capa = camino más largo desde las fuentes; orden dentro de la capa por baricentro de los
//   predecesores, dos pasadas): dagre/d3 serían ~100 kB para esto. Nodos 'propio' (lema del fichero, ✔ Lean) y
//   'mathlib' (borde discontinuo). Sin posiciones a mano: la misma función sirve para cualquier pieza (página estándar).
// Uso: Mapa.dibujar(svg, nodos[{id, etiqueta, sub, clase}], aristas[[de, a]], { alElegir(id) })  ·  Mapa.elegir(svg, id)
(function () {
  'use strict';
  const NS = 'http://www.w3.org/2000/svg';
  const el = (tag, at, padre) => {
    const e = document.createElementNS(NS, tag);
    for (const k in at) e.setAttribute(k, at[k]);
    if (padre) padre.appendChild(e);
    return e;
  };

  function trazar(nodos, aristas) {
    const pred = new Map(nodos.map(n => [n.id, []]));
    for (const [a, b] of aristas) pred.get(b).push(a);
    const capa = new Map();
    const hondo = id => {
      if (!capa.has(id)) { capa.set(id, 0); capa.set(id, Math.max(0, ...pred.get(id).map(p => hondo(p) + 1))); }
      return capa.get(id);
    };
    nodos.forEach(n => hondo(n.id));
    const ncapas = Math.max(...capa.values()) + 1;
    const cols = Array.from({ length: ncapas }, (_, k) => nodos.filter(n => capa.get(n.id) === k));
    const pos = new Map();
    for (let pasada = 0; pasada < 2; pasada++) {
      cols.forEach((col, k) => {
        if (k > 0) col.sort((a, b) => bari(a) - bari(b));
        col.forEach((n, i) => pos.set(n.id, i / Math.max(1, col.length - 1)));
      });
    }
    function bari(n) { const ps = pred.get(n.id); return ps.length ? ps.reduce((s, p) => s + (pos.get(p) ?? .5), 0) / ps.length : .5; }
    // medidas: ancho por columna según el texto más largo; alto común
    const GAP = 56, VGAP = 14;
    let x = 0, alto = 0;
    const anchoTexto = n => Math.max(n.etiqueta.length * 7.4, (n.sub || '').length * 6.4) + (n.clase.includes('propio') ? 44 : 26);
    cols.forEach(col => {
      const w = Math.max(...col.map(anchoTexto));
      col.forEach(n => { n.w = w; n.h = n.sub ? 48 : 36; n.x = x; });
      x += w + GAP;
      alto = Math.max(alto, col.reduce((s, n) => s + n.h + VGAP, -VGAP));
    });
    cols.forEach(col => {
      const h = col.reduce((s, n) => s + n.h + VGAP, -VGAP);
      let y = (alto - h) / 2;
      col.forEach(n => { n.y = y; y += n.h + VGAP; });
    });
    return { ancho: x - GAP, alto };
  }

  function dibujar(svg, nodos, aristas, op) {
    const { ancho, alto } = trazar(nodos, aristas);
    svg.innerHTML = '';
    svg.setAttribute('viewBox', `-2 -6 ${ancho + 4} ${alto + 12}`);
    const defs = el('defs', {}, svg);
    const m = el('marker', { id: 'punta', viewBox: '0 0 10 10', refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: 'auto-start-reverse' }, defs);
    el('path', { d: 'M0,1 L9,5 L0,9 z', class: 'mapa-punta' }, m);
    const porId = new Map(nodos.map(n => [n.id, n]));
    const gA = el('g', {}, svg);
    for (const [a, b, tipo] of aristas) {  // tipo opcional: 'indirecta' (a través de lemas no mostrados)
      const A = porId.get(a), B = porId.get(b);
      const x1 = A.x + A.w, y1 = A.y + A.h / 2, x2 = B.x - 3, y2 = B.y + B.h / 2, cx = (x1 + x2) / 2;
      el('path', { d: `M${x1},${y1} C${cx},${y1} ${cx},${y2} ${x2},${y2}`, class: 'mapa-arista' + (tipo ? ' ' + tipo : ''), 'data-de': a, 'data-a': b, 'marker-end': 'url(#punta)' }, gA);
    }
    for (const n of nodos) {
      const g = el('g', { class: `mapa-nodo ${n.clase}`, 'data-id': n.id, tabindex: 0, role: 'button', 'aria-label': n.etiqueta + (n.sub ? ` (${n.sub})` : '') }, svg);
      el('rect', { x: n.x, y: n.y, width: n.w, height: n.h, rx: 9, class: 'mapa-caja' }, g);
      el('text', { x: n.x + 12, y: n.y + (n.sub ? 20 : n.h / 2 + 4.5), class: 'mapa-et' }, g).textContent = n.etiqueta;
      if (n.sub) el('text', { x: n.x + 12, y: n.y + 36, class: 'mapa-sub' }, g).textContent = n.sub;
      if (n.clase.includes('propio')) el('text', { x: n.x + n.w - 10, y: n.y + 20, class: 'mapa-ins', 'text-anchor': 'end' }, g).textContent = '✔';
      const elegir = () => { marcar(svg, n.id); op.alElegir && op.alElegir(n.id); };
      g.addEventListener('click', elegir);
      g.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); elegir(); } });
      g.addEventListener('pointerenter', () => resaltar(svg, n.id));
      g.addEventListener('pointerleave', () => resaltar(svg, svg.dataset.elegido || null));
    }
  }

  function resaltar(svg, id) {
    const vec = new Set(id ? [id] : []);
    svg.querySelectorAll('.mapa-arista').forEach(a => {
      const on = !!id && (a.dataset.de === id || a.dataset.a === id);
      a.classList.toggle('on', on);
      if (on) { vec.add(a.dataset.de); vec.add(a.dataset.a); }
    });
    svg.classList.toggle('foco', !!id);
    svg.querySelectorAll('.mapa-nodo').forEach(g => g.classList.toggle('vecino', vec.has(g.dataset.id)));
  }
  function marcar(svg, id) {
    svg.dataset.elegido = id;
    svg.querySelectorAll('.mapa-nodo').forEach(g => g.classList.toggle('elegido', g.dataset.id === id));
    resaltar(svg, id);
  }

  window.Mapa = { dibujar, elegir: marcar, trazar };
})();
