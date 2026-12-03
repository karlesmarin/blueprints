// encaje: controlador del mapa de la prueba en una ficha de la vitrina: lee #mapa-datos (nodos y aristas extraídos de
//   Lean por excovery.vitrina_grafo, ya con su docstring y su URL de línea), dibuja con mapa.js, llena el panel y
//   enlaza el esbozo (li[data-nodos]). Versión de lab_legendre/comun/pieza.js sin rótulos de idioma ni calculadora.
(function () {
  'use strict';
  var $ = function (id) { return document.getElementById(id); };
  var bloque = $('mapa-datos'), svg = $('mapa');
  if (!bloque || !svg || !window.Mapa) return;
  var D = JSON.parse(bloque.textContent);
  var porId = new Map(D.nodos.map(function (n) { return [n.id, n]; }));
  var esc = function (s) { return String(s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); };

  function panel(id) {
    var n = porId.get(id);
    if (!n) return;
    var usa = D.aristas.filter(function (a) { return a[1] === id; }).map(function (a) { return a[0]; });
    var usan = D.aristas.filter(function (a) { return a[0] === id; }).map(function (a) { return a[1]; });
    var chip = function (i) { return '<button type="button" class="enl" data-n="' + esc(i) + '">' + esc(porId.get(i).etiqueta) + '</button>'; };
    var clase = n.clase.indexOf('mathlib') >= 0 ? 'Mathlib' : (n.clase.indexOf('def') >= 0 ? 'definition · ours · ✔ Lean' : 'lemma · ours · ✔ Lean');
    var enlace = n.url ? '<a href="' + esc(n.url) + '">' + (n.clase.indexOf('mathlib') >= 0 ? 'Mathlib docs' : 'source line') + ' ↗</a>' : '';
    $('panel').innerHTML = '<p class="pn-clase">' + clase + '</p><h3>' + esc(n.lean.split('.').pop()) + '</h3><code class="pn-lean">' +
      esc(n.lean) + '</code>' + (n.texto ? '<p>' + n.texto + '</p>' : '<p class="mut">No docstring.</p>') +
      (usa.length ? '<p class="pn-rel"><span>uses</span>' + usa.map(chip).join('') + '</p>' : '') +
      (usan.length ? '<p class="pn-rel"><span>used by</span>' + usan.map(chip).join('') + '</p>' : '') +
      '<p class="pn-enl">' + enlace + '</p>';
    $('panel').querySelectorAll('[data-n]').forEach(function (b) { b.addEventListener('click', function () { elegir(b.dataset.n); }); });
    document.querySelectorAll('[data-nodos]').forEach(function (p) { p.classList.toggle('activo', p.dataset.nodos.split(' ').indexOf(id) >= 0); });
  }
  function elegir(id) { Mapa.elegir(svg, id); panel(id); }
  Mapa.dibujar(svg, D.nodos, D.aristas, { alElegir: panel });
  // tamaño natural (texto a 13 px): ni encoger un mapa ancho hasta lo ilegible ni agrandar uno de una caja;
  // si no cabe, la caja se desplaza en horizontal
  // si no cabe, se encoge hasta el 70 % (texto de 13 px → 9 px, aún legible) y solo entonces se desplaza
  var vb = svg.getAttribute('viewBox').split(' ').map(Number);
  var caja = svg.parentElement, cs = getComputedStyle(caja);
  var util = caja.clientWidth - parseFloat(cs.paddingLeft) - parseFloat(cs.paddingRight);
  svg.style.width = (vb[2] <= util ? vb[2] : Math.max(util, vb[2] * 0.7)) + 'px';
  caja.scrollLeft = caja.scrollWidth;  // el teorema es la última capa: que se vea al abrir
  document.querySelectorAll('[data-nodos]').forEach(function (p) {
    var ids = p.dataset.nodos.split(' ');
    p.addEventListener('click', function () { elegir(ids[0]); });
    p.addEventListener('pointerenter', function () {
      svg.classList.add('foco');
      svg.querySelectorAll('.mapa-nodo').forEach(function (g) { g.classList.toggle('vecino', ids.indexOf(g.dataset.id) >= 0); });
    });
    p.addEventListener('pointerleave', function () { elegir(svg.dataset.elegido); });
  });
  elegir(D.inicial);
})();
