// encaje: controlador del componente MAPA: lee #mapa-datos ({vistas: {esbozo?, todo}, vista, inicial}; nodos con su
//   docstring y su URL), dibuja con mapa.js la vista elegida, llena el panel, enlaza el esbozo (li[data-nodos]) y
//   cambia de vista con #mapa-vista («ver todo» / «solo el esbozo»). Tamaño natural; encoge hasta 70 % y luego desplaza.
(function () {
  'use strict';
  var $ = function (id) { return document.getElementById(id); };
  var bloque = $('mapa-datos'), svg = $('mapa');
  if (!bloque || !svg || !window.Mapa) return;
  var D = JSON.parse(bloque.textContent);
  var V, porId;
  var esc = function (s) { return String(s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); };

  function panel(id) {
    var n = porId.get(id);
    if (!n) return;
    var usa = V.aristas.filter(function (a) { return a[1] === id; }).map(function (a) { return a[0]; });
    var usan = V.aristas.filter(function (a) { return a[0] === id; }).map(function (a) { return a[1]; });
    var chip = function (i) { return '<button type="button" class="enl" data-n="' + esc(i) + '">' + esc(porId.get(i).etiqueta) + '</button>'; };
    var clase = n.clase.indexOf('mathlib') >= 0 ? 'Mathlib' : n.clase.indexOf('teorema') >= 0 ? 'the theorem · ✔ Lean'
      : n.clase.indexOf('def') >= 0 ? 'definition · ours · ✔ Lean' : 'lemma · ours · ✔ Lean';
    var enlace = n.url ? '<a href="' + esc(n.url) + '">' + (n.clase.indexOf('mathlib') >= 0 ? 'Mathlib docs' : 'source line') + ' ↗</a>' : '';
    $('panel').innerHTML = '<p class="pn-clase">' + clase + '</p><h3>' + esc(n.lean.split('.').pop()) + '</h3><code class="pn-lean">' +
      esc(n.lean) + '</code>' + (n.texto ? '<p>' + n.texto + '</p>' : '<p class="mut">No docstring.</p>') +
      (usa.length ? '<p class="pn-rel"><span>uses</span>' + usa.map(chip).join('') + '</p>' : '') +
      (usan.length ? '<p class="pn-rel"><span>used by</span>' + usan.map(chip).join('') + '</p>' : '') +
      '<p class="pn-enl">' + enlace + '</p>';
    $('panel').querySelectorAll('[data-n]').forEach(function (b) { b.addEventListener('click', function () { elegir(b.dataset.n); }); });
    document.querySelectorAll('[data-nodos]').forEach(function (p) { p.classList.toggle('activo', p.dataset.nodos.split(' ').indexOf(id) >= 0); });
  }
  function elegir(id) { if (porId.has(id)) { Mapa.elegir(svg, id); panel(id); } }

  // tamaño natural (texto a 13 px); si no cabe, se encoge hasta el 70 % y solo entonces se desplaza
  function dibujar(nombre) {
    V = D.vistas[nombre];
    porId = new Map(V.nodos.map(function (n) { return [n.id, n]; }));
    Mapa.dibujar(svg, V.nodos, V.aristas, { alElegir: panel });
    var vb = svg.getAttribute('viewBox').split(' ').map(Number);
    var caja = svg.parentElement, cs = getComputedStyle(caja);
    var util = caja.clientWidth - parseFloat(cs.paddingLeft) - parseFloat(cs.paddingRight);
    svg.style.width = (vb[2] <= util ? vb[2] : Math.max(util, vb[2] * 0.7)) + 'px';
    caja.scrollLeft = caja.scrollWidth;  // el teorema es la última capa: que se vea al abrir
    elegir(D.inicial);
  }

  document.querySelectorAll('[data-nodos]').forEach(function (p) {
    var ids = p.dataset.nodos.split(' ');
    p.addEventListener('click', function () { elegir(ids.filter(function (i) { return porId.has(i); })[0]); });
    p.addEventListener('pointerenter', function () {
      svg.classList.add('foco');
      svg.querySelectorAll('.mapa-nodo').forEach(function (g) { g.classList.toggle('vecino', ids.indexOf(g.dataset.id) >= 0); });
    });
    p.addEventListener('pointerleave', function () { elegir(svg.dataset.elegido); });
  });
  var boton = $('mapa-vista');
  if (boton) {
    var rotulo = boton.textContent;
    boton.addEventListener('click', function () {
      var otra = boton.dataset.otra;
      dibujar(otra);
      boton.dataset.otra = otra === 'todo' ? 'esbozo' : 'todo';
      boton.textContent = otra === 'todo' ? 'Back to the sketch' : rotulo;
      boton.classList.toggle('on', otra === 'todo');
    });
  }
  dibujar(D.vista);
})();
