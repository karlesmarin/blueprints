// encaje: lemmario: la maquetación de ghu-x (el modelo, Carles 22-dic) sobre las páginas de la plantilla plasTeX:
// resultados plegados a una línea, catálogo «All N results» con buscador y mapa plegado. No regenera contenido:
// mueve lo que la página ya tiene. Sin este fichero la página se ve como antes.
(function () {
  if (window.lmModelo) return;
  window.lmModelo = true;
  var $$ = function (s, e) { return [].slice.call((e || document).querySelectorAll(s)); };
  var el = function (t, c, x) { var e = document.createElement(t); if (c) e.className = c; if (x) e.textContent = x; return e; };
  var ICONO = {theorem: '📐', proposition: '🧩', corollary: '💡', lemma: '🔎'};
  var CSS = [
    'details.lm-res{margin:11px 0;border:1px solid #d1dfeb;border-radius:9px;background:linear-gradient(180deg,#fff,#f8fbfd);box-shadow:inset 0 1px 0 #fff,0 2px 0 #d9e5ef,0 5px 12px rgba(22,54,87,.08)}',
    'details.lm-res>summary{cursor:pointer;padding:11px 16px;font:400 16px/1.4 system-ui,sans-serif;color:#2b3a4a}',
    'details.lm-res>summary b{color:#17548c}details.lm-res[open]>summary{border-bottom:1px solid #d3dde8}',
    'details.lm-res>.lm-cuerpo{padding:4px 14px 12px}',
    '.lm-chip{display:inline-block;margin-left:8px;padding:0 8px;font-size:12px;border:1px solid #b8c2cc;border-radius:4px;color:#556}',
    '.lm-chip.lean{color:#11694a;border-color:#11a06a;background:#e8f7ef}.lm-chip.isa{color:#17548c;border-color:#17548c;background:#eaf2fb}',
    '.lm-chip.prog{color:#2c5d9b;border-color:#9ab6dd;background:#eef4fc}',
    '.lm-catalogo{margin:22px 0;padding:18px 24px;background:#fff;border-radius:12px;box-shadow:inset 0 1px 0 rgba(255,255,255,.55),0 1px 2px rgba(15,23,42,.08),0 4px 10px rgba(15,23,42,.08),0 12px 24px -12px rgba(15,23,42,.18)}',
    '.lm-catalogo h2{margin:.2em 0 .6em}.lm-catalogo .filtros{display:flex;flex-wrap:wrap;gap:8px;margin-bottom:10px}',
    '.lm-catalogo input,.lm-catalogo select{font:14px system-ui,sans-serif;padding:6px 9px;border:1px solid #b8c2cc;border-radius:5px}',
    '.lm-catalogo input{flex:1 1 220px}.lm-catalogo ul{list-style:none;margin:0;padding:0}.lm-catalogo li{margin:5px 0}',
    '.lm-catalogo li a{text-decoration:none;font:15px system-ui,sans-serif}'
  ].join('');

  function etiquetas(piezas) {                          // lo que dicen las cajas de comprobación de la propia página
    var t = piezas.map(function (p) { return p.textContent; }).join(' '), v = [];
    var parte = /(Lean|Isabelle) · [^·]{0,20}· part|Covers:\s*part|only part of the statement/i.test(t);
    [['Lean', 'lean'], ['Isabelle', 'isa']].forEach(function (s) {
      if (new RegExp(s[0] + ' · ours|Formalized:\\s*' + s[0]).test(t)) v.push([s[1], (parte ? '◐ ' : '✓ ') + s[0] + (parte ? ' · part' : '')]);
    });
    if (piezas.some(function (p) { return p.matches('.b-lab') || p.querySelector('.b-lab'); })) v.push(['prog', '▣ Program']);
    return v;
  }

  function plegar() {
    var cajas = $$('[class$="_thmwrapper"],[class*="_thmwrapper "]').filter(function (c) { return c.querySelector('[class$="_thmheading"]'); });
    return cajas.map(function (caja) {
      var cab = caja.querySelector('[class$="_thmheading"]');
      var t = function (s) { var x = cab.querySelector('[class$="' + s + '"]'); return x ? x.textContent.trim() : ''; };
      var tipo = t('_thmcaption'), nombre = (tipo + ' ' + t('_thmlabel')).trim(), titulo = t('_thmtitle').replace(/^\((.*)\)$/, '$1');
      var piezas = [caja], h = caja;
      while ((h = h.nextElementSibling) && !/thmwrapper/.test(h.className) && !/^H[1-4]$/.test(h.tagName)) piezas.push(h);
      var d = el('details', 'lm-res'), s = el('summary'), cuerpo = el('div', 'lm-cuerpo');
      s.append((ICONO[tipo.toLowerCase()] || '▫') + ' ', el('b', '', nombre));
      var x = cab.querySelector('[class$="_thmtitle"]');       // el título se copia ya compuesto, con sus fórmulas
      if (titulo && x) { var copia = x.cloneNode(true); copia.removeAttribute('class'); s.append(' · ', copia); }
      var chips = etiquetas(piezas);
      chips.forEach(function (c) { s.append(el('span', 'lm-chip ' + c[0], c[1])); });
      caja.before(d); d.append(s, cuerpo); piezas.forEach(function (p) { cuerpo.append(p); });
      d.id = 'lm-res-' + (caja.id || nombre.replace(/\W+/g, '-'));
      return {d: d, tipo: tipo, texto: nombre + (titulo ? ' · ' + titulo : ''), chips: chips};
    });
  }

  function catalogo(res) {
    var primera = document.querySelector('.content h1, .content section, .content .main-text > *');
    var donde = res[0] && res[0].d.closest('section, .chapter, .main-text') || primera;
    if (!donde || res.length < 2) return;
    var c = el('div', 'lm-catalogo'), f = el('div', 'filtros'), busca = el('input'), tipo = el('select'), ul = el('ul');
    busca.type = 'search'; busca.placeholder = 'Number or topic'; busca.setAttribute('aria-label', 'Search the results');
    tipo.append(el('option', '', 'All types'));
    res.map(function (r) { return r.tipo; }).filter(function (v, i, a) { return v && a.indexOf(v) === i; })
      .forEach(function (v) { tipo.append(el('option', '', v)); });
    res.forEach(function (r) {
      var li = el('li'), a = el('a', '', (ICONO[r.tipo.toLowerCase()] || '▫') + ' ' + r.texto); a.href = '#' + r.d.id;
      r.chips.forEach(function (k) { a.append(el('span', 'lm-chip ' + k[0], k[1])); });
      li.append(a); ul.append(li); r.li = li;
    });
    function filtra() {
      var q = busca.value.toLowerCase();
      res.forEach(function (r) { r.li.hidden = !!(q && r.texto.toLowerCase().indexOf(q) < 0) || (tipo.selectedIndex > 0 && r.tipo !== tipo.value); });
    }
    busca.oninput = filtra; tipo.onchange = filtra;
    f.append(busca, tipo); c.append(el('h2', '', 'All ' + res.length + ' results'), f, ul);
    donde.before(c);
  }

  function abrir() {                                    // un enlace a algo plegado lo despliega
    var x; try { x = location.hash && document.getElementById(decodeURIComponent(location.hash.slice(1))); } catch (e) {}
    if (!x) return;
    for (var d = x; d; d = d.parentElement) if (d.tagName === 'DETAILS') d.open = true;
    if (x.matches('[class*="_thmwrapper"]')) x.closest('details').open = true;
    x.scrollIntoView();
  }

  function montar() {
    var hoja = el('style', '', CSS); document.head.append(hoja);
    $$('details').forEach(function (d) { if (/Map of the results/.test((d.querySelector('summary') || d).textContent.slice(0, 60))) d.open = false; });
    var res = plegar();
    catalogo(res);
    addEventListener('hashchange', abrir); abrir();
  }
  if (document.readyState === 'complete') montar(); else addEventListener('load', montar);
})();
