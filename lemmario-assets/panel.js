// encaje: lemmario: PDFs made on demand and the side panel (Carles, 21-dic: «que el blueprint pdf, que ocupa mucho, se
// genere en el momento»; «que los elementos que se generen dinámicamente se puedan mostrar mientras esté en la página»).
// Everything shown is a copy of what the page already holds, the map's page or the paper's page. Nothing is stored.
(function () {
  if (window.lmPanel) return;
  var $$ = function (s, e) { return [].slice.call((e || document).querySelectorAll(s)); };
  var el = function (t, c, x) { var e = document.createElement(t); if (c) e.className = c; if (x) e.textContent = x; return e; };
  var css = el('style');
  css.textContent = [
    '#lm-panel{position:fixed;top:0;right:0;bottom:0;width:min(46vw,760px);background:#fff;color:#222;border-left:1px solid #b8c2cc;box-shadow:-4px 0 14px #0002;z-index:9000;display:flex;flex-direction:column}',
    '#lm-panel[hidden]{display:none}',
    '#lm-panel .barra{display:flex;flex-wrap:wrap;gap:6px;align-items:center;padding:8px 12px;border-bottom:1px solid #d5dae0;background:#f4f6f8}',
    '#lm-panel .barra b{flex:1 1 150px;font-size:15px}',
    '#lm-panel button,.lm-al-panel{font:13px/1.3 system-ui,sans-serif;padding:4px 10px;border:1px solid #b8c2cc;border-radius:4px;background:#fff;color:#17548c;cursor:pointer}',
    '#lm-panel button:hover,.lm-al-panel:hover{border-color:#17548c}#lm-panel button[aria-pressed=true]{background:#17548c;color:#fff}',
    '#lm-panel :focus-visible,.lm-al-panel:focus-visible{outline:2px solid #17548c;outline-offset:1px}',
    '#lm-panel .hoja{flex:1;overflow:auto;padding:14px 18px;position:relative}#lm-panel iframe{width:100%;height:100%;border:0}',
    '#lm-panel .hoja svg.lm-mapa{width:100%;height:auto;max-height:none}#lm-panel .hoja img{max-width:100%;height:auto}',
    '#lm-panel .lista{list-style:none;margin:8px 0;padding:0}#lm-panel .lista button{display:block;width:100%;text-align:left;margin:4px 0;padding:7px 10px}',
    '.lm-al-panel{margin-left:8px;padding:2px 8px}#lm-impreso{display:none}',
    '@media (min-width:1500px){html.lm-con-panel body{padding-right:min(46vw,760px);box-sizing:border-box}}',
    '@media (max-width:999px){#lm-panel{width:100%}}',
    '@media print{#lm-panel,.lm-al-panel,.mz-phone{display:none!important}html.lm-solo body>*:not(#lm-impreso){display:none!important}html.lm-solo #lm-impreso{display:block!important}#lm-impreso svg.lm-mapa{width:100%;height:auto}}'
  ].join('\n');
  document.head.append(css);

  // --- a PDF of the page, made by the browser --------------------------------------------------------------------
  function listo() {                                                    // formulas typeset and every image loaded
    var m = window.MathJax && MathJax.startup && MathJax.startup.promise || Promise.resolve();
    return m.then(function () { return Promise.all([].map.call(document.images, function (i) {
      i.loading = 'eager';
      return i.complete ? 0 : new Promise(function (r) { i.addEventListener('load', r); i.addEventListener('error', r); setTimeout(r, 15000); }); })); });
  }
  function imprimirComo(nombre, fin) {
    var t = document.title; document.title = nombre;
    addEventListener('afterprint', function () { document.title = t; if (fin) fin(); }, {once: true});
    if (!window.lmPanel.prueba) window.print();
  }
  $$('a[data-pdf-now]').forEach(function (a) {
    a.addEventListener('click', function (e) {
      e.preventDefault(); if (a.dataset.busy) return;
      var texto = a.textContent; a.dataset.busy = 1; a.textContent = 'Preparing the PDF…';
      var fin = function () { a.textContent = texto; delete a.dataset.busy; };
      listo().then(function () { imprimirComo(a.dataset.pdfNow, fin); }, fin);
    });
  });
  if (location.hash === '#pdf') { var hecho = $$('a[data-pdf-now]')[0]; if (hecho) hecho.click(); }
  // the map on paper is the whole map, whatever part of it is on screen
  $$('.mapa svg').forEach(function (g) {
    var v, w = parseFloat(g.getAttribute('width')), h = parseFloat(g.getAttribute('height'));
    if (!w || !h) return;
    addEventListener('beforeprint', function () { v = g.getAttribute('viewBox'); g.setAttribute('viewBox', '0 0 ' + w + ' ' + h); });
    addEventListener('afterprint', function () { if (v) g.setAttribute('viewBox', v); });
  });
  window.lmPanel = {listo: listo, imprimirComo: imprimirComo};

  // --- the panel, on the page of the statements -------------------------------------------------------------------
  var cajas = $$('[class$="_thmwrapper"],[class*="_thmwrapper "]').filter(function (c) { return c.querySelector('[class$="_thmheading"]'); })
    .concat($$('article.result'));                                      // los blueprints hechos a mano
  var nav = document.querySelector('header.pc-head nav, nav.pc-opts, nav.pc-links');
  if (!nav) return;
  var datos = document.getElementById('lm-barra-datos'), paginas = datos ? JSON.parse(datos.textContent).paginas : [];
  var hay = function (p) { return paginas.indexOf(p) >= 0 || !!document.querySelector('a[href="' + p + '"],a[href^="' + p + '#"]'); };
  var panel = el('aside'), barra = el('div', 'barra'), titulo = el('b'), hoja = el('div', 'hoja'), origen = null, turno = 0;
  panel.id = 'lm-panel'; panel.hidden = true; panel.setAttribute('aria-label', 'Panel');
  var boton = function (t, f) { var b = el('button', '', t); b.type = 'button'; b.onclick = f; return b; };
  var fijos = {};
  if (cajas.length) fijos.list = boton('Results', function () { mostrar('list'); });
  if (hay('mapa.html')) fijos.map = boton('Map', function () { mostrar('map'); });
  if (hay('pdf.html')) fijos.paper = boton('Paper', function () { mostrar('paper'); });
  var primero = Object.keys(fijos)[0];
  if (!primero) return;
  var guardar = boton('Save as PDF', imprimir);
  barra.append(titulo); for (var f in fijos) barra.append(fijos[f]); barra.append(guardar, boton('Close', cerrar));
  panel.append(barra, hoja); document.body.append(panel);

  // a copy of a statement and what follows it up to the next one, already typeset: no request
  function piezas(caja) {
    var v = [caja], h = caja.matches('article.result') ? {} : caja;
    while ((h = h.nextElementSibling) && !/thmwrapper/.test(h.className) && !/^H[12]$/.test(h.tagName)) v.push(h);
    return v.filter(function (e) { return !e.matches('.b-lab,script,.lean-check,.confianza,.lm-ficha'); }).map(function (e) {
      var c = e.cloneNode(true);
      $$('script,.b-lab,.thm_header_hidden_extras,.lm-act,.lm-al-panel,.lm-figslot,.lm-figform,.lm-figtoggle', c).forEach(function (x) { x.remove(); });
      [c].concat($$('[id]', c)).forEach(function (x) { x.removeAttribute('id'); });
      if (c.matches('details')) c.open = true;
      $$('details', c).forEach(function (d) { d.open = true; });
      $$('img', c).forEach(function (i) { i.style.display = ''; });
      $$('.proof_content', c).forEach(function (p) { p.style.display = 'block'; });
      return c;
    });
  }
  async function mostrar(que, dato) {
    var yo = ++turno, nuevo;
    if (panel.hidden) { origen = document.activeElement; panel.hidden = false; document.documentElement.classList.add('lm-con-panel'); }
    for (var k in fijos) fijos[k].setAttribute('aria-pressed', k === que);
    guardar.hidden = que === 'paper' || que === 'list';                 // the paper has its own download, in its viewer
    hoja.replaceChildren(el('p', '', 'Loading…'));
    try {
      if (que === 'list') {
        titulo.textContent = 'What do you want to see?';
        var ul = el('ul', 'lista');
        cajas.forEach(function (c) { var li = el('li'); li.append(boton(c.dataset.nombre + (c.dataset.titulo ? ' — ' + c.dataset.titulo : ''), function () { mostrar('statement', c); })); ul.append(li); });
        nuevo = [ul];
      } else if (que === 'statement') {
        titulo.textContent = dato.dataset.nombre; nuevo = piezas(dato);
      } else if (que === 'map') {
        titulo.textContent = 'Map of the results';
        var d = new DOMParser().parseFromString(await (await pedir('mapa.html')).text(), 'text/html'), g = d.querySelector('.mapa svg');
        if (!g) throw new Error('no map in this blueprint');
        g = document.importNode(g, true); g.setAttribute('class', 'lm-mapa'); ['style', 'width', 'height'].forEach(function (a) { g.removeAttribute(a); }); nuevo = [g];
      } else {
        titulo.textContent = 'The paper';
        var i = el('iframe'); i.title = 'The paper'; i.src = 'pdf.html#page=' + (dato || 1); nuevo = [i];
      }
      if (yo === turno) { hoja.replaceChildren.apply(hoja, nuevo); hoja.scrollTop = 0; }
    } catch (e) { if (yo === turno) hoja.replaceChildren(el('p', '', 'It could not be loaded (' + e.message + '). Press again to retry.')); }
  }
  async function pedir(u) {
    for (var i = 0; ; i++) {
      try { var r = await fetch(u); if (!r.ok) throw new Error('HTTP ' + r.status); return r; }
      catch (e) { if (i === 2) throw e; await new Promise(function (s) { setTimeout(s, 700); }); }
    }
  }
  function imprimir() {                                                 // only what the panel shows
    var c = el('div'), raiz = document.documentElement;
    c.id = 'lm-impreso'; c.append(el('h1', '', titulo.textContent)); hoja.childNodes.forEach(function (n) { c.append(n.cloneNode(true)); });
    document.body.append(c); raiz.classList.add('lm-solo');
    imprimirComo(titulo.textContent, function () { c.remove(); raiz.classList.remove('lm-solo'); });
  }
  function cerrar() { turno++; panel.hidden = true; hoja.replaceChildren(); document.documentElement.classList.remove('lm-con-panel'); if (origen) origen.focus(); }
  addEventListener('keydown', function (e) { if (e.key === 'Escape' && !panel.hidden) cerrar(); });

  cajas.forEach(function (caja) {
    var mano = caja.matches('article.result');
    var cab = mano ? caja.firstElementChild : caja.querySelector('[class$="_thmheading"]');
    var t = function (s) { var x = cab.querySelector('[class$="' + s + '"]'); return x ? x.textContent.trim() : ''; };
    var h = mano && caja.querySelector('.node-title,h2,h3,h4');
    caja.dataset.nombre = mano ? (h || cab).textContent.replace(/\s+/g, ' ').trim().slice(0, 90)
      : (t('_thmcaption') + ' ' + t('_thmlabel')).trim();
    var x = cab.querySelector('[class$="_thmtitle"]');                  // a title with formulas is left out of the list
    if (x && !x.querySelector('mjx-container,script') && !/[\\$]/.test(x.textContent)) caja.dataset.titulo = x.textContent.trim().replace(/^\((.*)\)$/, '$1');
    var b = boton('Open in panel', function () { mostrar('statement', caja); }); b.className = 'lm-al-panel';
    b.setAttribute('aria-label', 'Open ' + caja.dataset.nombre + ' in the panel'); cab.append(b);
    var p = cab.querySelector('a.pdfp'), n = p && /page=(\d+)/.exec(p.getAttribute('href'));
    if (n && fijos.paper) p.addEventListener('click', function (e) {    // beside the text where there is room for both
      if (e.ctrlKey || e.metaKey || e.shiftKey || innerWidth < 1000) return; e.preventDefault(); mostrar('paper', +n[1]); });
  });
  var abre = el('a', 'lm-abre-panel', '🗂 Panel'); abre.href = '#'; abre.title = 'See a result, the map or the paper beside the text, and save it as a PDF';
  abre.onclick = function (e) { e.preventDefault(); if (panel.hidden) mostrar(primero); else cerrar(); };
  var ayuda = nav.querySelector('.lm-help'); if (ayuda) nav.insertBefore(abre, ayuda); else nav.append(abre);
  // 22-dic (Carles: «que se despliegue y se esconda en panel lateral derecha... una pestaña vertical»): pantalla partida,
  // el blueprint a la izquierda y lo que se consulta a la derecha. Sale donde ya está la barra única (piloto).
  function pestana() {
    if (!document.querySelector('script[src$="lemmario-assets/barra.js"]')) return;
    var hoja2 = el('style');
    hoja2.textContent = [
      'html.lm-lateral{--lm-ancho:min(42vw,760px)}',
      'html.lm-lateral #lm-panel{width:var(--lm-ancho);top:var(--lm-arriba,0px)}',
      '.lm-pestana{position:fixed;top:50%;right:0;transform:translateY(-50%);writing-mode:vertical-rl;z-index:10000;padding:16px 7px;font:600 14px/1.2 system-ui,sans-serif;letter-spacing:.04em;color:#fff;text-shadow:1px 2px 0 #000c;background:linear-gradient(90deg,#3a7fbd,#17548c 60%,#10426f);border:1px solid #ffffff80;border-right:0;border-radius:9px 0 0 9px;box-shadow:-3px 0 10px #0003;cursor:pointer}',
      '.lm-pestana:hover{background:#1f6bb0}.lm-pestana:focus-visible{outline:2px solid #ffd86b}',
      '@media (min-width:900px){html.lm-lateral.lm-con-panel body{padding-right:0}html.lm-lateral.lm-con-panel .wrapper{padding-right:var(--lm-ancho);box-sizing:border-box}html.lm-lateral.lm-con-panel .lm-pestana{right:var(--lm-ancho)}}',
      '@media (max-width:899px){html.lm-lateral #lm-panel{width:calc(100% - 32px)}html.lm-lateral.lm-con-panel .lm-pestana{right:calc(100% - 32px)}}',
      '@media print{.lm-pestana{display:none!important}}',
      'html.lm-sin-izq nav.toc{display:none!important}',
      // sin .wrapper (hechos a mano): se estrecha todo menos la cabecera, que no se mueve
      '@media (min-width:900px){html.lm-lateral.lm-con-panel body:not(:has(.wrapper))>:not(header):not(#lm-panel):not(.lm-pestana){margin-right:var(--lm-ancho)}}',
      '@media (min-width:900px){html.lm-lateral.lm-con-panel .content{padding-left:8px;padding-right:8px}html.lm-lateral.lm-con-panel .content-wrapper{margin-left:0;margin-right:0;max-width:100%}}'
    ].join('\n');
    document.head.append(hoja2);
    document.documentElement.classList.add('lm-lateral');
    var cabecera = document.querySelector('body > header');       // la cabecera se queda arriba, entera
    function medir() { document.documentElement.style.setProperty('--lm-arriba', (cabecera ? Math.max(0, cabecera.getBoundingClientRect().bottom) : 0) + 'px'); }
    medir(); addEventListener('resize', medir);
    if (cabecera && window.ResizeObserver) new ResizeObserver(medir).observe(cabecera);
    var p = el('button', 'lm-pestana', '🗂 Panel');
    p.type = 'button'; p.title = 'Open or hide the side panel'; p.setAttribute('aria-expanded', 'false');
    p.onclick = function () { abre.onclick({preventDefault: function () {}}); };
    // 22-dic (Carles: «que cuando despliegue que se cierre el izquierdo»): la columna de la izquierda, propia y la de la
    // portada (mismo origen), se esconde mientras el panel está abierto; su botón ☰ la trae de vuelta
    function izquierda(cerrar) {
      var raices = [document.documentElement];
      try { if (parent !== window) raices.push(parent.document.documentElement); } catch (e) {}
      raices.forEach(function (r) { r.classList.toggle('lm-sin-izq', cerrar && innerWidth >= 900 - (r === document.documentElement ? 0 : 300)); });
    }
    addEventListener('pagehide', function () { izquierda(false); });
    document.addEventListener('click', function (e) { if (e.target.closest('.toc-toggle')) izquierda(false); });
    new MutationObserver(function () { izquierda(!panel.hidden); p.setAttribute('aria-expanded', String(!panel.hidden)); p.textContent = panel.hidden ? '🗂 Panel' : '▸ Hide'; })
      .observe(panel, {attributes: true, attributeFilter: ['hidden']});
    document.body.append(p);
  }
  if (document.readyState === 'complete') pestana(); else addEventListener('load', pestana);
  Object.assign(window.lmPanel, {mostrar: mostrar, cerrar: cerrar, imprimir: imprimir});
})();
