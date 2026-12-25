// encaje: lemmario: UNA sola barra de botones para todas las vistas de un blueprint y para la portada (Carles, 22-dic:
// «unifica una plantilla para todos, o aparece o no aparece el boton según se necesite... json con datos»).
// la PLANTILLA (qué botones y en qué orden) está aquí; los DATOS de cada paper, en JSON dentro de sus páginas
// (#lm-barra-datos, los pone lemmario/barra.py; dentro de la página para que sirva también abierta desde el disco).
(function () {
  if (window.lmBarra) return;
  var ATLAS = 'https://karlesmarin.github.io/blueprints/';
  // [clave, texto, página que enlaza] o [clave, null, selector del botón que ya trae la página (sale si lo trae)]
  var CONOCIDO = /^(\.\.\/)?(index\.html(\?tour=0)?|completo\/index\.html|tour\.html|mapa\.html|pdf\.html|dep_graph_document\.html|referee\.html|guide\.html|https:\/\/karlesmarin\.github\.io\/blueprints\/?|https:\/\/doi\.org\/.*)$/;
  var PLANTILLA = [
    ['atlas', '🏛️ Atlas'],
    ['blueprint', '📘 Blueprint', 'index.html'],
    ['completo', '📖 Complete', 'completo/index.html'],
    ['tour', null, 'a.lm-tourbtn, a[href$="index.html?tour=0"]'],
    ['vista', null, 'button[data-v], span.pc-views'],
    ['pantallas', '📱 In 5 screens', 'tour.html'],
    ['mapa', '🗺️ Map', 'mapa.html'],
    ['pdf', '📕 PDF', 'pdf.html'],
    ['grafo', '🕸️ Graph', 'dep_graph_document.html'],
    ['referee', '🔎 Referee', 'referee.html'],
    ['lab3d', '◇ Lab 3D'],
    ['record', '🔗 Record'],
    ['panel', null, 'a.lm-abre-panel'],
    ['descarga', null, 'a[data-pdf-now], a#pdfdl, a[href$="blueprint.pdf"], a[href$="mapa.pdf"], a[href$="pdf_blueprint.html"], a[href$="pdf_mapa.html"]'],
    ['guia', null, 'header a[href$="como.html"]'],
    ['ayuda', '❓ How to use', 'guide.html']
  ];

  // nav: dónde se pinta · d: datos del paper · base: carpeta del paper · pagina: vista actual · origen: documento que
  // tiene los botones con comportamiento (el propio, o el del marco en la portada) · destino: target de los enlaces
  function pintar(nav, d, base, pagina, origen, destino) {
    var doc = nav.ownerDocument, propio = origen === doc, nodos = [];
    function enlace(texto, href, fuera) {
      var a = doc.createElement('a');
      a.href = href; a.textContent = texto;
      if (fuera) { a.target = '_blank'; a.rel = 'noopener'; } else if (destino) { a.target = destino; }
      return a;
    }
    function eco(orig) {                              // en la portada: repite el botón de la página y pulsa el suyo
      var a = doc.createElement('a');
      a.textContent = orig.textContent; a.title = orig.title;
      var h = orig.getAttribute('href');
      if (h && h !== '#') {                           // un fichero guardado: el mismo enlace, no una pulsación
        a.href = orig.href; if (orig.hasAttribute('download')) a.setAttribute('download', orig.getAttribute('download'));
        else if (/\.html$/.test(h) && destino) a.target = destino;     // una página: se abre en el marco
      } else { a.href = '#'; a.addEventListener('click', function (e) { e.preventDefault(); orig.click(); }); }
      var igual = function () { a.classList.toggle('on', orig.classList.contains('on')); };   // presionado como el suyo
      igual(); new MutationObserver(igual).observe(orig, {attributes: true, attributeFilter: ['class']});
      return a;
    }
    function lejos(clave) {                           // el botón en las vistas que no lo pueden hacer solas
      var x = {tour: d.tour && [['🧭 Tour', 'index.html?tour=0']], panel: d.panel && [['🗂 Panel', 'index.html?panel=1']],
               vista: d.vistas && [['📄 Paper', 'index.html?vista=paper'], ['🔍 Explore', 'index.html?vista=explore']],
               descarga: d.pdf && [['↓ Download', d.pdf]], guia: d.guia && [['? Help', 'como.html']]}[clave] || [];
      return x.map(function (p) { var a = enlace(p[0], base + p[1]); a.dataset.barra = clave; return a; });
    }
    PLANTILLA.forEach(function (it) {
      var clave = it[0], texto = it[1];
      if (texto === null) {                           // botón con comportamiento
        if (!origen || (clave === 'vista' && !propio)) {          // la portada tiene su propio Paper/Explore
          var mio = clave === 'vista' && nav.querySelector('.vistas'); if (mio) nodos.push(mio);
          return;
        }
        var hallados = [].slice.call(origen.querySelectorAll(it[2]));
        if (!hallados.length) { if (propio) lejos(clave).forEach(function (n) { nodos.push(n); }); return; }
        if (!propio) nodos.push(eco(hallados[0]));
        else if (clave === 'vista') {             // los botones viajan CON su caja: el cambio de modo los busca ahí
          var caja = origen.querySelector('span.pc-views') || hallados[0].parentElement;
          nodos.push(caja === nav ? hallados : caja);
        }
        else nodos.push(hallados[0]);
        return;
      }
      if (clave === 'ayuda' && !propio) return;        // la portada ya tiene su «How to use» arriba
      var a = null;
      if (clave === 'atlas') { if (propio) a = enlace(texto, ATLAS); else { a = enlace(texto, '#'); a.id = 'op-atlas'; a.removeAttribute('target'); } }
      else if (clave === 'lab3d') { if (d.lab3d) a = enlace(texto, base + d.lab3d, true); }
      else if (clave === 'record') { if (d.record) a = enlace(texto, d.record, true); }
      else if (d.paginas.indexOf(it[2]) >= 0) { a = enlace(texto, base + it[2]); if (it[2] === pagina) a.className = 'on'; }
      if (a) { a.dataset.barra = clave; nodos.push(a); }
    });
    // se conserva lo que no es un botón (la línea de la versión del paper); los botones salen solo de la plantilla
    var botones = [].concat.apply([], nodos);
    // NINGÚN botón propio de un paper se pierde (Supplement B, AI, Video, Help…): lo que la plantilla no conoce se
    // conserva antes de «How to use»; también lo que no es un botón (la línea de la versión del paper)
    var resto = [], extras = [];
    [].slice.call(nav.children).forEach(function (e) {
      if (botones.indexOf(e) >= 0) return;
      if (!e.matches('a, button, .vistas')) resto.push(e);
      else if (propio && !e.matches('[data-barra], [data-v], [data-pdf-now], #pdfdl, .lm-tourbtn, .lm-abre-panel, .vistas, .nav-lab')
               && !CONOCIDO.test(e.getAttribute('href') || '-')) extras.push(e);
    });
    var ayuda = botones.filter(function (n) { return n.dataset && n.dataset.barra === 'ayuda'; })[0];
    botones.splice.apply(botones, [ayuda ? botones.indexOf(ayuda) : botones.length, 0].concat(extras));
    nav.textContent = '';
    nav.classList.add('lm-barra');
    var v = botones.filter(function (n) { return n.querySelector && (n.querySelector('button[data-v]') || n.matches('.pc-views')); })[0];
    if (v) v.classList.add('lm-vista');
    botones.concat(resto).forEach(function (n) { nav.appendChild(n); });
    botones.forEach(function (n) {                    // un solo nombre; qué baja, en la ayuda del botón
      if (n.matches && (n.matches('[data-pdf-now], #pdfdl') || /(download|PDF)$/i.test(n.textContent.trim()) && /^[↓⬇]|^download/i.test(n.textContent.trim()))) {
        n.title = n.title || n.textContent.trim().replace(/^[↓⬇]\s*/, ''); n.textContent = '↓ Download'; }
    });
  }

  function pagina_propia() {                          // una vista suelta: carpeta del paper y nombre de la vista
    var m = location.pathname.match(/^(.*?\/)(completo\/)?([^\/]*)$/);
    return {base: location.origin + m[1], pagina: (m[2] || '') + (m[3] || 'index.html')};
  }
  function cabecera(nav, base) {                      // misma marca, misma barra y misma altura en toda vista
    var h = document.querySelector('body > header');
    if (!h) return;
    var el = function (t, c, x) { var e = document.createElement(t); e.className = c; if (x) e.textContent = x; return e; };
    var marca = el('div', 'lm-marca'), nombre = el('a', 'lm-nombre'), version = el('div', 'lm-version');
    marca.append(h.querySelector('.toc-toggle, #toc-toggle') || el('span', 'lm-hueco'));
    var icono = h.querySelector('svg.pc-bp');
    if (icono) nombre.append(icono.cloneNode(true)); else nombre.append('📘');
    nombre.append(' Blueprint'); nombre.href = base + 'index.html'; marca.append(nombre);
    [].slice.call(nav.children).forEach(function (e) { if (!e.matches('a, button, .vistas, .lm-vista, .pc-views')) version.append(e); });
    h.append(marca, nav, version); h.classList.add('lm-cab');
  }
  function orden() {                                  // lo pedido desde otra vista: ?vista=explore, ?panel=1
    var q = new URLSearchParams(location.search), v = q.get('vista');
    if (v) { var b = [].slice.call(document.querySelectorAll('button[data-v], .pc-views > *')).filter(function (x) {
      return x.dataset.v === v || x.textContent.toLowerCase().indexOf(v) >= 0; })[0]; if (b) b.click(); }
    if (q.get('panel')) setTimeout(function () { var p = document.querySelector('a.lm-abre-panel'); if (p) p.click(); }, 300);
  }
  window.lmBarra = {pintar: pintar, PLANTILLA: PLANTILLA};
  document.addEventListener('click', function (e) {             // ☰ de la portada: trae la columna de vuelta
    if (e.target.closest('#toggle')) document.documentElement.classList.remove('lm-sin-izq');
  }, true);

  var yo = document.currentScript;
  if (window.self !== window.top) document.documentElement.classList.add('lm-enmarcada');   // la portada o el panel ya ponen la cabecera
  var hoja = document.createElement('link');          // la forma de los botones viaja con la barra
  hoja.rel = 'stylesheet'; hoja.href = yo.src.replace(/\.js(\?.*)?$/, '.css'); document.head.appendChild(hoja);
  if (yo && yo.dataset.pagina !== undefined) {        // en una vista del paper se pinta sola
    window.addEventListener('load', function () {
      var p = pagina_propia(), nav = document.querySelector('header nav');
      if (!nav) return;
      var datos = document.getElementById('lm-barra-datos');
      if (!datos) return;
      pintar(nav, JSON.parse(datos.textContent), p.base, p.pagina, document, null);
      cabecera(nav, p.base); orden();
    });
  }
})();
