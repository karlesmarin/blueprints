/* Excovery, Carles Marín, 2026. Local data, page fragments, named links, keyboard controls and exact spread selection. */
// encaje: componente VISOR DE PDF de nuestras páginas, SIN BIBLIOTECAS NI CDN (Carles 3-dic: «que no dependa de
//   terceros, que se realice por programa»). Lee la carpeta que escribe excovery.visor.preparar (imágenes WebP de cada
//   página, líneas de texto con su caja, enlaces, índice) y ofrece: LIBRO (doble página; el efecto de pasar hoja es
//   nuestro, CSS 3D), SCROLL (hojas en columna con capa de texto seleccionable), índice, miniaturas, búsqueda, zoom,
//   descarga, teclado y gesto, y traducción EN→ES con el traductor integrado del navegador (en el equipo). Si los
//   datos no cargan, muestra el PDF con el visor del navegador.
// como: no había visor en Excovery; la primera versión usaba PDF.js y page-flip del CDN y Carles pidió quitarlos.
(function () {
  'use strict';
  const tres = i => String(i).padStart(3, '0');
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const medir = document.createElement('canvas').getContext('2d');

  function navegador(el, motivo) {
    const url = el.dataset.pdf;
    el.querySelector('.visor-cuerpo').innerHTML = `<object class="v-nativo" data="${esc(url)}" type="application/pdf">
      <p class="v-aviso">${esc(el.dataset.sinVisor || '')} <a href="${esc(url)}">${esc(el.dataset.nombre || url)}</a></p></object>`;
    el.classList.add('nativo');
    console.info('visor: visor del navegador (' + motivo + ')');
  }

  async function iniciar(el) {
    const C = el.dataset.carpeta;
    let D;
    try { D = JSON.parse(document.getElementById('local-pages').textContent); } catch (e) { return navegador(el, e.message); }
    const $ = s => el.querySelector(s);
    const hojas = $('.visor-hojas'), lado = $('.visor-lado'), total = D.n;
    const R = { modo: null, ancho: null, zl: 1, actual: 1, s: 0, busca: '', aciertos: [], ia: -1, girando: false };
    let FICHAS = [];
    try { FICHAS = JSON.parse(el.dataset.fichas || '[]'); } catch (e) { FICHAS = []; }
    // 4-dic (Carles, la 2): al pasar sobre una cita, una referencia o una ecuación, el recorte de su destino
    const previa = (() => {
      let caja = null, t = null;
      const ocultar = () => { clearTimeout(t); if (caja) caja.hidden = true; };
      const mostrar = (a, pag, yd) => {
        clearTimeout(t);
        t = setTimeout(() => {
          const P = D.paginas[pag - 1]; if (!P) return;
          if (!caja) { caja = document.createElement('div'); caja.className = 'v-previa'; caja.setAttribute('aria-hidden', 'true'); el.appendChild(caja); }
          const W = Math.min(560, window.innerWidth - 32), Hc = Math.round(W * 0.34), Hp = W / P.ratio;
          const arriba = yd != null ? Math.max(0, Math.min(Hp - Hc, yd * Hp - 10)) : 0;
          caja.style.width = W + 'px'; caja.style.height = Hc + 'px';
          caja.innerHTML = `<img src="${C}paginas/p${tres(pag)}.webp" alt="" style="width:${W}px;margin-top:${-arriba}px"><span>${esc(el.dataset.rPagina)} ${pag}</span>`;
          const r = a.getBoundingClientRect(), re = el.getBoundingClientRect();
          let x = Math.max(8, Math.min(r.left - re.left, re.width - W - 8)), y = r.bottom - re.top + 8;
          if (r.bottom + Hc + 16 > window.innerHeight) y = r.top - re.top - Hc - 8;
          caja.style.left = x + 'px'; caja.style.top = y + 'px'; caja.hidden = false;
        }, 220);
      };
      return { mostrar, ocultar };
    })();
    $('.v-total').textContent = total;
    $('.v-n').max = total;

    // ------------------------------------------------------------------ una hoja: imagen + enlaces (+ texto)
    function hoja(i, conTexto) {
      const P = D.paginas[i - 1], h = document.createElement('div');
      h.className = 'hoja'; h.dataset.n = i; h.setAttribute('role','group'); h.setAttribute('aria-label', el.dataset.rPagina+' '+i);
      h.style.aspectRatio = P.ratio;
      const img = new Image();
      img.src = C + 'paginas/p' + tres(i) + '.webp'; img.alt = ''; img.draggable = false;
      img.decoding = 'async'; img.loading = i <= 3 ? 'eager' : 'lazy';
      h.appendChild(img);
      if (conTexto) { const t = document.createElement('div'); t.className = 'capa-texto'; h.appendChild(t); }
      const en = document.createElement('div'); en.className = 'enlaces';
      for (const [x0, y0, x1, y1, uri, pag, yd] of P.enlaces) {
        const a = document.createElement('a');
        Object.assign(a.style, { left: x0 * 100 + '%', top: y0 * 100 + '%', width: (x1 - x0) * 100 + '%', height: (y1 - y0) * 100 + '%' });
        if (uri) { a.href = uri; a.target = '_blank'; a.rel = 'noopener'; a.title = uri; a.setAttribute('aria-label', uri);
          const dest = document.getElementById('links-pdf');
          if(dest){
            const entry = (dest.links ||= JSON.parse(dest.textContent))[uri];
            if (entry?.kind === 'lab') {
              a.href = entry.url; a.removeAttribute('target');
              a.title = entry.name; a.setAttribute('aria-label',entry.name);
            } else if (entry?.kind === 'source') {
              a.classList.add('lean_decl'); a.href = entry.atlas; a.dataset.lmLocal = entry.local;
              a.dataset.leanGithub = uri; a.dataset.decl = entry.name; a.setAttribute('aria-haspopup','dialog');
              a.title = entry.name; a.setAttribute('aria-label',entry.name);
            }
          } }
        else {
          a.href = '#page=' + pag;
          a.setAttribute('aria-label', el.dataset.rPagina + ' ' + pag);
          a.addEventListener('click', e => {
            e.stopPropagation();
            if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey || e.button !== 0) return;
            e.preventDefault();
            previa.ocultar();
            if (location.hash !== a.hash) history.pushState(null, '', a.hash);
            ir(pag, true, yd);
          });
          a.addEventListener('pointerenter', e => e.pointerType === 'mouse' && previa.mostrar(a, pag, yd));
          a.addEventListener('pointerleave', () => previa.ocultar());
        }
        en.appendChild(a);
      }
      // 4-dic (Carles, la 3): cada enunciado del paper lleva a su ficha del blueprint (data-fichas: [p, x0, y0, x1,
      // y1, href, título]; los pone quien llama, solo si el PDF es la versión del blueprint)
      for (const [p, x0, y0, x1, y1, href, tit] of FICHAS) {
        if (p !== i) continue;
        const a = document.createElement('a');
        a.className = 'v-ficha'; a.href = href; a.title = tit; a.setAttribute('aria-label', tit);
        if (/^https?:/.test(href)) { a.target = '_blank'; a.rel = 'noopener'; }
        Object.assign(a.style, { left: x0 * 100 + '%', top: y0 * 100 + '%', width: (x1 - x0) * 100 + '%', height: (y1 - y0) * 100 + '%' });
        a.addEventListener('click', e => e.stopPropagation());
        en.appendChild(a);
      }
      h.appendChild(en);
      return h;
    }
    function texto(h) {
      // capa de texto: una línea por span, de la altura de su caja y estirada a su anchura (selección y búsqueda)
      const capa = h.querySelector('.capa-texto');
      if (!capa || capa.dataset.ancho === String(h.clientWidth)) return;
      const W = h.clientWidth, H = h.clientHeight;
      capa.dataset.ancho = String(W);
      capa.innerHTML = '';
      for (const [x0, y0, x1, y1, t] of D.paginas[+h.dataset.n - 1].texto) {
        const s = document.createElement('span'), px = (y1 - y0) * H * 0.92;
        s.textContent = t + ' ';
        medir.font = px + 'px sans-serif';
        const natural = medir.measureText(t + ' ').width || 1;
        Object.assign(s.style, { left: x0 * W + 'px', top: y0 * H + 'px', fontSize: px + 'px',
          transform: `scaleX(${((x1 - x0) * W) / natural})` });
        capa.appendChild(s);
      }
      marcar(h);
    }

    // ------------------------------------------------------------------ modo SCROLL
    let obs = null;
    function anchoAjuste() { return Math.max(260, Math.min(hojas.clientWidth - 48, 920)); }
    function montarScroll() {
      obs?.disconnect();
      hojas.className = 'visor-hojas modo-scroll';
      hojas.innerHTML = '';
      const w = R.ancho || anchoAjuste();
      hojas.style.setProperty('--ancho-hoja', w + 'px');
      obs = new IntersectionObserver(es => es.forEach(e => e.isIntersecting && texto(e.target)), { root: hojas, rootMargin: '600px 0px' });
      for (let i = 1; i <= total; i++) { const h = hoja(i, true); hojas.appendChild(h); obs.observe(h); }
      $('.v-zoom').textContent = Math.round(w / anchoAjuste() * 100) + ' %';
    }
    function hojaActual() {
      const medio = hojas.scrollTop + hojas.clientHeight * 0.35;
      let n = 1;
      for (const h of hojas.children) { if (h.offsetTop <= medio) n = +h.dataset.n; else break; }
      return n;
    }
    hojas.addEventListener('scroll', () => {
      if (R.modo !== 'scroll') return;
      const n = hojaActual(); if (n !== R.actual) { R.actual = n; actualizar(); }
    }, { passive: true });

    // ------------------------------------------------------------------ modo LIBRO (efecto de pasar hoja propio)
    // pliego s: izquierda = página 2s, derecha = 2s+1 (s = 0: solo la portada, a la derecha)
    let libro = null;
    const enPliego = n => Math.floor(n / 2);
    function cara(lado, i) {
      const c = libro.querySelector('.cara.' + lado);
      c.replaceChildren(...(i >= 1 && i <= total ? [hoja(i, false)] : []));
    }
    function pintarPliego() { cara('izq', 2 * R.s); cara('der', 2 * R.s + 1); if (enPliego(R.actual) !== R.s) R.actual = Math.max(1, Math.min(total, 2 * R.s || 1)); actualizar(); }
    function montarLibro() {
      obs?.disconnect();
      // centro visible (fracción del libro) para conservarlo al cambiar el zoom; viniendo del continuo, el centro
      const yaLibro = libro && libro.isConnected;
      const fx = yaLibro ? (hojas.scrollLeft + hojas.clientWidth / 2) / Math.max(1, hojas.scrollWidth) : 0.5;
      const fy = yaLibro ? (hojas.scrollTop + hojas.clientHeight / 2) / Math.max(1, hojas.scrollHeight) : 0.5;
      hojas.className = 'visor-hojas modo-libro';
      const ratio = D.paginas[0].ratio;
      const ajuste = Math.min((hojas.clientWidth - 64) / 2, (hojas.clientHeight - 48) * ratio);
      const w = Math.floor(ajuste * R.zl);
      hojas.innerHTML = `<div class="libro${R.zl > 1 ? ' ampliado' : ''}" style="--pw:${w}px;--ph:${Math.floor(w / ratio)}px"><div class="cara izq"></div><div class="cara der"></div></div>`;
      libro = hojas.querySelector('.libro');
      hojas.scrollLeft = fx * hojas.scrollWidth - hojas.clientWidth / 2;
      hojas.scrollTop = fy * hojas.scrollHeight - hojas.clientHeight / 2;
      $('.v-zoom').textContent = Math.round(R.zl * 100) + ' %';
      R.s = enPliego(R.actual);
      pintarPliego();
      // sin ampliar: clic en una mitad o gesto lateral pasa hoja; ampliado: arrastrar mueve la vista
      let x0 = null, y0 = null, sl = 0, st = 0, movido = false;
      libro.addEventListener('pointerdown', e => {
        x0 = e.clientX; y0 = e.clientY; sl = hojas.scrollLeft; st = hojas.scrollTop; movido = false;
        if (R.zl > 1) { libro.classList.add('arrastra'); libro.setPointerCapture?.(e.pointerId); }
      });
      libro.addEventListener('pointermove', e => {
        if (x0 === null || R.zl <= 1) return;
        if (Math.abs(e.clientX - x0) + Math.abs(e.clientY - y0) > 4) movido = true;
        hojas.scrollLeft = sl - (e.clientX - x0); hojas.scrollTop = st - (e.clientY - y0);
      });
      libro.addEventListener('pointerup', e => {
        libro.classList.remove('arrastra');
        if (x0 !== null && R.zl <= 1 && Math.abs(e.clientX - x0) > 40) { movido = true; (e.clientX < x0 ? siguiente : anterior)(); }
        x0 = null;
      });
      libro.addEventListener('click', e => {
        if (e.target.closest('a') || movido || R.zl > 1) return;
        const r = libro.getBoundingClientRect();
        (e.clientX - r.left > r.width / 2) ? siguiente() : anterior();
      });
      // precarga de las imágenes del pliego siguiente
      [2 * R.s + 2, 2 * R.s + 3].forEach(i => { if (i <= total) new Image().src = C + 'paginas/p' + tres(i) + '.webp'; });
    }
    function girar(dir) {
      // dir = 1: la hoja derecha gira sobre el lomo hacia la izquierda; dir = -1: la izquierda hacia la derecha
      if (R.girando) return;
      const s = R.s, ultimo = enPliego(total);
      if ((dir > 0 && s >= ultimo) || (dir < 0 && s <= 0)) return;
      R.girando = true;
      const hojaG = document.createElement('div');
      hojaG.className = 'hoja-gira ' + (dir > 0 ? 'a-izq' : 'a-der');
      const frente = document.createElement('div'), dorso = document.createElement('div');
      frente.className = 'cara-g frente'; dorso.className = 'cara-g dorso';
      const fi = dir > 0 ? 2 * s + 1 : 2 * s, di = dir > 0 ? 2 * s + 2 : 2 * s - 1;
      if (fi >= 1 && fi <= total) frente.appendChild(hoja(fi, false));
      if (di >= 1 && di <= total) dorso.appendChild(hoja(di, false));
      hojaG.append(frente, dorso);
      libro.appendChild(hojaG);
      // debajo, la página que quedará al descubierto
      if (dir > 0) cara('der', 2 * s + 3); else cara('izq', 2 * s - 2);
      requestAnimationFrame(() => requestAnimationFrame(() => hojaG.classList.add('gira')));
      const fin = () => {
        R.s = s + dir; pintarPliego(); hojaG.remove(); R.girando = false;
        [2 * R.s + 2 * dir, 2 * R.s + 2 * dir + 1].forEach(i => { if (i >= 1 && i <= total) new Image().src = C + 'paginas/p' + tres(i) + '.webp'; });
      };
      hojaG.addEventListener('transitionend', e => { if (e.target === hojaG) fin(); }, { once: true });
      setTimeout(() => { if (hojaG.isConnected) fin(); }, 1400);
    }
    const siguiente = () => girar(1), anterior = () => girar(-1);

    // ------------------------------------------------------------------ común
    function modo(m) {
      R.modo = m; el.dataset.modo = m;
      $('.v-modo').textContent = m === 'libro' ? el.dataset.rScroll : el.dataset.rLibro;
      if (m === 'libro') montarLibro(); else { montarScroll(); ir(R.actual, true); }
    }
    function ir(n, sinAnim, y) {
      // y (0..1): altura de destino en la hoja (un enlace interno: la cita, la ecuación); en el continuo se va ahí
      n = Math.max(1, Math.min(total, n | 0));
      if (R.modo === 'libro') { R.actual = n; R.s = enPliego(n); pintarPliego(); }
      else {
        R.actual = n; const h = hojas.children[n - 1];
        if (h) hojas.scrollTo({ top: h.offsetTop + (y != null ? Math.max(0, y * h.clientHeight - 48) : -16), behavior: sinAnim ? 'auto' : 'smooth' });
      }
      actualizar();
    }
    function actualizar() {
      $('.v-n').value = R.actual;
      if (el.visorIr) {
        const hash = '#page=' + R.actual;
        if (location.hash !== hash) history.replaceState(null, '', hash);
        document.getElementById('jump-pdf').value = '';
      }
      lado.querySelectorAll('.v-mini').forEach(b => b.classList.toggle('actual', +b.dataset.n === R.actual ||
        (R.modo === 'libro' && enPliego(+b.dataset.n) === R.s)));
    }
    // 4-dic: zoom en los dos modos; en el libro, de 100 % (cabe entero) a 400 %
    const zoom = f => {
      if (R.modo === 'libro') { const z = Math.max(1, Math.min(4, R.zl * f)); if (z !== R.zl) { R.zl = z; montarLibro(); } return; }
      R.ancho = Math.max(260, Math.min(2400, (R.ancho || anchoAjuste()) * f)); const n = R.actual; montarScroll(); ir(n, true);
    };
    $('.v-menos').onclick = () => zoom(1 / 1.25);
    $('.v-mas').onclick = () => zoom(1.25);
    $('.v-ancho').onclick = () => {
      if (R.modo === 'libro') { R.zl = 1; montarLibro(); return; }
      R.ancho = null; const n = R.actual; montarScroll(); ir(n, true);
    };
    // 4-dic (Carles: «ajuste de página, presentar e imprimir»)
    // ajuste de página: la hoja entera a la vista (en el libro, el pliego entero: zoom 100 %)
    $('.v-ajuste').onclick = () => {
      if (R.modo === 'libro') { R.zl = 1; montarLibro(); return; }
      const ratio = (D.paginas[R.actual - 1] || D.paginas[0]).ratio;
      R.ancho = Math.max(260, Math.floor((hojas.clientHeight - 32) * ratio)); const n = R.actual; montarScroll(); ir(n, true);
    };
    // presentar: pantalla completa, sin barra, en libro y al 100 %; flechas, espacio o clic pasan la hoja; Esc sale
    const pantalla = () => document.fullscreenElement || document.webkitFullscreenElement;
    $('.v-presentar').onclick = () => {
      if (pantalla()) { (document.exitFullscreen || document.webkitExitFullscreen).call(document); return; }
      R.antes = { modo: R.modo, zl: R.zl, lado: !lado.hidden };
      (el.requestFullscreen || el.webkitRequestFullscreen).call(el);
    };
    const alCambiarPantalla = () => {
      if (pantalla() === el) {
        el.classList.add('presentando'); lado.hidden = true; R.zl = 1;
        setTimeout(() => { modo('libro'); hojas.focus(); }, 120);       // tras el cambio de tamaño
      } else if (el.classList.contains('presentando')) {
        el.classList.remove('presentando');
        const A = R.antes || {};
        if (A.lado) { lado.hidden = false; minis(); }
        R.zl = A.zl || 1; setTimeout(() => modo(A.modo || R.modo), 120);
      }
    };
    document.addEventListener('fullscreenchange', alCambiarPantalla);
    document.addEventListener('webkitfullscreenchange', alCambiarPantalla);
    if (!(el.requestFullscreen || el.webkitRequestFullscreen)) $('.v-presentar').hidden = true;
    // imprimir: el PDF mismo si es de este sitio (calidad de imprenta); si no (Zenodo no deja leerlo desde otra web),
    // las imágenes de las páginas
    $('.v-imprimir').onclick = async () => {
      const url = new URL(el.dataset.pdf, location.href);
      if (url.origin === location.origin) {
        try {
          const f = document.createElement('iframe');
          f.setAttribute('aria-hidden', 'true'); f.tabIndex = -1;
          f.style.cssText = 'position:fixed;right:0;bottom:0;width:1px;height:1px;border:0;opacity:0';
          await new Promise((ok, ko) => { f.onload = ok; f.onerror = ko; setTimeout(ko, 20000); f.src = url.href; document.body.appendChild(f); });
          await new Promise(r => setTimeout(r, 600));        // el visor de PDF del navegador termina de montar
          f.contentWindow.focus(); f.contentWindow.print();
          setTimeout(() => f.remove(), 120000);
          return;
        } catch (e) { console.info('visor: imprimir con las imágenes (' + (e && e.message || e) + ')'); }
      }
      const c = document.createElement('div'); c.className = 'visor-impresion';
      c.innerHTML = D.paginas.map((P, k) => `<img src="${C}paginas/p${tres(k + 1)}.webp" alt="">`).join('');
      document.body.appendChild(c); document.body.classList.add('imprimiendo-visor');
      await Promise.all([...c.querySelectorAll('img')].map(i => i.decode().catch(() => null)));
      const fin = () => { c.remove(); document.body.classList.remove('imprimiendo-visor'); window.removeEventListener('afterprint', fin); };
      window.addEventListener('afterprint', fin);
      window.print();
    };
    hojas.addEventListener('wheel', e => {          // Ctrl + rueda (o pellizco en el panel táctil) amplía el libro
      if (R.modo !== 'libro' || !e.ctrlKey) return;
      e.preventDefault(); zoom(e.deltaY < 0 ? 1.15 : 1 / 1.15);
    }, { passive: false });
    $('.v-modo').onclick = () => modo(R.modo === 'libro' ? 'scroll' : 'libro');
    $('.v-ant').onclick = () => R.modo === 'libro' ? anterior() : ir(R.actual - 1);
    $('.v-sig').onclick = () => R.modo === 'libro' ? siguiente() : ir(R.actual + 1);
    $('.v-n').onchange = e => ir(+e.target.value);
    $('.v-lado').onclick = e => {
      lado.hidden = !lado.hidden; e.currentTarget.classList.toggle('on', !lado.hidden);
      if (!lado.hidden) minis();
      if (R.modo === 'libro') montarLibro();
    };
    el.addEventListener('keydown', e => {
      if (e.target.matches('input')) return;
      if (el.classList.contains('presentando') && ['ArrowDown', 'Enter'].includes(e.key)) { e.preventDefault(); siguiente(); }
      if (el.classList.contains('presentando') && e.key === 'ArrowUp') { e.preventDefault(); anterior(); }
      if (R.modo === 'libro' && ['ArrowRight', 'PageDown', ' '].includes(e.key)) { e.preventDefault(); siguiente(); }
      if (R.modo === 'libro' && ['ArrowLeft', 'PageUp'].includes(e.key)) { e.preventDefault(); anterior(); }
    });
    let tRes;
    window.addEventListener('resize', () => { clearTimeout(tRes); tRes = setTimeout(() => R.modo === 'libro' ? montarLibro() : (!R.ancho && (montarScroll(), ir(R.actual, true))), 250); });

    // índice y miniaturas
    if (D.indice.length) {
      $('.v-indice').innerHTML = '<ul>' + D.indice.map(([niv, t, p]) =>
        `<li style="padding-left:${(niv - 1) * 0.9}em"><button type="button" data-p="${p}">${esc(t)}</button></li>`).join('') + '</ul>';
      $('.v-indice').querySelectorAll('button').forEach(b => b.onclick = () => ir(+b.dataset.p));
    }
    let minisHechas = false;
    function minis() {
      if (minisHechas) return; minisHechas = true;
      $('.v-minis').innerHTML = D.paginas.map((P, k) => `<button type="button" class="v-mini" data-n="${k + 1}">` +
        `<img src="${C}minis/p${tres(k + 1)}.webp" loading="lazy" alt="" style="aspect-ratio:${P.ratio}"><span>${k + 1}</span></button>`).join('');
      $('.v-minis').querySelectorAll('.v-mini').forEach(b => b.onclick = () => ir(+b.dataset.n));
      actualizar();
    }

    // búsqueda en las líneas de texto de cada página; en scroll, resaltado
    function marcar(h) {
      h.querySelectorAll('.capa-texto .hl').forEach(s => s.classList.remove('hl'));
      if (R.busca) h.querySelectorAll('.capa-texto span').forEach(s => { if (s.textContent.toLowerCase().includes(R.busca)) s.classList.add('hl'); });
    }
    $('.v-buscar').addEventListener('keydown', e => {
      if (e.key !== 'Enter') return;
      const q = e.target.value.trim().toLowerCase();
      if (q !== R.busca) {
        R.busca = q; R.ia = -1;
        R.aciertos = q ? D.paginas.map((P, k) => P.texto.some(l => l[4].toLowerCase().includes(q)) ? k + 1 : 0).filter(Boolean) : [];
        hojas.querySelectorAll('.hoja').forEach(marcar);
      }
      if (!R.aciertos.length) { $('.v-res').textContent = q ? '0' : ''; return; }
      R.ia = (R.ia + (e.shiftKey ? -1 : 1) + R.aciertos.length) % R.aciertos.length;
      $('.v-res').textContent = (R.ia + 1) + '/' + R.aciertos.length;
      ir(R.aciertos[R.ia]);
    });

    // traducción con el traductor INTEGRADO del navegador (Translator API: en el equipo, sin enviar el texto)
    const panel = $('.visor-trad'), salida = $('.vt-texto');
    const origen = el.dataset.origen || 'en', meta = el.dataset.destino || 'es';
    let traductor = null;
    async function obtenerTraductor() {
      if (traductor) return traductor;
      if (!('Translator' in self)) return null;
      const disp = await Translator.availability({ sourceLanguage: origen, targetLanguage: meta });
      if (disp === 'unavailable') return null;
      if (disp !== 'available') salida.innerHTML = `<p class="mut">${esc(el.dataset.rDescarga)}</p>`;
      traductor = await Translator.create({ sourceLanguage: origen, targetLanguage: meta, monitor(m) {
        m.addEventListener('downloadprogress', e => { salida.innerHTML = `<p class="mut">${esc(el.dataset.rDescarga)} ${Math.round(e.loaded * 100)} %</p>`; });
      } });
      return traductor;
    }
    function parrafos(i) {
      const ps = new Map();
      for (const [, , , , t, b] of D.paginas[i - 1].texto) ps.set(b, (ps.has(b) ? ps.get(b) + ' ' : '') + t);
      return [...ps.values()].map(p => p.replace(/(\w)- (\w)/g, '$1$2').replace(/\s+/g, ' ').trim()).filter(p => p.length > 1);
    }
    async function traducir(textos, titulo) {
      panel.hidden = false; $('.v-trad').classList.add('on');
      $('.vt-titulo').textContent = titulo;
      const tr = await obtenerTraductor().catch(e => (console.warn('visor: traductor', e), null));
      if (!tr) { salida.innerHTML = `<p class="mut">${esc(el.dataset.rSinTraductor)}</p>`; return; }
      salida.innerHTML = '';
      for (const t of textos) {
        const p = document.createElement('p'); p.className = 'mut'; p.textContent = '…'; salida.appendChild(p);
        try { p.textContent = await tr.translate(t); p.className = ''; } catch (e) { p.textContent = t; }
      }
      if (R.modo === 'libro') montarLibro();
    }
    // la traducción PREPARADA (excovery.visor.traducir_datos, nuestro traductor) sirve en cualquier navegador; el
    // traductor integrado del navegador solo hace falta si no la hay (o para una selección)
    const preparada = (D.traduccion || {})[meta];
    function mostrar(textos, titulo) {
      panel.hidden = false; $('.v-trad').classList.add('on');
      $('.vt-titulo').textContent = titulo;
      salida.innerHTML = textos.map(t => '<p>' + esc(t) + '</p>').join('');
      if (R.modo === 'libro') montarLibro();
    }
    $('.v-trad').onclick = () => {
      if (!panel.hidden) { panel.hidden = true; $('.v-trad').classList.remove('on'); if (R.modo === 'libro') montarLibro(); return; }
      const pags = R.modo === 'libro' ? [2 * R.s, 2 * R.s + 1].filter(n => n >= 1 && n <= total) : [R.actual];
      const titulo = el.dataset.rPagina + ' ' + pags.join('–');
      if (preparada) mostrar(pags.flatMap(n => preparada[n - 1] || []), titulo);
      else traducir(pags.flatMap(parrafos), titulo);
    };
    $('.vt-cerrar').onclick = () => { panel.hidden = true; $('.v-trad').classList.remove('on'); if (R.modo === 'libro') montarLibro(); };
    // sin traducción preparada ni traductor en el navegador, el botón no se ofrece (Firefox, Safari…)
    if (el.dataset.traducir === 'no' || (!preparada && !('Translator' in self))) $('.v-trad').hidden = true;
    hojas.addEventListener('mouseup', () => {
      const t = (window.getSelection() || '').toString().trim();
      if (t.length > 1 && !panel.hidden && 'Translator' in self) traducir([t.replace(/\s+/g, ' ')], el.dataset.rSeleccion);
    });

    el.classList.add('listo');
    modo(el.dataset.modoInicial || (hojas.clientWidth >= 800 ? 'libro' : 'scroll'));
    // 4-dic: abrir en una página (data-pagina; los enlaces «📕 p. N» de los blueprints) y API para quien lo llame
    if (+el.dataset.pagina > 1) ir(+el.dataset.pagina, true);
    el.visorIr = n => ir(n, true);
    const jump = () => {
      const match = /^#page=(\d+)$/.exec(location.hash);
      if (match) el.visorIr(+match[1]);
    };
    window.addEventListener('hashchange', jump);
    document.getElementById('jump-pdf').addEventListener('change', e => {
      if (e.target.value) el.visorIr(+e.target.selectedOptions[0].dataset.page);
    });
    jump();
    document.body.dataset.ready='1';
  }

  // 4-dic: un visor con data-diferido no arranca solo (oculto mide 0 de ancho): lo arranca su página con
  // window.visorIniciar(el) cuando lo muestra (blueprints: un visor por idioma, el elegido)
  const arrancar = el => { if (!el._visor) el._visor = iniciar(el).catch(e => navegador(el, e.message)); return el._visor; };
  window.visorIniciar = arrancar;
  document.querySelectorAll('.visor[data-carpeta]:not([data-diferido])').forEach(arrancar);
})();
