// encaje: interfaz de los tres labs JS del blueprint dyck-divisors-profile (Paper III): formulario, ejemplos, 🎲,
// 3D con su vista 2D al lado, SVG, tabla, CSV y enlace; la aritmética exacta está en nucleo.js y los datos en datos.js
// (generado por lab/hacer_datos.py). Lo instala excovery.lemmario.labjs (engine = 'js'); sin red. Mirado: el catálogo
// (labweb solo prueba) y dyck-divisors-rigidity/labjs/labs.js (mismo cableado, copiado y adaptado).
/* Three labs, each a <div data-dk-lab="..."> written by labjs/lab_<name>.html, with result panels marked data-lm-out.
   Each computes its default input as soon as the script runs (no click needed). */
(function () {
  'use strict';
  var N = window.PerfilNucleo, D = window.PerfilDatos;
  var BLUE = '#256681', LIGHT = '#6788a0', RUST = '#a84b30', VERM = '#D55E00', ORANGE = '#E69F00', GREY = '#B8C2CC',
      HEAD = '#e8eef3', ROW = '#f6f8fa';
  var AMB = {};
  function ambOf(b) { if (!AMB[b]) AMB[b] = new Set(D.amb[b]); return AMB[b]; }

  function esc(s) { return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;'); }
  function sw(c) { return '<span style="display:inline-block;width:1.1em;height:.8em;border:1px solid #888;vertical-align:middle;background:' + c + '"></span>'; }
  function intIn(v, lo, hi) { var x = String(v).trim(); return /^-?\d+$/.test(x) && +x >= lo && +x <= hi ? +x : null; }
  function fracIn(v) {   // «p/q» or «p» or a short decimal -> [p, q] reduced, or null
    var x = String(v).trim().replace(/\s+/g, ''), m;
    if ((m = /^(\d+)\/(\d+)$/.exec(x))) return +m[2] > 0 ? N.red(+m[1], +m[2]) : null;
    if ((m = /^(\d+)(?:\.(\d{1,4}))?$/.exec(x))) { var d = Math.pow(10, (m[2] || '').length); return N.red(+(m[1] + (m[2] || '')), d); }
    return null;
  }
  var VIR = ['#440154', '#3b528b', '#21918c', '#5ec962', '#fde725'];
  function ramp(t) {      // viridis-like, t in [0, 1]
    t = Math.max(0, Math.min(1, t)) * (VIR.length - 1);
    var i = Math.min(VIR.length - 2, Math.floor(t)), u = t - i;
    var p = function (h, k) { return parseInt(h.slice(k, k + 2), 16); };
    return '#' + [1, 3, 5].map(function (k) { return ('0' + Math.round(p(VIR[i], k) + u * (p(VIR[i + 1], k) - p(VIR[i], k))).toString(16)).slice(-2); }).join('');
  }
  function svgOpen(W, H, label) { return '<svg class="dk-svg" viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="' + esc(label) + '">'; }
  function fig(cap, body) { return '<figure class="dk-fig"><figcaption>' + cap + '</figcaption>' + body + '</figure>'; }

  /* a plain 2D plot: series [{pts: [[x, y]], color, width, dash, dots, name}], vertical guides vx, marked points marks
     [{x, y, label, color}], axes with ticks */
  function plot(o) {
    var W = o.W || 560, H = o.H || 330, L = 54, R = 14, T = 30, B = 46;
    var X = function (x) { return L + (x - o.x0) / (o.x1 - o.x0) * (W - L - R); };
    var Y = function (y) { return T + (o.y1 - y) / (o.y1 - o.y0) * (H - T - B); };
    var out = [svgOpen(W, H + (o.legend ? 18 * Math.ceil(o.series.filter(function (s) { return s.name; }).length / 2) : 0), o.title)];
    out.push('<text x="' + W / 2 + '" y="16" text-anchor="middle" font-size="13" font-weight="700">' + esc(o.title) + '</text>');
    (o.yt || []).forEach(function (v) {
      out.push('<line x1="' + L + '" x2="' + (W - R) + '" y1="' + Y(v).toFixed(1) + '" y2="' + Y(v).toFixed(1) + '" stroke="#e3e7eb"/>');
      out.push('<text x="' + (L - 6) + '" y="' + (Y(v) + 4).toFixed(1) + '" text-anchor="end" font-size="11">' + v + '</text>');
    });
    (o.xt || []).forEach(function (v) {
      out.push('<text x="' + X(v).toFixed(1) + '" y="' + (H - B + 16) + '" text-anchor="middle" font-size="11">' + v + '</text>');
    });
    (o.vx || []).forEach(function (v) {
      out.push('<line x1="' + X(v).toFixed(1) + '" x2="' + X(v).toFixed(1) + '" y1="' + T + '" y2="' + (H - B) + '" stroke="#c7b9a7" stroke-dasharray="5 4"/>');
    });
    out.push('<text x="' + ((L + W) / 2) + '" y="' + (H - B + 32) + '" text-anchor="middle" font-size="12" font-style="italic">' + esc(o.xl) + '</text>');
    out.push('<text x="14" y="' + ((T + H - B) / 2) + '" font-size="12" font-style="italic" transform="rotate(-90 14 ' + ((T + H - B) / 2) + ')" text-anchor="middle">' + esc(o.yl) + '</text>');
    o.series.forEach(function (s) {
      var pts = s.pts.filter(function (p) { return p[1] >= o.y0 - 1e-9 && p[1] <= o.y1 + 1e-9 && p[0] >= o.x0 && p[0] <= o.x1; });
      if (!s.dots || s.line) {
        var d = pts.map(function (p, i) { return (i ? 'L' : 'M') + X(p[0]).toFixed(1) + ',' + Y(p[1]).toFixed(1); }).join(' ');
        out.push('<path d="' + d + '" fill="none" stroke="' + s.color + '" stroke-width="' + (s.width || 1.6) + '"' + (s.dash ? ' stroke-dasharray="6 4"' : '') + (s.opacity ? ' stroke-opacity="' + s.opacity + '"' : '') + '/>');
      }
      if (s.dots) pts.forEach(function (p) {
        out.push('<circle cx="' + X(p[0]).toFixed(1) + '" cy="' + Y(p[1]).toFixed(1) + '" r="' + (s.r || 2.2) + '" fill="' + s.color + '"/>');
      });
    });
    (o.marks || []).forEach(function (m) {
      out.push('<circle cx="' + X(m.x).toFixed(1) + '" cy="' + Y(m.y).toFixed(1) + '" r="5" fill="#fff" stroke="' + m.color + '" stroke-width="2.4"/>');
      out.push('<text x="' + (X(m.x) + (m.dx || 8)).toFixed(1) + '" y="' + (Y(m.y) + (m.dy || -8)).toFixed(1) + '" font-size="11.5" font-weight="700" fill="' + m.color + '"' + (m.anchor ? ' text-anchor="' + m.anchor + '"' : '') + '>' + esc(m.label) + '</text>');
    });
    if (o.legend) o.series.filter(function (s) { return s.name; }).forEach(function (s, i) {
      var x = L + (i % 2) * (W - L) / 2, y = H + 6 + 18 * Math.floor(i / 2);
      out.push('<line x1="' + x + '" x2="' + (x + 18) + '" y1="' + y + '" y2="' + y + '" stroke="' + s.color + '" stroke-width="' + (s.width || 1.6) + '"' + (s.dash ? ' stroke-dasharray="6 4"' : '') + '/>');
      out.push('<text x="' + (x + 24) + '" y="' + (y + 4) + '" font-size="12">' + esc(s.name) + '</text>');
    });
    out.push('</svg>');
    return out.join('');
  }
  function table(head, rows) {
    return '<div class="dk-tablewrap"><table class="dk-table"><tr style="background:' + HEAD + '">' + head.map(function (h) { return '<th>' + h + '</th>'; }).join('') + '</tr>' +
      rows.map(function (r, i) { return '<tr style="color:#222;background:' + (i % 2 ? ROW : '#fff') + '">' + r.map(function (c) { return '<td>' + c + '</td>'; }).join('') + '</tr>'; }).join('') +
      '</table></div>';
  }
  function ok(x) { return x ? '✓' : '✗'; }
  function threshold(t) { return N.cmp(t, [1, 1]) <= 0 ? N.add(N.mul([12, 1], t), [18, 1]) : null; }   // b ≥ 12θ + 18 (0 < θ ≤ 1)

  // ============================================================================ 1. the section against F₂ (thm:exact)
  var KS = []; for (var k0 = 1; k0 <= 144; k0++) KS.push(k0);      // θ = k/120 in (0, 1.2]
  function runSection(v) {
    var b = intIn(v.b, D.bmin, D.bmax);
    if (b === null) return { error: 'b must be an integer from ' + D.bmin + ' to ' + D.bmax + ' (the exact fibres in the page go that far).' };
    var t = fracIn(v.theta);
    if (!t || t[0] <= 0 || N.cmp(t, [6, 5]) > 0 || t[1] > 2000) return { error: 'θ must be a fraction p/q with 0 < p/q ≤ 1.2 and q ≤ 2000, e.g. 17/24.' };
    var S = ambOf(b), bad = false;
    var pts = KS.map(function (k) { var s = N.section(b, k, 120, S); return { k: k, A: s.A, L: s.L }; });
    var lim = []; for (var j = 1; j <= 288; j++) lim.push([j / 240, N.num(N.F2(j, 240))]);
    // the peaks and the diagonal
    var s1 = N.section(b, 1, 3, S).A, s2 = N.section(b, 2, 3, S).A, sd = N.section(b, 1, 1, S).A;
    var okP1 = N.eq(s1, N.peak1(b)), okP2 = N.eq(s2, N.peak2(b)), okD = sd[0] === 0;
    // F₂ as U₁ + U₂/3 against its closed form on the grid
    var okF = KS.every(function (k) { return N.eq(N.F2(k, 120), N.F2closed(k, 120)); });
    // the three-step law at every grid point where it applies (b and b+3 ≤ 48, or b−3 and b)
    var nStep = 0, badStep = 0;
    KS.forEach(function (k, i) {
      var th = threshold([k, 120]); if (!th) return;
      var lo = null;
      if (N.cmp([b, 1], th) >= 0 && b + 3 <= D.bmax) lo = b; else if (N.cmp([b - 3, 1], th) >= 0) lo = b - 3;
      if (lo === null) return;
      nStep++;
      var L0 = N.section(lo, k, 120, ambOf(lo)).L, L3 = N.section(lo + 3, k, 120, ambOf(lo + 3)).L;
      if (!N.eq(N.sub(L3, L0), N.mul([3, 1], N.F2(k, 120)))) badStep++;
    });
    // your θ
    var me = N.section(b, t[0], t[1], S), Fme = N.F2(t[0], t[1]), okFme = N.eq(Fme, N.F2closed(t[0], t[1]));
    var res = N.sub(me.L, N.mul([b, 1], Fme)), th = threshold(t), stepTxt;
    if (!th) stepTxt = 'θ > 1: Theorem thm:exact is stated for 0 < θ ≤ 1, no three-step check.';
    else {
      var lo2 = N.cmp([b, 1], th) >= 0 && b + 3 <= D.bmax ? b : N.cmp([b - 3, 1], th) >= 0 ? b - 3 : null;
      if (lo2 === null) stepTxt = 'b = ' + b + ' is below the threshold 12θ + 18 = ' + N.txt(th) + ' (or b + 3 > ' + D.bmax + '): the three-step law is not claimed here.';
      else {
        var d3 = N.sub(N.section(lo2 + 3, t[0], t[1], ambOf(lo2 + 3)).L, N.section(lo2, t[0], t[1], ambOf(lo2)).L), okS = N.eq(d3, N.mul([3, 1], Fme));
        if (!okS) bad = true;
        stepTxt = 'three-step law: L_' + (lo2 + 3) + '(θ) − L_' + lo2 + '(θ) = ' + N.txt(d3) + (okS ? ' = 3F₂(θ) ✓' : ' ≠ 3F₂(θ) = ' + N.txt(N.mul([3, 1], Fme)) + ' ✗') + ' (threshold 12θ + 18 = ' + N.txt(th) + ').';
      }
    }
    bad = bad || !okP1 || !okP2 || !okD || !okF || badStep > 0 || !okFme;
    var dev = 0; pts.forEach(function (p) { if (p.k <= 120 && p.k >= 12) dev = Math.max(dev, Math.abs(N.num(p.A) - N.num(N.F2(p.k, 120)))); });
    var text = 'b = ' + b + ': R(2,' + b + ') = ' + D.R[b] + ' cells, ' + D.amb[b].length + ' of them in a non-singleton fibre (from the paper’s enumerator). ' +
      'The exact section A₂,' + b + '(θ) at the ' + pts.length + ' slopes θ = k/120 ≤ 1.2 is computed in your browser with integer arithmetic. ' +
      'Peaks (Proposition prop:peaks): A(1/3) = ' + N.txt(s1) + ' = (3b+1)/(3b+2) ' + ok(okP1) + '; A(2/3) = ' + N.txt(s2) + ' = (b+3)/(3b+4) ' + ok(okP2) +
      ' (limits F₂(1/3) = 1 and F₂(2/3) = 1/3). Diagonal: A(1) = ' + N.txt(sd) + ' ' + ok(okD) + '. F₂ = U₁ + U₂/3 equals its closed form at every grid point ' + ok(okF) +
      '. Three-step law L_{b+3} − L_b = 3F₂ at the ' + nStep + ' grid points where b ≥ 12θ + 18 applies ' + (nStep ? ok(badStep === 0) : '(none at this b)') + '. ' +
      'On [1/10, 1] the largest gap |A − F₂| at this b is ' + dev.toFixed(4) + ' (b·gap = ' + (b * dev).toFixed(2) + '; the corollary says O(1/b), an observation here, not a check). ' +
      'Your θ = ' + N.txt(t) + ': A = ' + N.txt(me.A) + ' ≈ ' + N.num(me.A).toFixed(6) + ', ambiguous length L_b = ' + N.txt(me.L) + ' over ' + me.pieces + ' pieces, F₂ = ' + N.txt(Fme) +
      (okFme ? '' : ' (closed form disagrees ✗)') + ', L_b − bF₂ = ' + N.txt(res) + (th && N.cmp([b, 1], th) >= 0 ? ' (= κ(θ) + ε_{b mod 3}·δ(θ)/3 by thm:exact, since b ≥ 12θ + 18); ' : ' (thm:exact does not apply at this (b, θ)); ') + stepTxt;
    var p1 = N.num(N.peak1(b)), p2 = N.num(N.peak2(b));
    var svg = fig('A₂,' + b + '(θ) from the exact cells (θ = k/120) against the limit F₂ = U₁ + U₂/3', plot({
      title: 'Section at b = ' + b + ' and the limit profile', x0: 0, x1: 1.2, y0: 0, y1: 1.07,
      xt: [0, 0.25, 1 / 3, 0.5, 2 / 3, 0.75, 1, 1.2].map(function (x) { return +x.toFixed(3); }), yt: [0, 0.25, 0.5, 0.75, 1],
      xl: 'θ = log r / log s', yl: 'ambiguous fraction', vx: [1 / 3, 2 / 3],
      series: [{ pts: lim, color: RUST, width: 2.8, name: 'F₂(θ) (theorem)' },
               { pts: pts.map(function (p) { return [p.k / 120, N.num(p.A)]; }), color: BLUE, width: 1.4, dots: true, line: true, r: 1.8, name: 'A₂,' + b + '(k/120), exact' },
               { pts: [[t[0] / t[1], N.num(me.A)]], color: '#000', dots: true, r: 4, name: 'your θ = ' + N.txt(t) }],
      marks: [{ x: 1 / 3, y: p1, color: VERM, label: '(3b+1)/(3b+2) = ' + N.txt(N.peak1(b)) },
              { x: 2 / 3, y: p2, color: ORANGE, label: '(b+3)/(3b+4) = ' + N.txt(N.peak2(b)), dy: -12 }],
      legend: true }));
    var marks = [[1, 4], [1, 3], [1, 2], [2, 3], [3, 4], [1, 1], t];
    var rows = marks.map(function (m) {
      var s = N.section(b, m[0], m[1], S), F = N.F2(m[0], m[1]);
      return [N.txt(m), N.txt(s.A), N.num(s.A).toFixed(6), N.txt(F), N.txt(N.sub(s.A, F)), N.txt(s.L)];
    });
    return { text: text, plots: [svg], bad: bad,
             table: table(['θ', 'A₂,b(θ) exact', 'decimal', 'F₂(θ)', 'A − F₂', 'L_b(θ)'], rows) +
               '<p style="font-size:.9em">' + sw(BLUE) + ' exact sections (dots; the joining segments are visual interpolation) ' + sw(RUST) + ' F₂ ' + sw(VERM) + sw(ORANGE) + ' the two peaks with their exact values.</p>',
             csv: { name: 'section_a2_b' + b + '.csv', head: ['k', 'theta', 'A_exact', 'A_decimal', 'F2_exact'],
                    rows: pts.map(function (p) { return [p.k, N.txt([p.k, 120]), N.txt(p.A), N.num(p.A).toFixed(10), N.txt(N.F2(p.k, 120))]; }) } };
  }
  function randomSection() {
    var q = 2 + Math.floor(Math.random() * 40), p = 1 + Math.floor(Math.random() * Math.floor(1.2 * q));
    return { b: String(D.bmin + Math.floor(Math.random() * (D.bmax - D.bmin + 1))), theta: N.txt(N.red(p, q)) };
  }

  // ===================================================================================== 2. the peaks (prop:peaks)
  function runPeaks(v) {
    var b = intIn(v.b, D.bmin, D.bmax);
    if (b === null) return { error: 'b must be an integer from ' + D.bmin + ' to ' + D.bmax + '.' };
    var rows = [], bad = false;
    for (var bb = D.bmin; bb <= D.bmax; bb++) {
      var S = ambOf(bb), s1 = N.section(bb, 1, 3, S).A, s2 = N.section(bb, 2, 3, S).A;
      var o1 = N.eq(s1, N.peak1(bb)), o2 = N.eq(s2, N.peak2(bb));
      if (!o1 || !o2) bad = true;
      rows.push({ b: bb, s1: s1, s2: s2, o1: o1, o2: o2, ex: N.sub(s2, [1, 3]) });
    }
    var me = rows[b - D.bmin];
    // the cells of the two sections at your b: 3b+p cells of length 1/3, ambiguous or not
    function strip(p, color, label) {
      // the proof's cells (k/3, (k+1)/3), k = 0 … 3b+2p−1: a piece of the section longer than 1/3 (at θ = 2/3 the top
      // wall Λ = b+1 is clipped away) is split into its units, all with the same vector
      var units = [];
      N.section(b, p, 3, ambOf(b), true).cut.forEach(function (c) { for (var u = c[0]; u < c[1]; u++) units.push(c); });
      var cut = units, n = cut.length, W = 560, x0 = 10, w = (W - 20) / n, out = [svgOpen(W, 64, label)];
      out.push('<text x="10" y="14" font-size="12" font-weight="700">' + esc(label) + '</text>');
      cut.forEach(function (c, i) {
        out.push('<rect x="' + (x0 + i * w).toFixed(2) + '" y="22" width="' + Math.max(0.6, w - 0.6).toFixed(2) + '" height="22" fill="' + (c[3] ? color : GREY) + '"/>');
      });
      var single = cut.map(function (c, i) { return c[3] ? null : i; }).filter(function (i) { return i !== null; });
      out.push('<text x="10" y="58" font-size="11">' + n + ' cells of length 1/3; singleton: ' + single.length + (single.length <= 12 ? ' (cells ' + single.map(function (i) { return i + 1; }).join(', ') + ')' : '') + '</text>');
      out.push('</svg>');
      return { svg: out.join(''), n: n, single: single.length };
    }
    var st1 = strip(1, VERM, 'θ = 1/3, b = ' + b + ': the section (0, b + 2/3)'), st2 = strip(2, ORANGE, 'θ = 2/3, b = ' + b + ': the section (0, b + 4/3)');
    var okN1 = st1.n === 3 * b + 2 && st1.single === 1, okN2 = st2.n === 3 * b + 4;
    bad = bad || !okN1 || !okN2;
    var svg = fig('The two peaks for b = ' + D.bmin + ' … ' + D.bmax + ', exact sections against the formulas of Proposition prop:peaks', plot({
      title: 'A₂,b(1/3) and A₂,b(2/3)', x0: D.bmin, x1: D.bmax, y0: 0.3, y1: 1.02, xt: [3, 12, 24, 36, 48], yt: [1 / 3, 0.5, 0.75, 1].map(function (x) { return +x.toFixed(3); }),
      xl: 'exponent b', yl: 'ambiguous fraction',
      series: [{ pts: rows.map(function (r) { return [r.b, N.num(N.peak1(r.b))]; }), color: VERM, width: 1.2, name: '(3b+1)/(3b+2)' },
               { pts: rows.map(function (r) { return [r.b, N.num(r.s1)]; }), color: VERM, dots: true, r: 2.6, name: 'A₂,b(1/3), exact section' },
               { pts: rows.map(function (r) { return [r.b, N.num(N.peak2(r.b))]; }), color: ORANGE, width: 1.2, name: '(b+3)/(3b+4)' },
               { pts: rows.map(function (r) { return [r.b, N.num(r.s2)]; }), color: ORANGE, dots: true, r: 2.6, name: 'A₂,b(2/3), exact section' },
               { pts: [[D.bmin, 1], [D.bmax, 1]], color: RUST, dash: true, name: 'F₂(1/3) = 1' },
               { pts: [[D.bmin, 1 / 3], [D.bmax, 1 / 3]], color: RUST, dash: true, width: 1, name: 'F₂(2/3) = 1/3' }],
      marks: [{ x: b, y: N.num(me.s1), color: '#000', label: 'b = ' + b, dy: 16 }, { x: b, y: N.num(me.s2), color: '#000', label: 'b = ' + b, dy: -10 }],
      legend: true }));
    var text = 'For every b = ' + D.bmin + ' … ' + D.bmax + ' the browser cuts the sections at θ = 1/3 and 2/3 from the exact cells and compares: A(1/3) = (3b+1)/(3b+2) ' + ok(rows.every(function (r) { return r.o1; })) +
      ', A(2/3) = (b+3)/(3b+4) ' + ok(rows.every(function (r) { return r.o2; })) + '. At b = ' + b + ': A(1/3) = ' + N.txt(me.s1) + ' = 1 − 1/' + (3 * b + 2) + ', A(2/3) = ' + N.txt(me.s2) +
      ' = 1/3 + ' + N.txt(me.ex) + ' (= 5/(9b+12)). As in the proof, the section at θ = p/3 is ' + (3 * b + 2) + ' (resp. ' + (3 * b + 4) + ') cells of length 1/3 ' + ok(okN1 && okN2) +
      '; at θ = 1/3 only one cell is singleton ' + ok(okN1) + '. The second-peak excess times b tends to 5/9: here b·(A(2/3) − 1/3) = ' + (b * N.num(me.ex)).toFixed(4) + '.';
    var trows = rows.filter(function (r) { return r.b <= 6 || r.b % 6 === 0 || r.b === b; }).map(function (r) {
      return [r.b, N.txt(r.s1), ok(r.o1), N.txt(r.s2), ok(r.o2), N.txt(r.ex), (r.b * N.num(r.ex)).toFixed(4)];
    });
    return { text: text, plots: [svg, fig('The cells of the two peak sections at b = ' + b + ' (coloured: non-singleton fibre)', st1.svg + st2.svg)], bad: bad,
             table: table(['b', 'A(1/3)', '= (3b+1)/(3b+2)', 'A(2/3)', '= (b+3)/(3b+4)', 'A(2/3) − 1/3', 'b·excess'], trows),
             csv: { name: 'peaks_a2.csv', head: ['b', 'A_1_3', 'A_2_3'], rows: rows.map(function (r) { return [r.b, N.txt(r.s1), N.txt(r.s2)]; }) } };
  }
  function randomPeaks() { return { b: String(D.bmin + Math.floor(Math.random() * (D.bmax - D.bmin + 1))) }; }

  // ======================================================================= 3. the landscape b × θ (thm:profile)
  function runLandscape(v) {
    var F3 = D.fig3, lo = intIn(v.lo, F3.bs[0], F3.bs[F3.bs.length - 1]), hi = intIn(v.hi, F3.bs[0], F3.bs[F3.bs.length - 1]);
    if (lo === null || hi === null || hi - lo < 2) return { error: 'Choose 3 ≤ b from < b to ≤ 24 with at least three rows (Figure 3 of the paper uses 3 … 24).' };
    var bs = [], grid = [], bad = false, mismatch = 0, okPeaks = true, okDiag = true, devs = [];
    for (var b = lo; b <= hi; b++) {
      var S = ambOf(b), i = F3.bs.indexOf(b), row = [];
      F3.ks.forEach(function (k, j) {
        var A = N.section(b, k, F3.den, S).A;
        if (!N.eq(A, F3.A[i][j])) mismatch++;
        row.push(A);
      });
      if (!N.eq(row[15], N.peak1(b)) || !N.eq(row[31], N.peak2(b))) okPeaks = false;   // k = 16, 32 of 48
      if (row[47][0] !== 0) okDiag = false;                                            // k = 48: θ = 1
      var dev = 0; F3.ks.forEach(function (k, j) { if (k >= 6) dev = Math.max(dev, Math.abs(N.num(row[j]) - N.num(N.F2(k, F3.den)))); });
      devs.push(dev); bs.push(b); grid.push(row);
    }
    bad = mismatch > 0 || !okPeaks || !okDiag;
    var Xt = function (t) { return t * 1.65; }, Yb = function (b) { return (b - 3) / 21 * 1.1; }, Za = function (z) { return z * 0.8; };
    var surf = grid.map(function (row, i) { return row.map(function (A, j) { return [Xt(F3.ks[j] / F3.den), Yb(bs[i]), Za(N.num(A))]; }); });
    var cols = grid.map(function (row) { return row.map(function (A) { return ramp(N.num(A)); }); });
    var items = [{ type: 'surface', grid: surf, colors: cols, opacity: 0.85, name: 'A₂,b(k/48), exact (faces: visual interpolation)' },
                 { type: 'curve', points: bs.map(function (b) { return [Xt(1 / 3), Yb(b), Za(N.num(N.peak1(b))) + 0.01]; }), color: VERM, width: 2.6, name: 'crest θ = 1/3: (3b+1)/(3b+2)' },
                 { type: 'curve', points: bs.map(function (b) { return [Xt(2 / 3), Yb(b), Za(N.num(N.peak2(b))) + 0.01]; }), color: ORANGE, width: 2.6, name: 'crest θ = 2/3: (b+3)/(3b+4)' }];
    var limit = []; for (var j = 1; j <= 48; j++) limit.push([Xt(j / 48), Yb(hi) + 0.06, Za(N.num(N.F2(j, 48)))]);
    items.push({ type: 'curve', points: limit, color: RUST, dash: true, width: 1.8, name: 'F₂(θ), the limit (drawn behind the last row)' });
    var frames = grid.map(function (row, i) {
      return [{ type: 'curve', points: row.map(function (A, j) { return [Xt(F3.ks[j] / F3.den), Yb(bs[i]), Za(N.num(A)) + 0.008]; }), color: '#000', width: 2.2, name: 'the row at the slider’s b' }];
    });
    var start = Math.max(0, bs.indexOf(12)) || 0;
    var spec = { title: 'A₂,b(θ) over (θ, b), θ = k/48, b = ' + lo + ' … ' + hi + ' · drag to turn', axes: ['θ (0 … 1)', 'b (' + lo + ' … ' + hi + ')', 'A'],
                 items: items, colorbar: { label: 'A₂,b(θ)', stops: [['0', ramp(0)], ['0.5', ramp(0.5)], ['1', ramp(1)]] },
                 slider: { label: 'b', values: bs, start: start, items: frames },
                 flat: function (f) { return flatRow(bs[f], grid[f]); } };
    function flatRow(b, row) {
      return fig('2D view: the row b = ' + b + ' against F₂', plot({
        title: 'A₂,' + b + '(k/48) and F₂', x0: 0, x1: 1, y0: 0, y1: 1.07, xt: [0, 0.25, 0.333, 0.5, 0.667, 0.75, 1], yt: [0, 0.25, 0.5, 0.75, 1],
        xl: 'θ', yl: 'ambiguous fraction', vx: [1 / 3, 2 / 3], W: 460, H: 300,
        series: [{ pts: (function () { var o = []; for (var j = 1; j <= 240; j++) o.push([j / 240, N.num(N.F2(j, 240))]); return o; })(), color: RUST, width: 2.4, name: 'F₂' },
                 { pts: row.map(function (A, j) { return [F3.ks[j] / F3.den, N.num(A)]; }), color: BLUE, dots: true, line: true, width: 1.2, name: 'b = ' + b + ', exact' }],
        marks: [{ x: 1 / 3, y: N.num(N.peak1(b)), color: VERM, label: N.txt(N.peak1(b)) }, { x: 2 / 3, y: N.num(N.peak2(b)), color: ORANGE, label: N.txt(N.peak2(b)), dy: -12 }],
        legend: true }));
    }
    var text = 'Figure 3 of the paper, recomputed in your browser: ' + bs.length + ' rows × ' + F3.ks.length + ' slopes θ = k/48, each an exact section from the enumerated fibres; ' +
      'every value equals the paper’s mesh from fig_perfil_3d.py ' + (mismatch ? '✗ (' + mismatch + ' differ)' : '✓') + '. Crests: A(1/3) = (3b+1)/(3b+2) and A(2/3) = (b+3)/(3b+4) on every row ' + ok(okPeaks) +
      '; the diagonal A(1) = 0 on every row ' + ok(okDiag) + '. The rows approach F₂ (corollary thm:profile, uniform O(1/b) on compact intervals): on [1/8, 1] the largest gap |A − F₂| goes from ' +
      devs[0].toFixed(3) + ' at b = ' + lo + ' to ' + devs[devs.length - 1].toFixed(3) + ' at b = ' + hi + ' (observation). The mesh vertices are exact; the faces between them are visual interpolation.';
    var trows = bs.map(function (b, i) { return [b, N.txt(grid[i][15]), N.txt(grid[i][31]), N.txt(grid[i][47]), devs[i].toFixed(4), (b * devs[i]).toFixed(3)]; });
    return { text: text, fig3d: [spec], bad: bad,
             table: table(['b', 'A(1/3)', 'A(2/3)', 'A(1)', 'max |A − F₂| on [1/8, 1]', 'b · max'], trows),
             csv: { name: 'landscape_a2.csv', head: ['b', 'k', 'theta', 'A_exact'],
                    rows: [].concat.apply([], bs.map(function (b, i) { return grid[i].map(function (A, j) { return [b, F3.ks[j], N.txt([F3.ks[j], 48]), N.txt(A)]; }); })) } };
  }
  function randomLandscape() { var lo = 3 + Math.floor(Math.random() * 15), hi = lo + 3 + Math.floor(Math.random() * (22 - lo)); return { lo: String(lo), hi: String(Math.min(24, hi)) }; }

  // ================================================================================================= wiring
  var LABS = { section: { run: runSection, random: randomSection }, peaks: { run: runPeaks, random: randomPeaks },
               landscape: { run: runLandscape, random: randomLandscape } };

  function slots3d(specs) {
    return [].concat(specs || []).map(function (_, k) {
      return '<div class="dk-pair" data-k="' + k + '"><div class="dk-3d" data-k="' + k + '"></div><div class="dk-2d" data-k="' + k + '"></div></div>';
    }).join('');
  }
  function mount3d(box, specs) {
    [].concat(specs || []).forEach(function (spec, k) {
      var el = box.querySelector('.dk-3d[data-k="' + k + '"]');
      if (!el || !spec) return;
      var kind = (window.LemmarioFigures || {})['3d'];
      if (!kind) { el.textContent = 'The 3D figure needs labjs/lab3d.js, which did not load.'; return; }
      kind.mount(el, spec);
      var el2 = box.querySelector('.dk-2d[data-k="' + k + '"]');
      if (!el2 || !spec.flat) return;
      var range = el.querySelector('input[type=range]'), val = el.querySelector('.l3-val'), last = -1;
      function redraw() {
        var f = range ? Number(range.value) : 0;
        if (f !== last) { last = f; el2.innerHTML = spec.flat(f); }
      }
      redraw();
      if (range) range.addEventListener('input', redraw);
      if (val && window.MutationObserver) new MutationObserver(redraw).observe(val, { childList: true, characterData: true, subtree: true });
    });
  }
  function values(box) {
    var v = {};
    box.querySelectorAll('[data-dk-in]').forEach(function (el) { v[el.getAttribute('data-dk-in')] = el.value; });
    return v;
  }
  function showRange(box) {
    box.querySelectorAll('[data-dk-show]').forEach(function (s) {
      var el = box.querySelector('[data-dk-in="' + s.getAttribute('data-dk-show') + '"]');
      if (el) s.textContent = el.value;
    });
  }
  function setValues(box, v) {
    Object.keys(v).forEach(function (k) { var el = box.querySelector('[data-dk-in="' + k + '"]'); if (el) el.value = v[k]; });
    showRange(box);
  }
  function tools(box, res) {
    var p = document.createElement('p');
    p.className = 'lm-tools';
    p.innerHTML = (res.csv ? '<button type="button" class="lm-csv">⬇ table as CSV</button> ' : '') +
      '<button type="button" class="lm-link">🔗 copy a link with these values</button> <span class="lm-toolmsg"></span>';
    var msg = p.querySelector('.lm-toolmsg'), csvb = p.querySelector('.lm-csv'), node = box.getAttribute('data-dk-node') || '';
    if (csvb) csvb.addEventListener('click', function () {
      var q = function (x) { x = String(x); return /[",\n]/.test(x) ? '"' + x.replace(/"/g, '""') + '"' : x; };
      var text = [res.csv.head].concat(res.csv.rows).map(function (r) { return r.map(q).join(','); }).join('\n');
      var a = document.createElement('a');
      a.href = URL.createObjectURL(new Blob([text + '\n'], { type: 'text/csv' }));
      a.download = res.csv.name || 'lab.csv';
      document.body.appendChild(a); a.click(); a.remove();
    });
    p.querySelector('.lm-link').addEventListener('click', function () {
      var url = location.href.split(/[?#]/)[0] + '?' + new URLSearchParams(Object.assign({ lab: node }, values(box))) + '#' + node;
      msg.setAttribute('data-url', url);
      var shown = function () {
        msg.innerHTML = '<input type="text" readonly size="40" value="' + esc(url).replace(/"/g, '&quot;') + '">';
        msg.querySelector('input').select();
      };
      if (navigator.clipboard && window.isSecureContext) navigator.clipboard.writeText(url).then(function () { msg.textContent = '✓ copied'; }, shown);
      else shown();
    });
    return p;
  }
  function show(box, lab) {
    // the result panels may have been emptied from outside (labweb clears .lm-out before each run): rebuild them
    var out = box.querySelector('.dk-out');
    if (out && !out.querySelector('.dk-text')) {
      out.innerHTML = '<div class="dk-plots lm-figs" data-lm-out></div><p class="dk-text" data-lm-out></p><div class="dk-tab" data-lm-out></div>';
    }
    var st = box.querySelector('.dk-status'), text = box.querySelector('.dk-text'), state = box.querySelector('.lm-state'),
        plots = box.querySelector('.dk-plots'), tab = box.querySelector('.dk-tab');
    st.className = 'dk-status'; st.textContent = 'Computing…';
    if (state) state.textContent = '⏳ computing…';
    var t0 = performance.now(), res;
    try { res = lab.run(values(box)); } catch (e) { res = { error: 'The computation failed: ' + (e && e.message || e) }; }
    var secs = ((performance.now() - t0) / 1000).toFixed(1);
    if (res.error) {
      st.className = 'dk-status err'; st.textContent = '⚠️ ' + res.error;
      if (state) state.textContent = '';
      text.textContent = ''; plots.innerHTML = ''; tab.innerHTML = '';
      return;
    }
    if (state) state.textContent = '✅ computed in ' + secs + ' s';
    st.textContent = res.bad ? '⚠️ Done, but a check FAILED (see below).' : '✅ Every check passed (exact integer arithmetic, in your browser).';
    if (res.bad) st.className = 'dk-status err';
    plots.innerHTML = slots3d(res.fig3d) + (res.plots || []).join('');
    mount3d(plots, res.fig3d);
    text.textContent = res.text;
    tab.innerHTML = res.table || '';
    tab.appendChild(tools(box, res));
  }
  function openLab(box) {
    for (var e = box; e; e = e.parentElement) if (e.tagName === 'DETAILS') e.open = true;
    box.scrollIntoView({ block: 'start' });
  }
  function wire(box) {
    var lab = LABS[box.getAttribute('data-dk-lab')];
    if (!lab) return;
    var go = function () { setTimeout(function () { show(box, lab); }, 0); };
    var run = box.querySelector('.dk-run');
    if (run) run.addEventListener('click', go);
    box.querySelectorAll('.dk-random').forEach(function (rnd) {
      rnd.addEventListener('click', function () { setValues(box, lab.random()); go(); });
    });
    var P = new URLSearchParams(location.search), linked = P.get('lab') === box.getAttribute('data-dk-node');
    if (linked) box.querySelectorAll('[data-dk-in]').forEach(function (el) {
      var k = el.getAttribute('data-dk-in');
      if (P.has(k)) el.value = P.get(k);
    });
    box.querySelectorAll('[data-dk-example]').forEach(function (btn) {
      btn.addEventListener('click', function () { setValues(box, JSON.parse(btn.getAttribute('data-dk-example'))); go(); });
    });
    box.querySelectorAll('[data-dk-in]').forEach(function (el) {
      el.addEventListener('keydown', function (e) { if (e.key === 'Enter') { e.preventDefault(); go(); } });
      if (el.tagName === 'SELECT') el.addEventListener('change', go);
      if (el.type === 'range') {   // the b slider: the number follows the thumb, the lab recomputes when it is released
        el.addEventListener('input', function () { showRange(box); });
        el.addEventListener('change', go);
      }
    });
    showRange(box);
    show(box, lab);
    if (linked) setTimeout(function () { openLab(box); }, 300);
  }
  function start() {
    if (!N) throw new Error('nucleo.js did not load (window.PerfilNucleo is missing)');
    if (!D) throw new Error('datos.js did not load (window.PerfilDatos is missing)');
    document.querySelectorAll('[data-dk-lab]').forEach(wire);
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start); else start();
})();
