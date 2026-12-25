// encaje: interfaz de los tres labs JS del blueprint dyck-divisors-general-a (Parte IV): formulario, ejemplos, 🎲,
// 3D giratorio primero con su vista 2D al lado, SVG, tabla, CSV y enlace; la aritmética exacta está en nucleo.js y los
// datos en datos.js (generado por lab/hacer_datos.py). Lo instala excovery.lemmario.labjs (engine = 'js'); sin red.
// Mirado: el catálogo (labweb solo prueba) y dyck-divisors-profile/labjs/labs.js (mismo cableado, copiado y adaptado).
/* Three labs, each a <div data-dk-lab="..."> written by labjs/lab_<name>.html, with result panels marked data-lm-out.
   Each computes its default input on first opening / after the load event (never while the page loads). The 3D figure comes first. */
(function () {
  'use strict';
  var N = window.Perfil4Nucleo, D = window.Perfil4Datos;
  var BLUE = '#256681', RUST = '#a84b30', VERM = '#D55E00', ORANGE = '#E69F00', GREY = '#B8C2CC', GREEN = '#1b7f4b',
      HEAD = '#e8eef3', ROW = '#f6f8fa';
  var AMB = {};
  function ambOf(a, b) {
    var k = a + ',' + b;
    if (!AMB[k]) { var s = new Set(); D.fib[a][b].forEach(function (g) { g.forEach(function (v) { s.add(v); }); }); AMB[k] = s; }
    return AMB[k];
  }
  function bmax(a) { return D.bmax[a]; }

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
    var i = Math.min(VIR.length - 2, Math.floor(t)), f = t - i;
    function h(s, o) { return parseInt(s.substr(1 + 2 * o, 2), 16); }
    var out = '#';
    for (var o = 0; o < 3; o++) { var v = Math.round(h(VIR[i], o) * (1 - f) + h(VIR[i + 1], o) * f); out += (v < 16 ? '0' : '') + v.toString(16); }
    return out;
  }
  function svgOpen(W, H, label) { return '<svg class="dk-svg" viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="' + esc(label) + '">'; }
  function fig(cap, body) { return '<figure class="dk-fig"><figcaption>' + cap + '</figcaption>' + body + '</figure>'; }
  function ok(x) { return x ? '✓' : '✗'; }
  function vtxt(c) { return '(' + c.join(', ') + ')'; }

  /* a plain 2D plot: series [{pts: [[x, y]], color, width, dash, dots, name}], vertical guides vx, marked points marks */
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
        out.push('<path d="' + d + '" fill="none" stroke="' + s.color + '" stroke-width="' + (s.width || 1.6) + '"' + (s.dash ? ' stroke-dasharray="6 4"' : '') + '/>');
      }
      if (s.dots) pts.forEach(function (p) {
        out.push('<circle cx="' + X(p[0]).toFixed(1) + '" cy="' + Y(p[1]).toFixed(1) + '" r="' + (s.r || 2.2) + '" fill="' + s.color + '"/>');
      });
    });
    (o.marks || []).forEach(function (m) {
      out.push('<circle cx="' + X(m.x).toFixed(1) + '" cy="' + Y(m.y).toFixed(1) + '" r="5" fill="#fff" stroke="' + m.color + '" stroke-width="2.4"/>');
      if (m.label) out.push('<text x="' + (X(m.x) + (m.dx || 8)).toFixed(1) + '" y="' + (Y(m.y) + (m.dy || -8)).toFixed(1) + '" font-size="11.5" font-weight="700" fill="' + m.color + '"' + (m.anchor ? ' text-anchor="' + m.anchor + '"' : '') + '>' + esc(m.label) + '</text>');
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

  // =============================================================== 1. the primary phase (the primary-phase theorem, the lower-bound theorem, the phase-widths lemma)
  var KS = []; for (var k0 = 1; k0 <= 60; k0++) KS.push(k0);      // θ = k/60 in (0, 1]
  function runPrimary(v) {
    var a = intIn(v.a, 2, 5);
    if (a === null) return { error: 'a must be an integer from 2 to 5 (the exact fibres in the page go that far).' };
    var b = intIn(v.b, a + 1, bmax(a));
    if (b === null) return { error: 'For a = ' + a + ', b must be an integer from ' + (a + 1) + ' to ' + bmax(a) + ' (the exact fibres in the page go that far).' };
    var t = fracIn(v.theta);
    if (!t || t[0] <= 0 || N.cmp(t, [1, 1]) > 0 || t[1] > 2000) return { error: 'θ must be a fraction p/q with 0 < p/q ≤ 1 and q ≤ 2000, e.g. 1/5.' };
    var S = ambOf(a, b), bound = N.excessBound(a, D.excess.coef), strip = [1, a];
    // all rows b' = a+1 .. bmax(a) at θ = k/60: the 3D landscape, and the lower bound L ≥ b'U everywhere on it
    var rows = [], lowerBad = 0, nLower = 0, stripBad = 0, nStrip = 0, maxEx = [0, 1], minEx = null;
    for (var bb = a + 1; bb <= bmax(a); bb++) {
      var Sb = ambOf(a, bb), row = [];
      KS.forEach(function (k) {
        var s = N.section(a, bb, k, 60, Sb), u = N.U(a, k, 60), ex = N.sub(s.L, N.mul([bb, 1], u));
        row.push({ k: k, A: s.A, L: s.L, U: u });
        nLower++; if (N.cmp(ex, [0, 1]) < 0) lowerBad++;
        if (N.cmp([k, 60], strip) <= 0) {
          nStrip++;
          if (N.cmp(ex, [bound, 1]) > 0) stripBad++;
          if (N.cmp(ex, maxEx) > 0) maxEx = ex;
          if (!minEx || N.cmp(ex, minEx) < 0) minEx = ex;
        }
      });
      rows.push(row);
    }
    var closedBad = 0, nClosed = 0;
    KS.forEach(function (k) { var c = N.Uclosed(a, k, 60); if (c) { nClosed++; if (!N.eq(c, N.U(a, k, 60))) closedBad++; } });
    // your θ
    var me = N.section(a, b, t[0], t[1], S), Um = N.U(a, t[0], t[1]), Uc = N.Uclosed(a, t[0], t[1]);
    var excess = N.sub(me.L, N.mul([b, 1], Um)), inStrip = N.cmp(t, strip) <= 0;
    var okLow = N.cmp(excess, [0, 1]) >= 0, okUp = !inStrip || N.cmp(excess, [bound, 1]) <= 0, okCl = !inStrip || (Uc && N.eq(Uc, Um));
    var bad = lowerBad > 0 || stripBad > 0 || closedBad > 0 || !okLow || !okUp || !okCl;
    var text = 'a = ' + a + ', b = ' + b + ': R(' + a + ',' + b + ') = ' + D.R[a][b] + ' realisable cells, ' + D.fib[a][b].reduce(function (s, g) { return s + g.length; }, 0) +
      ' of them in a non-singleton fibre (from the supplement’s enumerator comun_num.fibras, which uses Part I). The section at θ is cut at its walls ρ − hθ and each piece is read at its midpoint in integer arithmetic. ' +
      'Your θ = ' + N.txt(t) + ': ambiguous length L_b = ' + N.txt(me.L) + ' over ' + me.pieces + ' pieces, A = ' + N.txt(me.A) + ' ≈ ' + N.num(me.A).toFixed(6) + '; the primary phase U_a(θ) = ' + N.txt(Um) +
      ' (by its definition, the sum of the ' + (a + 1) + ' phase widths)' + (Uc ? ' = ' + N.txt(Uc) + ' by the three-piece formula ' + ok(okCl) : (inStrip ? '' : '; beyond 1/a the paper gives no closed form')) +
      '; b·U_a = ' + N.txt(N.mul([b, 1], Um)) + '; L_b − b·U_a = ' + N.txt(excess) + ' = ' + N.num(excess).toFixed(4) + '. ' +
      'Lower bound (the lower-bound theorem) L_b ≥ b·U_a at this θ ' + ok(okLow) + '; at all ' + nLower + ' pairs (b′, θ = k/60) of the landscape ' + ok(lowerBad === 0) + ' (' + lowerBad + ' failures). ' +
      (inStrip ? 'Upper bound (the primary-phase theorem, θ ≤ 1/' + a + ') L_b − b·U_a ≤ ' + D.excess.text + ' = ' + bound + ' (the constant of the theorem, read from the paper’s .tex) ' + ok(okUp) + '; on the strip of the landscape (' + nStrip + ' pairs) the excess lies between ' + N.txt(minEx) + ' and ' + N.txt(maxEx) + ' (the paper’s Question K3⁺ reports at most 1 on its archived slopes; here an observation, the bound ' + bound + ' is far from sharp). ' : 'θ > 1/' + a + ': the primary-phase theorem does not apply here, only the lower bound. ') +
      'The three-piece formula equals the definition at the ' + nClosed + ' grid slopes θ = k/60 ≤ 1/' + a + ' ' + ok(closedBad === 0) + '.';
    // 3D: A_{a,b'}(k/60) over (θ, b′); the row b′ at the slider; U_a behind
    var Xt = function (th) { return th * 1.65; }, nb = bmax(a) - a, Yb = function (bp) { return (bp - a - 1) / Math.max(1, nb - 1) * 1.1; }, Za = function (z) { return z * 0.8; };
    var surf = rows.map(function (row, i) { return row.map(function (p) { return [Xt(p.k / 60), Yb(a + 1 + i), Za(N.num(p.A))]; }); });
    var cols = rows.map(function (row) { return row.map(function (p) { return ramp(N.num(p.A)); }); });
    var inS = [], outS = [];
    KS.forEach(function (k) { var pt = [Xt(k / 60), Yb(bmax(a)) + 0.06, Za(N.num(N.U(a, k, 60)))]; (N.cmp([k, 60], strip) <= 0 ? inS : outS).push(pt); });
    if (outS.length && inS.length) outS.unshift(inS[inS.length - 1]);
    var items = [{ type: 'surface', grid: surf, colors: cols, opacity: 0.85, name: 'A_{' + a + ',b}(k/60), exact (faces: visual interpolation)' },
                 { type: 'curve', points: inS, color: RUST, width: 2.4, name: 'U_' + a + '(θ) = F_' + a + '(θ) for θ ≤ 1/' + a + ' (the primary-phase theorem)' },
                 { type: 'curve', points: outS, color: '#7a7a7a', dash: true, width: 1.8, name: 'U_' + a + '(θ) = 0 beyond 1/' + a + ': the lower bound is empty there' }];
    var frames = rows.map(function (row, i) {
      return [{ type: 'curve', points: row.map(function (p) { return [Xt(p.k / 60), Yb(a + 1 + i), Za(N.num(p.A)) + 0.008]; }), color: '#000', width: 2.2, name: 'the row at the slider’s b' }];
    });
    var bs = rows.map(function (_, i) { return a + 1 + i; });
    var spec = { title: 'A_{' + a + ',b}(θ) over (θ, b), θ = k/60, b = ' + (a + 1) + ' … ' + bmax(a) + ' · drag to turn', axes: ['θ (0 … 1)', 'b (' + (a + 1) + ' … ' + bmax(a) + ')', 'A'],
                 items: items, colorbar: { label: 'A_{' + a + ',b}(θ)', stops: [['0', ramp(0)], ['0.5', ramp(0.5)], ['1', ramp(1)]] },
                 slider: { label: 'b', values: bs, start: Math.max(0, bs.indexOf(b)), items: frames },
                 flat: function (f) { return flatRow(bs[f], rows[f]); } };
    function flatRow(bp, row) {
      var lim = []; for (var j = 1; j <= 240; j++) lim.push([j / 240, N.num(N.U(a, j, 240))]);
      var vx = [1 / (a + 2), 1 / (a + 1), 1 / a];
      return fig('2D view: the row b = ' + bp + ' against U_' + a, plot({
        title: 'A_{' + a + ',' + bp + '}(k/60) and U_' + a, x0: 0, x1: 1, y0: 0, y1: 1.07, xt: [0, 0.25, 0.5, 0.75, 1], yt: [0, 0.25, 0.5, 0.75, 1],
        xl: 'θ', yl: 'ambiguous fraction', vx: vx, W: 460, H: 300,
        series: [{ pts: lim, color: RUST, width: 2.2, name: 'U_' + a + ' (dashed guides: 1/(a+2), 1/(a+1), 1/a)' },
                 { pts: row.map(function (p) { return [p.k / 60, N.num(p.A)]; }), color: BLUE, dots: true, line: true, width: 1.2, name: 'b = ' + bp + ', exact' }],
        legend: true }));
    }
    var marks = [[1, a + 2], [1, a + 1], [1, a], t];
    var trows = marks.map(function (m) {
      var s = N.section(a, b, m[0], m[1], S), u = N.U(a, m[0], m[1]);
      return [N.txt(m), N.txt(s.L), N.txt(N.mul([b, 1], u)), N.txt(N.sub(s.L, N.mul([b, 1], u))), N.txt(s.A), N.txt(u)];
    });
    return { text: text, fig3d: [spec], bad: bad,
             table: table(['θ', 'L_b(θ)', 'b·U_a(θ)', 'L_b − b·U_a', 'A_{a,b}(θ)', 'U_a(θ)'], trows) +
               '<p style="font-size:.9em">' + sw(BLUE) + ' exact sections (dots; segments and faces are visual interpolation) ' + sw(RUST) + ' U_a on the first strip ' + sw('#7a7a7a') + ' U_a beyond it.</p>',
             csv: { name: 'primary_a' + a + '_b' + b + '.csv', head: ['k', 'theta', 'A_exact', 'L_exact', 'U_exact'],
                    rows: rows[b - a - 1].map(function (p) { return [p.k, N.txt([p.k, 60]), N.txt(p.A), N.txt(p.L), N.txt(p.U)]; }) } };
  }
  function randomPrimary() {
    var a = 2 + Math.floor(Math.random() * 4), b = a + 1 + Math.floor(Math.random() * (bmax(a) - a)), q = 2 + Math.floor(Math.random() * 30), p = 1 + Math.floor(Math.random() * q);
    return { a: String(a), b: String(b), theta: N.txt(N.red(p, q)) };
  }

  // ============================================================== 2. central injectivity (the central injectivity theorem, central rigidity)
  var MODES = { hyp: 'the hypotheses of the central injectivity theorem', nospread: 'without the spread bound on d', nomargin: 'without any margin (coordinates up to b)' };
  function runCentral(v) {
    var a = intIn(v.a, 2, 5);
    if (a === null) return { error: 'a must be an integer from 2 to 5.' };
    var b = intIn(v.b, a + 1, bmax(a));
    if (b === null) return { error: 'For a = ' + a + ', b must be an integer from ' + (a + 1) + ' to ' + bmax(a) + '.' };
    var E = intIn(v.E, 1, 6);
    if (E === null) return { error: 'E must be an integer from 1 to 6.' };
    var mode = MODES[v.mode] ? v.mode : 'hyp';
    var fibres = D.fib[a][b], parsed = fibres.map(function (g) { return g.map(N.parseVec); });
    var total = parsed.reduce(function (s, g) { return s + g.length; }, 0);
    // table over E = 1..6 and the three modes
    var Es = [1, 2, 3, 4, 5, 6], counts = {}, bad = false;
    Es.forEach(function (e) { counts[e] = {}; Object.keys(MODES).forEach(function (m) { counts[e][m] = N.pairs(fibres, b, e, m).length; }); });
    var hypBad = Es.some(function (e) { return counts[e].hyp !== 0; });
    bad = hypBad;
    // the pairs of the chosen mode: check their words really coincide, c ≠ d (the theorem says: none for 'hyp')
    var P = N.pairs(fibres, b, E, mode), wordsOk = P.every(function (p) { return N.sameMulti(N.Z(a, b, p[0]), N.Z(a, b, p[1])) && p[0].join() !== p[1].join(); });
    if (!wordsOk) bad = true;
    var nC = parsed.reduce(function (s, g) { return s + g.filter(function (c) { return N.hypC(c, b, E, 'hyp'); }).length; }, 0);
    var text = 'a = ' + a + ', b = ' + b + ': ' + fibres.length + ' non-singleton fibres with ' + total + ' ambiguous cells (supplement enumerator comun_num.fibras). Hypotheses of the central injectivity theorem with E = ' + E +
      ': c has −1 ≤ c_h ≤ b − E and spread ≤ E; d has −1 ≤ d_h ≤ b − 1 and spread ≤ E; the theorem says no such pair with c ≠ d has Z(c) = Z(d). Here ' + nC + ' ambiguous cells meet the hypotheses on c, and the number of ordered pairs (c, d) in a common fibre meeting all of them is ' + counts[E].hyp + ' ' + ok(counts[E].hyp === 0) +
      ' (for every E = 1 … 6 at this (a, b): ' + ok(!hypBad) + '). ' +
      'Chosen view: ' + MODES[mode] + ': ' + P.length + ' pairs' + (P.length ? ', every one with Z(c) = Z(d) recomputed from the definition and c ≠ d ' + ok(wordsOk) : '') + '. ' +
      (mode === 'hyp' ? 'With a hypothesis removed, pairs appear (see the table): at this (a, b, E) ' + counts[E].nospread + ' pairs without the spread bound on d and ' + counts[E].nomargin + ' without any margin; the paper’s the margin question asks whether the margin can be replaced by c_h ≤ b − 1 (here an observation on the stored fibres, not a proof).' :
        'The partner of every such pair lies outside the hypotheses of the theorem, as it must.');
    // 3D: each ambiguous cell at (c_{-a}, spread, c_a); the slider is E; cells meeting the hypotheses linked to their partners
    var xr = b + 2, X = function (c) { return (c[0] + 1) / xr * 1.6; }, Ysp = function (c) { return N.spread(c) / (2 * b + 2) * 1.2; }, Zt = function (c) { return (c[2 * a] + b + 1) / (2 * b + 1) * 0.9; };
    var P3 = function (c) { return [X(c), Ysp(c), Zt(c)]; };
    var frames = Es.map(function (e) {
      var cen = [], lin = [], oth = [];
      parsed.forEach(function (g) {
        g.forEach(function (c, i) {
          if (N.hypC(c, b, e, mode)) {
            cen.push(P3(c));
            g.forEach(function (d, j) { if (i !== j && lin.length < 150) lin.push([P3(c), P3(d)]); });
          } else oth.push(P3(c));
        });
      });
      var its = [{ type: 'points', points: cen, color: GREEN, marker: 'star', size: 5, name: 'cells meeting the hypotheses on c (E = ' + e + '): ' + cen.length }];
      lin.forEach(function (l, i) { its.push({ type: 'curve', points: l, color: VERM, width: 1.2, name: i === 0 ? 'link from such a cell to a partner in its fibre' : undefined }); });
      its.push({ type: 'points', points: oth, color: GREY, marker: 'dot', size: 2.4, opacity: 0.8, name: 'other ambiguous cells' });
      return its;
    });
    function flatPairs(e) {
      var pp = N.pairs(fibres, b, e, mode), rowsT = pp.slice(0, 6).map(function (p) { return [vtxt(p[0]), vtxt(p[1]), N.spread(p[0]), N.spread(p[1]), ok(N.sameMulti(N.Z(a, b, p[0]), N.Z(a, b, p[1])))]; });
      return fig('2D view: pairs (c, d) in a common fibre, E = ' + e + ', ' + MODES[mode] + ': ' + pp.length + ' pairs',
        pp.length ? table(['c (meets the hypotheses on c)', 'd', 'spread c', 'spread d', 'Z(c) = Z(d)'], rowsT) : '<p>No pair: every partner of a cell meeting the hypotheses lies outside them, as the central injectivity theorem says.</p>');
    }
    var spec = { title: 'Ambiguous cells of a = ' + a + ', b = ' + b + ' as (c₋ₐ, spread, cₐ), slider E · drag to turn', axes: ['c₋ₐ', 'spread', 'cₐ'],
                 items: [], slider: { label: 'E', values: Es, start: E - 1, items: frames },
                 flat: function (f) { return flatPairs(Es[f]); } };
    var trows = Es.map(function (e) { return [e, counts[e].hyp, counts[e].nospread, counts[e].nomargin]; });
    return { text: text, fig3d: [spec], bad: bad,
             table: table(['E', 'pairs with the hypotheses of the theorem (must be 0)', 'without the spread bound on d', 'without any margin'], trows) +
               '<p style="font-size:.9em">' + sw(GREEN) + ' ambiguous cells meeting the hypotheses on c ' + sw(VERM) + ' links to their partners ' + sw(GREY) + ' other ambiguous cells. Pairs are ordered pairs (c, d) in one fibre; the figure draws at most 150 links.</p>',
             csv: { name: 'central_a' + a + '_b' + b + '.csv', head: ['E', 'pairs_hyp', 'pairs_no_spread_bound', 'pairs_no_margin'], rows: trows } };
  }
  function randomCentral() {
    var a = 2 + Math.floor(Math.random() * 4), b = a + 1 + Math.floor(Math.random() * (bmax(a) - a)), E = 1 + Math.floor(Math.random() * 6), ms = Object.keys(MODES);
    return { a: String(a), b: String(b), E: String(E), mode: ms[Math.floor(Math.random() * ms.length)] };
  }

  // ============================================================= 3. second peak and reflection (the second-peak theorem, the even-a theorem/odd)
  function validPars(a, b) {
    var out = [], x, l, e;
    if (a % 2 === 0) { for (x = -1; x <= Math.min(b - 3, b - a + 1); x++) out.push({ x: x, D: b - x }); }
    else for (l = 1; l <= b + 1; l++) for (e = 0; e <= 1; e++) { var Dl = l * (a + 1) - 1 + e; if (Dl <= b + 1) out.push({ l: l, e: e, D: Dl }); }
    return out;
  }
  function runSecond(v) {
    var a = intIn(v.a, 2, 9);
    if (a === null) return { error: 'a must be an integer from 2 to 9.' };
    var b = intIn(v.b, a + 3, 60);
    if (b === null) return { error: 'b must be an integer from ' + (a + 3) + ' to 60.' };
    var even = a % 2 === 0, par;
    if (even) { var x = intIn(v.p1, -1, b); if (x === null) return { error: 'x must be an integer from −1 to b (the theorem needs x ≤ min(b−3, b−a+1)).' }; par = { x: x }; }
    else { var l = intIn(v.p1, 1, b + 1), e = intIn(v.p2, 0, 1); if (l === null || e === null) return { error: 'ℓ must be an integer ≥ 1 and ε ∈ {0, 1}.' }; par = { l: l, e: e }; }
    var f = N.family(a, b, par);
    if (f.why) return { error: 'Outside the range of the second-peak theorem' + (even ? 'even' : 'odd') + ': ' + f.why + '.' };
    var q = f.q, Zc = N.Z(a, b, f.c), Zg = N.Z(a, b, f.g), zeq = N.sameMulti(Zc, Zg), neq = f.c.join() !== f.g.join();
    var pc = N.pointC(a, b, f.x, f.rho), pg = N.pointG(a, b, f.k, f.q), okPc = pc.vec.join() === f.c.join(), okPg = pg.vec.join() === f.g.join();
    var R = N.reflection(a, q, f.T), rg = N.rowsPos(a, b, f.g), rc = N.rowsPos(a, b, f.c), tm = N.twoStepMulti(b, f.x, f.rho);
    var okSl = N.sameMulti(R.viaSigma, rg), okTs = N.sameMulti(rc, tm), okRef = R.complete && N.sameMulti(R.remaining, tm);
    // every instance of the family at this (a, b)
    var all = validPars(a, b), nAll = 0, badAll = 0;
    all.forEach(function (pp) {
      var ff = N.family(a, b, even ? { x: pp.x } : { l: pp.l, e: pp.e });
      nAll++;
      if (ff.why || !N.sameMulti(N.Z(a, b, ff.c), N.Z(a, b, ff.g)) || ff.c.join() === ff.g.join()) badAll++;
    });
    // finite-b bound against the exact section at θ = 2/q, when the fibres are in the page
    var lb = N.lowerPeak2(a, b), exact = null, okLb = true;
    if (D.fib[a] && D.fib[a][b]) { exact = N.section(a, b, 2, q, ambOf(a, b)); okLb = N.cmp(exact.L, lb) >= 0; }
    var lim = N.peak2Limit(a);
    // Table 2 from the archived exact sections
    var t2 = [], t2bad = false;
    Object.keys(D.arch).forEach(function (key) {
      var parts = key.split('|'), A = +parts[0], th = parts[1].split('/').map(Number), rows = D.arch[key].rows, bsA = Object.keys(rows).map(Number).sort(function (u, w) { return u - w; });
      var half = bsA.filter(function (bb) { return bb >= bsA[0] + (bsA[bsA.length - 1] - bsA[0]) / 2 && rows[bb + A + 1]; }), vals = {};
      half.forEach(function (bb) { vals[N.txt(N.red(rows[bb + A + 1][0] - rows[bb][0], (A + 1) * th[1]))] = 1; });
      var est = Object.keys(vals), lim2 = N.txt(N.peak2Limit(A)), okT = est.length === 1 && est[0] === lim2;
      if (!okT) t2bad = true;
      t2.push([A, parts[1], 'b = ' + bsA[0] + ' … ' + bsA[bsA.length - 1] + ' (' + D.arch[key].file + ')', est.join(', '), lim2, ok(okT)]);
    });
    var bad = !zeq || !neq || !okPc || !okPg || !okSl || !okTs || !okRef || badAll > 0 || !okLb || t2bad;
    var text = 'a = ' + a + ' (' + (even ? 'even: q = a + 1 = ' + q + ', the even-a theorem' : 'odd: q = a + 2 = ' + q + ', the odd-a theorem') + '), b = ' + b + ', ' + (even ? 'x = ' + f.x : 'ℓ = ' + par.l + ', ε = ' + par.e) +
      ', Δ = ' + f.D + ': c = ' + vtxt(f.c) + ', g = ' + vtxt(f.g) + ' (g is the vector of the points (Λ, 2/' + q + ') with ' + f.k + ' < ' + q + 'Λ < ' + (f.k + 1) + '). ' +
      'Z(c) and Z(g) recomputed from the definition: equal ' + ok(zeq) + ' (' + Zc.length + ' values), c ≠ g ' + ok(neq) + '. Realisability, exactly: c is the vector of (Λ, θ) = (' + N.txt(pc.Lam) + ', ' + N.txt(pc.th) + ') ' + ok(okPc) + ' (the two-step lemma); g of (' + N.txt(pg.Lam) + ', ' + N.txt(pg.th) + ') ' + ok(okPg) + '. ' +
      'Σ = {2t + qs : 0 ≤ t ≤ a, s ≥ 0}; T = ' + f.T + '; gaps of Σ up to T: ' + (R.gaps.length ? R.gaps.join(', ') : 'none') + '. the slope-2/q rows lemma: the positive rows of g are {Φ(T − v) : v ∈ Σ, v ≤ T} ' + ok(okSl) + '. the two-step lemma: the positive rows of c are {1…' + f.rho + '} ⊎ {1…' + (f.D - f.rho) + '} ⊎ {' + (f.D - f.rho + 2) + ', ' + (f.D - f.rho + 4) + ' … ' + (f.D + f.rho) + '} ' + ok(okTs) +
      '. Reflection identity (Figure 3): the values Φ(u), 0 ≤ u ≤ T, minus the values Φ(T − v) at the gaps v leave exactly that multiset ' + ok(okRef) + '. All ' + nAll + ' instances of the family at this (a, b) have Z(c) = Z(g) and c ≠ g ' + ok(badAll === 0) + '. ' +
      'Second-peak length at θ = 2/' + q + ': the proof’s lower bound is L_b ≥ ' + N.txt(lb) + (exact ? ', the exact section gives L_b = ' + N.txt(exact.L) + ' ' + ok(okLb) : ' (no exact section stored for this (a, b))') + '; the liminf bound of the second-peak theorem is ' + N.txt(lim) + '. ' +
      'Table 2 below recomputes the step-law estimates from the archived exact sections.';
    // 3D: three planes: Φ(u) with the reflected gap indices; the mirror; the remaining multiset against the two-step one
    var Tmax = 0, Vmax = 0;
    var frs = all.map(function (pp) {
      var ff = N.family(a, b, even ? { x: pp.x } : { l: pp.l, e: pp.e }), RR = N.reflection(a, ff.q, ff.T);
      Tmax = Math.max(Tmax, ff.T); Vmax = Math.max(Vmax, ff.D + ff.rho + 1);
      return { ff: ff, RR: RR };
    });
    var Xs = function (u) { return u / Math.max(1, Tmax) * 1.7; }, Zs = function (z) { return z / Math.max(1, Vmax) * 0.9; };
    var items = frs.map(function (fr) {
      var ff = fr.ff, RR = fr.RR, st = [], mir = [], rem = [], two = [], red = [], mgap = [], u;
      for (u = 0; u <= ff.T; u++) { st.push([Xs(u), 0, Zs(RR.P.Phi[u])]); mir.push([Xs(u), 1, Zs(RR.P.Phi[ff.T - u])]); }
      RR.gaps.forEach(function (g) { red.push([Xs(ff.T - g), 0, Zs(RR.P.Phi[ff.T - g])]); mgap.push([Xs(g), 1, Zs(RR.P.Phi[ff.T - g])]); });
      var tmm = N.twoStepMulti(b, ff.x, ff.rho);
      RR.remaining.forEach(function (z, ii) { rem.push([Xs(ii * ff.T / Math.max(1, RR.remaining.length - 1)), 2, Zs(z)]); });
      tmm.forEach(function (z, ii) { two.push([Xs(ii * ff.T / Math.max(1, tmm.length - 1)), 2.35, Zs(z)]); });
      return [{ type: 'curve', points: st, color: BLUE, width: 2, name: 'Φ(u), 0 ≤ u ≤ T (the staircase of Σ)' },
              { type: 'points', points: red, color: VERM, marker: 'star', size: 6, name: 'indices u = T − g, g a gap of Σ (removed)' },
              { type: 'curve', points: mir, color: '#6788a0', width: 1.6, dash: true, name: 'the reflection v ↦ Φ(T − v)' },
              { type: 'points', points: mgap, color: VERM, marker: 'dot', size: 4, name: 'the same removed values, at the gaps v' },
              { type: 'curve', points: rem, color: GREEN, width: 2.2, name: 'what remains, sorted' },
              { type: 'curve', points: two, color: ORANGE, width: 2, dash: true, name: 'the two-step multiset of the two-step lemma, sorted' }];
    });
    function flatRef(fr) {
      var ff = fr.ff, RR = fr.RR, ptsPhi = []; for (var u = 0; u <= ff.T; u++) ptsPhi.push([u, RR.P.Phi[u]]);
      return fig('2D view: Φ(u) for T = ' + ff.T + ' (Δ = ' + ff.D + '); removed indices u = T − g (gaps g = ' + (RR.gaps.join(', ') || 'none') + ') circled', plot({
        title: 'Φ(u) and the removed indices', x0: 0, x1: ff.T, y0: 0, y1: Math.max.apply(null, ptsPhi.map(function (p) { return p[1]; })) + 1, xt: [0, Math.round(ff.T / 2), ff.T], yt: [0, Math.round(RR.P.Phi[ff.T] / 2), RR.P.Phi[ff.T]],
        xl: 'u', yl: 'Φ(u)', W: 460, H: 280,
        series: [{ pts: ptsPhi, color: BLUE, dots: true, line: true, width: 1.2, r: 2.4 }],
        marks: RR.gaps.map(function (g) { return { x: ff.T - g, y: RR.P.Phi[ff.T - g], color: VERM, label: '' }; }) }));
    }
    var cur = all.findIndex(function (pp) { return pp.D === f.D && (even || (pp.l === par.l && pp.e === par.e)); });
    var spec = { title: 'The reflection identity for a = ' + a + ', b = ' + b + ' (Figure 3 of the paper), slider ' + (even ? 'Δ = b − x' : 'Δ = ℓ(a+1) − 1 + ε') + ' · drag to turn', axes: ['index u', 'plane', 'value'],
                 items: [], slider: { label: 'Δ', values: all.map(function (pp) { return pp.D + (even ? '' : ' (ℓ=' + pp.l + ', ε=' + pp.e + ')'); }), start: Math.max(0, cur), items: items },
                 flat: function (i) { return flatRef(frs[i]); } };
    return { text: text, fig3d: [spec], bad: bad,
             table: table(['a', 'θ', 'archived sections', 'step-law estimate (N_{b+a+1} − N_b)/((a+1)q), upper half of b', 'bound of the second-peak theorem', '='], t2) +
               '<p style="font-size:.9em">Table 2 of the paper, recomputed from the archived exact sections (supplement s2_*.json). In the figure: ' + sw(BLUE) + ' Φ ' + sw(VERM) + ' removed indices ' + sw(GREEN) + ' what remains ' + sw(ORANGE) + ' two-step multiset.</p>',
             csv: { name: 'second_peak_table2.csv', head: ['a', 'theta', 'estimate', 'bound'], rows: t2.map(function (r) { return [r[0], r[1], r[3], r[4]]; }) } };
  }
  function randomSecond() {
    var a = 2 + Math.floor(Math.random() * 8), b = a + 8 + Math.floor(Math.random() * 20), all = validPars(a, b), pp = all[Math.floor(Math.random() * all.length)];
    return a % 2 === 0 ? { a: String(a), b: String(b), p1: String(pp.x), p2: '0' } : { a: String(a), b: String(b), p1: String(pp.l), p2: String(pp.e) };
  }

  // ================================================================================================= wiring
  var LABS = window.Perfil4Labs = { primary: { run: runPrimary, random: randomPrimary }, central: { run: runCentral, random: randomCentral },
               second: { run: runSecond, random: randomSecond } };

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
      if (el.type === 'range') {   // the slider: the number follows the thumb, the lab recomputes when it is released
        el.addEventListener('input', function () { showRange(box); });
        el.addEventListener('change', go);
      }
    });
    showRange(box);
    // Nothing is computed while the page loads. The first run happens (a) when the <details> that holds the lab is opened,
    // or (b) shortly AFTER the load event if the lab is already visible (its own page, or a ?lab= link), never in the load path.
    var first = function () { if (!box.getAttribute('data-ran')) { box.setAttribute('data-ran', '1'); show(box, lab); } };
    var closed = null;
    for (var e = box.parentElement; e; e = e.parentElement) if (e.tagName === 'DETAILS' && !e.open) closed = e;
    if (closed && !linked) {
      var onT = function () { if (closed.open) { closed.removeEventListener('toggle', onT); setTimeout(first, 0); } };
      closed.addEventListener('toggle', onT);
    } else {
      var after = function () { setTimeout(first, 50); };
      if (document.readyState === 'complete') after(); else window.addEventListener('load', after);
    }
    box.__lmFirst = first;
    if (linked) setTimeout(function () { openLab(box); }, 300);
  }
  function start() {
    if (!N) throw new Error('nucleo.js did not load (window.Perfil4Nucleo is missing)');
    if (!D) throw new Error('datos.js did not load (window.Perfil4Datos is missing)');
    document.querySelectorAll('[data-dk-lab]').forEach(wire);
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start); else start();
})();
