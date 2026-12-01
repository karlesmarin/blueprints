// encaje: núcleo aritmético exacto de los labs JS del blueprint dyck-divisors-profile (Paper III, a = 2): sección
// A_{2,b}(p/q) desde los vectores ambiguos de datos.js, fases U₁, U₂ y F₂ (definición y forma cerrada), picos de la
// Proposición prop:peaks. No es herramienta: lo comprueba labjs/control_js.js contra Python (lab/ref_python.json).
// Mirado: dyck-divisors-rigidity/labjs/nucleo.js (Parte II, mismo papel; su section() es para a general y fibras
// propias, aquí basta el conjunto de celdas ambiguas que genera el enumerador del paper).
/* Every quantity is an exact fraction [num, den] of ordinary integers (all sizes here are far below 2^53). With
   θ = p/q every wall ρ − hθ of the section is an integer multiple of 1/q, so the whole section is integer arithmetic. */
(function () {
  'use strict';
  var A2 = 2;

  function gcd(x, y) { x = Math.abs(x); y = Math.abs(y); while (y) { var t = x % y; x = y; y = t; } return x; }
  function red(n, d) { if (d < 0) { n = -n; d = -d; } var g = gcd(n, d) || 1; return [n / g, d / g]; }
  function fdiv(n, d) { return (n - (((n % d) + d) % d)) / d; }       // floor(n/d), d > 0, exact
  function eq(f, g) { return f[0] * g[1] === g[0] * f[1]; }
  function add(f, g) { return red(f[0] * g[1] + g[0] * f[1], f[1] * g[1]); }
  function sub(f, g) { return red(f[0] * g[1] - g[0] * f[1], f[1] * g[1]); }
  function mul(f, g) { return red(f[0] * g[0], f[1] * g[1]); }
  function cmp(f, g) { var x = f[0] * g[1] - g[0] * f[1]; return x < 0 ? -1 : x > 0 ? 1 : 0; }
  function num(f) { return f[0] / f[1]; }
  function txt(f) { f = red(f[0], f[1]); return f[1] === 1 ? String(f[0]) : f[0] + '/' + f[1]; }

  function clip(v, b) { return Math.max(-b - 1, Math.min(b, v)); }

  /* The section {θ} × (0, b + 2θ) at θ = p/q: walls ρ − hθ (|h| ≤ 2, |ρ| ≤ b); on each piece the vector
     c_h = clip⌊Λ + hθ⌋ is read at the midpoint; the piece is ambiguous when c is in the set amb.
     Returns {A: [amb length, b + 2θ] as a fraction, L: ambiguous length, pieces, cut: [[l, r, c, isAmb]] in units 1/q}. */
  function section(b, p, q, amb, keep) {
    var top = q * b + A2 * p, walls = {}, list = [0, top];
    for (var h = -A2; h <= A2; h++) {
      for (var rho = -b; rho <= b; rho++) {
        var w = q * rho - h * p;
        if (w > 0 && w < top && !walls[w]) { walls[w] = 1; list.push(w); }
      }
    }
    list.sort(function (x, y) { return x - y; });
    var len = 0, cut = keep ? [] : null;
    for (var i = 0; i + 1 < list.length; i++) {
      var l = list[i], r = list[i + 1], M = l + r, c = [];
      for (h = -A2; h <= A2; h++) c.push(clip(fdiv(M + 2 * h * p, 2 * q), b));
      var isAmb = amb.has(c.join(','));
      if (isAmb) len += r - l;
      if (cut) cut.push([l, r, c, isAmb]);
    }
    return { A: red(len, top), L: red(len, q), pieces: list.length - 1, cut: cut };
  }

  /* Phase widths: the share of u in [0, 1) with floor pattern ⌊(r + n·h)/3⌋ (r = 0, 1, 2), as in
     n31_perfil_limite_a2.fase: n = 1 gives U₁ (the family O₁), n = 2 gives U₂ (the family G). */
  function phase(p, q, n) {
    var tot = 0;
    for (var r = 0; r < 3; r++) {
      var lo = 0, hi = q;
      for (var h = -A2; h <= A2; h++) {
        var k = fdiv(r + n * h, 3);
        lo = Math.max(lo, q * k - h * p);
        hi = Math.min(hi, q * (k + 1) - h * p);
      }
      tot += Math.max(0, hi - lo);
    }
    return red(tot, q);
  }
  function F2(p, q) { return add(phase(p, q, 1), mul(phase(p, q, 2), [1, 3])); }

  /* The closed form of F₂ (piecewise affine, breaks at 1/4, 1/3, 1/2, 2/3, 3/4, 1). */
  function F2closed(p, q) {
    var t = red(p, q);
    if (cmp(t, [0, 1]) <= 0) return [0, 1];
    if (cmp(t, [1, 4]) <= 0) return mul([2, 1], t);
    if (cmp(t, [1, 3]) <= 0) return sub(mul([6, 1], t), [1, 1]);
    if (cmp(t, [1, 2]) <= 0) return sub([3, 1], mul([6, 1], t));
    if (cmp(t, [2, 3]) <= 0) return sub(mul([2, 1], t), [1, 1]);
    if (cmp(t, [3, 4]) <= 0) return sub([5, 3], mul([2, 1], t));
    if (cmp(t, [1, 1]) <= 0) return mul([2, 3], sub([1, 1], t));
    return [0, 1];
  }

  /* Proposition prop:peaks (b ≥ 3). */
  function peak1(b) { return red(3 * b + 1, 3 * b + 2); }
  function peak2(b) { return red(b + 3, 3 * b + 4); }

  var api = { gcd: gcd, red: red, fdiv: fdiv, eq: eq, add: add, sub: sub, mul: mul, cmp: cmp, num: num, txt: txt,
              section: section, phase: phase, F2: F2, F2closed: F2closed, peak1: peak1, peak2: peak2 };
  (typeof window !== 'undefined' ? window : globalThis).PerfilNucleo = api;
  if (typeof module !== 'undefined') module.exports = api;
})();
