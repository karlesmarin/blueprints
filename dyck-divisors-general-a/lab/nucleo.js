// encaje: núcleo aritmético exacto de los labs JS del blueprint dyck-divisors-general-a (Parte IV, a general): sección
// A_{a,b}(p/q) desde las fibras de datos.js, fase primaria U_a (definición y forma cerrada), multiconjunto Z(c) de la
// definición del paper, inyectividad central sobre las fibras, y las familias del segundo pico (Σ, Φ, reflexión).
// No es herramienta: lo comprueba labjs/control_js.js contra Python (lab/ref_python.json). Mirado: el catálogo
// (fibras_ambiguedad, labweb) y dyck-divisors-profile/labjs/nucleo.js (Parte III, a = 2), del que se copian las
// utilidades de fracciones y la sección, generalizadas a a cualquiera.
/* Every quantity is an exact fraction [num, den] of ordinary integers (all sizes here are far below 2^53). With
   θ = p/q every wall ρ − hθ of the section is an integer multiple of 1/q, so the whole section is integer arithmetic. */
(function () {
  'use strict';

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
  function parseVec(s) { return s.split(',').map(Number); }

  /* ---- the section {θ} × (0, b + aθ) at θ = p/q: walls ρ − hθ (|h| ≤ a, |ρ| ≤ b); on each piece the vector
     c_h = clip⌊Λ + hθ⌋ is read at the midpoint; the piece is ambiguous when c is in the set amb (strings 'c,c,…').
     Returns {A: ambiguous length / (b + aθ), L: ambiguous length, pieces, cut: [[l, r, c, isAmb]] in units 1/q}. */
  function section(a, b, p, q, amb, keep) {
    var top = q * b + a * p, walls = {}, list = [0, top];
    for (var h = -a; h <= a; h++) {
      for (var rho = -b; rho <= b; rho++) {
        var w = q * rho - h * p;
        if (w > 0 && w < top && !walls[w]) { walls[w] = 1; list.push(w); }
      }
    }
    list.sort(function (x, y) { return x - y; });
    var len = 0, cut = keep ? [] : null;
    for (var i = 0; i + 1 < list.length; i++) {
      var l = list[i], r = list[i + 1], M = l + r, c = [];
      for (h = -a; h <= a; h++) c.push(clip(fdiv(M + 2 * h * p, 2 * q), b));
      var isAmb = amb.has(c.join(','));
      if (isAmb) len += r - l;
      if (cut) cut.push([l, r, c, isAmb]);
    }
    return { A: red(len, top), L: red(len, q), pieces: list.length - 1, cut: cut };
  }

  /* ---- the primary phase function U_a(θ) = Σ_r w_{k^(r)}(θ), k^(r)_h = ⌊(r + h)/(a + 1)⌋, by its definition
     (the length of {u ∈ (0,1): ⌊u + hθ⌋ = k_h for all h}); θ = p/q, so the endpoints are multiples of 1/q. */
  function phaseWidth(a, k, p, q) {
    var lo = 0, hi = q;
    for (var h = -a; h <= a; h++) {
      lo = Math.max(lo, q * k[h + a] - h * p);
      hi = Math.min(hi, q * (k[h + a] + 1) - h * p);
    }
    return Math.max(0, hi - lo);   // in units 1/q
  }
  function pattern(a, r) { var k = []; for (var h = -a; h <= a; h++) k.push(fdiv(r + h, a + 1)); return k; }
  function U(a, p, q) {
    var tot = 0;
    for (var r = 0; r <= a; r++) tot += phaseWidth(a, pattern(a, r), p, q);
    return red(tot, q);
  }
  /* the three-piece formula of Theorem thm:K3 / Lemma lem:widths, for 0 < θ ≤ 1/a (null elsewhere) */
  function Uclosed(a, p, q) {
    var t = red(p, q);
    if (cmp(t, [0, 1]) <= 0 || cmp(t, [1, a]) > 0) return null;
    if (cmp(t, [1, a + 2]) <= 0) return mul([2, 1], t);
    if (cmp(t, [1, a + 1]) <= 0) return add(sub(mul([a * (a + 1), 1], t), [a, 1]), [1, 1]);
    return sub([a + 1, 1], mul([a * (a + 1), 1], t));
  }
  /* the constant of Theorem 1, read from the .tex by lab/hacer_datos.py (datos.js: excess.coef = [c2, c1, c0]) */
  function excessBound(a, coef) { return coef[0] * a * a + coef[1] * a + coef[2]; }

  /* ---- the multiset Z(c) of the K = (a+1)(b+1) values H_i(j) (Section 1), as a sorted array, and its key */
  function Z(a, b, c) {
    var out = [];
    for (var i = 0; i <= a; i++) for (var j = 0; j <= b; j++) {
      var s = 0;
      for (var l = 0; l <= a; l++) s += Math.min(b + 1, Math.max(0, c[a + i - l] + j + 1));
      out.push(s);
    }
    return out.sort(function (x, y) { return x - y; });
  }
  function sameMulti(x, y) {
    if (x.length !== y.length) return false;
    for (var i = 0; i < x.length; i++) if (x[i] !== y[i]) return false;
    return true;
  }
  function spread(c) { return Math.max.apply(null, c) - Math.min.apply(null, c); }

  /* ---- Theorem thm:E-intro on the stored fibres. Hypotheses on c: −1 ≤ c_h ≤ b − E and spread ≤ E. On d: −1 ≤ d_h ≤ b − 1
     and spread ≤ E. mode 'hyp' = both; 'nospread' = no spread bound on d; 'nomargin' = c only needs c_h ≤ b and d ≤ b.
     Returns the pairs (c, d) of a fibre with c ≠ d satisfying the chosen hypotheses. */
  function hypC(c, b, E, mode) {
    return Math.min.apply(null, c) >= -1 && Math.max.apply(null, c) <= (mode === 'nomargin' ? b : b - E) && spread(c) <= E;
  }
  function hypD(d, b, E, mode) {
    var top = mode === 'nomargin' ? b : b - 1;
    return Math.min.apply(null, d) >= -1 && Math.max.apply(null, d) <= top && (mode === 'nospread' || spread(d) <= E);
  }
  function pairs(fibres, b, E, mode) {
    var out = [];
    fibres.forEach(function (g) {
      var vs = g.map(parseVec);
      vs.forEach(function (c, i) {
        if (!hypC(c, b, E, mode)) return;
        vs.forEach(function (d, j) { if (i !== j && hypD(d, b, E, mode)) out.push([c, d]); });
      });
    });
    return out;
  }

  /* ---- slope 2/q: Σ = {2t + qs : 0 ≤ t ≤ a, s ≥ 0}, Φ(u) = #(Σ ∩ [0, u]) */
  function sigma(a, q, N) {
    var s = []; for (var u = 0; u <= N; u++) s.push(false);
    for (var t = 0; t <= a; t++) for (var k = 2 * t; k <= N; k += q) s[k] = true;
    return s;
  }
  function phi(a, q, N) {   // Φ(0..N)
    var s = sigma(a, q, N), out = [], c = 0;
    for (var u = 0; u <= N; u++) { if (s[u]) c++; out.push(c); }
    return { sig: s, Phi: out };
  }
  /* two-step vector c = (x, y, b, …, b), y = b − ρ (Lemma lem:twostep) and its row multiset (positive part) */
  function twoStep(a, b, x, rho) { var c = [x, b - rho]; for (var i = 0; i < 2 * a - 1; i++) c.push(b); return c; }
  function twoStepMulti(b, x, rho) {
    var D = b - x, out = [], i;
    for (i = 1; i <= rho; i++) out.push(i);
    for (i = 1; i <= D - rho; i++) out.push(i);
    for (i = D - rho + 2; i <= D + rho; i += 2) out.push(i);
    return out.sort(function (u, v) { return u - v; });
  }
  function rowsPos(a, b, c) {    // positive values of R_i(j) = Σ_{h=−i}^{a−i} min(b+1, max(0, j − c_h))
    var out = [];
    for (var i = 0; i <= a; i++) for (var j = 0; j <= b; j++) {
      var s = 0;
      for (var h = -i; h <= a - i; h++) s += Math.min(b + 1, Math.max(0, j - c[a + h]));
      if (s > 0) out.push(s);
    }
    return out.sort(function (u, v) { return u - v; });
  }
  /* the vector of the points (Λ, 2/q) with k < qΛ < k + 1 */
  function gVec(a, b, k, q) { var g = []; for (var h = -a; h <= a; h++) g.push(clip(fdiv(k + 2 * h, q), b)); return g; }
  /* Theorem thm:K6even / thm:K6odd: the data of an instance. even: a = 2r, q = a + 1, Δ = b − x; odd: a = 2r + 1, q = a + 2,
     Δ = ℓ(a+1) − 1 + ε. Returns {why} when the parameters are outside the theorem's range. */
  function family(a, b, par) {
    var r, q, x, D, T, k, rho;
    if (a % 2 === 0) {
      r = a / 2; q = a + 1; x = par.x; rho = r;
      if (x < -1 || x > Math.min(b - 3, b - a + 1)) return { why: 'x must satisfy −1 ≤ x ≤ min(b−3, b−a+1) = ' + Math.min(b - 3, b - a + 1) };
      D = b - x; T = D + 2 * r - 1; k = a * b + a + x;
    } else {
      r = (a - 1) / 2; q = a + 2; rho = r;
      var l = par.l, e = par.e;
      if (l < 1 || (e !== 0 && e !== 1)) return { why: 'need ℓ ≥ 1 and ε ∈ {0, 1}' };
      D = l * (a + 1) - 1 + e;
      if (D > b + 1) return { why: 'Δ = ℓ(a+1) − 1 + ε = ' + D + ' must be ≤ b + 1 = ' + (b + 1) };
      x = b - D; T = (l + 1) * q - 5 + e; k = q * b + 2 * a - T - 1;
    }
    var c = twoStep(a, b, x, rho), g = gVec(a, b, k, q);
    return { a: a, b: b, r: r, q: q, x: x, D: D, T: T, k: k, rho: rho, c: c, g: g };
  }
  /* realisability points: c at θ = y − x + 1/2, Λ = x + 1/4 + aθ (Lemma lem:twostep, needs Δ ≥ 2ρ − 1); g at θ = 2/q,
     Λ = (k + 1/2)/q. Exact: Λ + hθ as fractions, floors, clip. */
  function vectorAt(a, b, Lam, th) {
    var v = [];
    for (var h = -a; h <= a; h++) {
      var f = add(Lam, mul([h, 1], th));
      v.push(clip(fdiv(f[0], f[1]), b));
    }
    return v;
  }
  function pointC(a, b, x, rho) {
    var y = b - rho, th = [2 * (y - x) + 1, 2];
    var Lam = add(add([4 * x + 1, 4], mul([a, 1], th)), [0, 1]);
    return { th: th, Lam: Lam, vec: vectorAt(a, b, Lam, th) };
  }
  function pointG(a, b, k, q) { var th = [2, q], Lam = [2 * k + 1, 2 * q]; return { th: th, Lam: Lam, vec: vectorAt(a, b, Lam, th) }; }
  /* the multisets of the reflection identity (Figure 3): values Φ(u), 0 ≤ u ≤ T, minus Φ(T − v) for the gaps v of Σ
     (v ≤ T); and the values Φ(T − v), v ∈ Σ, v ≤ T, which Lemma lem:slope2 says is the positive part of the rows of g. */
  function reflection(a, q, T) {
    var P = phi(a, q, T), all = [], removed = [], gaps = [], viaSigma = [], u, v;
    for (u = 0; u <= T; u++) all.push(P.Phi[u]);
    for (v = 0; v <= T; v++) {
      if (!P.sig[v]) { gaps.push(v); removed.push(P.Phi[T - v]); } else viaSigma.push(P.Phi[T - v]);
    }
    var left = all.slice().sort(function (x, y) { return x - y; }), rem = removed.slice().sort(function (x, y) { return x - y; });
    var res = [], i = 0, j = 0;
    while (i < left.length) {
      if (j < rem.length && left[i] === rem[j]) { i++; j++; } else { res.push(left[i]); i++; }
    }
    return { P: P, gaps: gaps, removed: rem, remaining: res, viaSigma: viaSigma.sort(function (x, y) { return x - y; }),
             complete: j === rem.length };
  }
  /* the finite-b lower bounds of the proof of Theorem thm:K6 (length of the section at θ = 2/q) */
  function lowerPeak2(a, b) {
    if (a % 2 === 0) return a === 2 ? red(Math.max(0, b - 1), 3) : red(Math.max(0, b - a + 3), a + 1);
    return red(fdiv(b + 2, a + 1) + fdiv(b + 1, a + 1), a + 2);
  }
  function peak2Limit(a) { return a % 2 === 0 ? [1, a + 1] : [2, (a + 1) * (a + 2)]; }

  var api = { gcd: gcd, red: red, fdiv: fdiv, eq: eq, add: add, sub: sub, mul: mul, cmp: cmp, num: num, txt: txt, clip: clip,
              parseVec: parseVec, section: section, phaseWidth: phaseWidth, pattern: pattern, U: U, Uclosed: Uclosed,
              excessBound: excessBound, Z: Z, sameMulti: sameMulti, spread: spread, hypC: hypC, hypD: hypD, pairs: pairs,
              sigma: sigma, phi: phi, twoStep: twoStep, twoStepMulti: twoStepMulti, rowsPos: rowsPos, gVec: gVec,
              family: family, vectorAt: vectorAt, pointC: pointC, pointG: pointG, reflection: reflection,
              lowerPeak2: lowerPeak2, peak2Limit: peak2Limit };
  (typeof window !== 'undefined' ? window : globalThis).Perfil4Nucleo = api;
  if (typeof module !== 'undefined') module.exports = api;
})();
