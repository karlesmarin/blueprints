# encaje: laboratorios del blueprint z2m-weighted-5x4 («Weighted displays in the 5×4 second-order Zarankiewicz
# problem»). El paper no tiene figuras calculadas (Fig. 1 es el embudo de cajas y Fig. 2 el esquema de la clase 60270),
# así que los labs van pegados a los lemas y regiones: fusión de estrellas, relé, regiones A, B, C, C' de 60270 y la
# región R de 9770. Fórmulas tomadas SOLO del .tex (§3, §5) y de a32_cobertura_exacta.py / paper_symbolic_checks.py del
# suplemento (copiadas aquí porque Pyodide no ve esos ficheros). lab/comprueba_lab.py las coteja con el suplemento.
# Catálogo mirado: sos_algebraico.caras (reducción facial; certifica IRREDUCIBILIDAD sin pesos, con cvxpy: no construye
# las Gram de las recetas ponderadas ni corre en Pyodide), identidad_nc / sympy (identidades, no dibujan); labweb prueba
# los labs después.
"""Labs of «Weighted displays in the 5×4 second-order Zarankiewicz problem».

    run_fusion   Lemma 7 (star fusion): S(θ) between the two Gram matrices of a star, its spectrum and its deficit
    run_relay    Lemma 10 (relay inequality): the 2×2 block of a 2-edge, the capacity 2c|λ| and the payment
    run_60270    Section 5: the regions A, B, C, C' of class 60270 for the weight you choose, and the Gram matrix of
                 the recipe that applies, with its rank and smallest eigenvalue
    run_9770     Section 5: the region R (and R_ext) of class 9770, the path, F and J, and the Gram matrix at its stop

Everything is computed from the formulas of the paper; membership in a region is decided in exact fractions, the Gram
matrices are built in floating point (square roots) and their rank is numerical."""
import json
import math
import random
from fractions import Fraction

import labkit as K

AZUL, NARANJA, VERDE, CIELO, AMARILLO, BERMELLON, PURPURA, GRIS = (
    '#0072B2', '#E69F00', '#009E73', '#56B4E9', '#C9B800', '#D55E00', '#CC79A7', '#999999')
REGION_COL = {'C': VERDE, "C'": CIELO, 'A': AZUL, 'B': PURPURA, 'none': BERMELLON}

EB = [0, 1, 4, 6, 8, 11, 13, 14, 17, 19]
EA = [0, 1, 2, 4, 7, 8, 13, 15, 18, 19]
PAIRS_60270 = [(2, 7), (3, 18), (9, 7), (12, 18)]
PAIRS_9770 = [(9, 3), (5, 14), (11, 6), (16, 14)]
RHO, KAP = [0, 4, 3, 2, 1], [1, 0, 3, 2]          # the symmetry of path B: rows (0,4,3,2,1), columns (1,0,3,2)


def sig(x):
    return 4 * RHO[x // 4] + KAP[x % 4]


def _np():
    import numpy
    return numpy


# ------------------------------------------------------------------------------------------------------ parsing
def _q(s):
    s = str(s).strip().replace('−', '-')
    return Fraction(s)


def parse_weights(text, names, what):
    """'100' (all), 'a, b, …' (one per name) or either followed by overrides 'name = value'. Returns {name: Fraction}."""
    toks = [t.strip() for t in str(text).replace(';', ',').split(',') if t.strip()]
    plain = [t for t in toks if '=' not in t]
    over = [t for t in toks if '=' in t]
    if len(plain) == 1:
        vals = {n: _q(plain[0]) for n in names}
    elif len(plain) == len(names):
        vals = {n: _q(v) for n, v in zip(names, plain)}
    else:
        raise ValueError('%s: give one value for all, or %d values (%s), then overrides like %s = 1/100'
                         % (what, len(names), ', '.join(names), names[0]))
    for t in over:
        k, v = [x.strip() for x in t.split('=', 1)]
        k = k.replace('λ', 'l')
        if k not in vals:
            raise ValueError('%s: unknown name %s (names: %s)' % (what, k, ', '.join(names)))
        vals[k] = _q(v)
    return vals


def _fmt(q):
    if isinstance(q, Fraction):
        if q.denominator == 1:
            return str(q.numerator)
        if q.denominator <= 10 ** 6 and abs(q.numerator) <= 10 ** 9:
            return '%d/%d' % (q.numerator, q.denominator)
        return '%.6g' % float(q)
    return '%.6g' % q


def _pad3(items, f=0.12):
    """Two invisible points that widen the 3D box, so that nothing is cut at any angle (as in bsr-m-four)."""
    lo, hi = [float('inf')] * 3, [float('-inf')] * 3
    for it in items:
        pts = [v for row in it['grid'] for v in row] if it['type'] == 'surface' else it['points']
        for v in pts:
            for i in range(3):
                lo[i], hi[i] = min(lo[i], v[i]), max(hi[i], v[i])
    r = max(hi[i] - lo[i] for i in range(3)) or 1.0
    return list(items) + [K.points3([[lo[i] - f * r for i in range(3)], [hi[i] + f * r for i in range(3)]], '',
                                    color='#ffffff', size=1, opacity=0.0)]


# --------------------------------------------------------------------------------- Gram matrices of a display
def gram0(e1, pairs, D, c, lam):
    """The displayed Gram matrix (20×20, floats): d_p on E1, c_e (e_u + λ_e e_v)(…)ᵀ for each 2-edge (u main, v secondary)."""
    np = _np()
    G = np.zeros((20, 20))
    for p in e1:
        G[p, p] = float(D[p])
    for e, (u, v) in enumerate(pairs):
        w = np.zeros(20)
        w[u], w[v] = 1.0, float(lam[e])
        G += float(c[e]) * np.outer(w, w)
    return G


def occupied(e1, pairs):
    return sorted(set(e1) | {x for uv in pairs for x in uv})


def rect(G, a, b, x, y, t):
    """[ab | xy]: add t to G_ab and subtract it from G_xy (a rectangle coordinate)."""
    assert sorted([a // 4, b // 4]) == sorted([x // 4, y // 4]) and sorted([a % 4, b % 4]) == sorted([x % 4, y % 4])
    for (i, j, s) in ((a, b, t), (x, y, -t)):
        G[i, j] += s
        if i != j:
            G[j, i] += s


def poly_residual(G, G0):
    """max |coefficient| of uᵀ(G − G0)u as a biquadratic form: 0 iff G represents the same polynomial."""
    coef = {}
    M = G - G0
    for i in range(20):
        for j in range(i, 20):
            key = (tuple(sorted([i // 4, j // 4])), tuple(sorted([i % 4, j % 4])))
            coef[key] = coef.get(key, 0.0) + (1 if i == j else 2) * M[i, j]
    return max(abs(v) for v in coef.values())


def spectrum(G, occ):
    np = _np()
    ev = np.linalg.eigvalsh(G[np.ix_(occ, occ)])
    top = max(abs(ev).max(), 1e-300)
    rank = int((ev > 1e-9 * top).sum())
    return [float(x) for x in ev], rank, float(ev.min()) / top


# ---------------------------------------------------------------------------------------- class 60270 (Section 5)
NAMES_D_EB = ['d%d' % p for p in EB]
NAMES_D_EA = ['d%d' % p for p in EA]
NAMES_C = ['c0', 'c1', 'c2', 'c3']
NAMES_L = ['l0', 'l1', 'l2', 'l3']


def refl(D, c, lam):
    return {x: D[sig(x)] for x in EB}, [c[1], c[0], c[3], c[2]], [lam[1], lam[0], lam[3], lam[2]]


def quantities_A(D, c, lam):
    """Path A (exact, Fractions): X² = d19 Δ2, C = 2c1|λ1|, f(x) = a0 + a1 x + a2 x²."""
    c0, c1, c2 = c[:3]
    l0, l1, l2 = lam[:3]
    L = c0 * l0 ** 2 + c2 * l2 ** 2
    D2, D9 = c0 * c2 * l2 ** 2 / L, c0 * c2 * l0 ** 2 / L
    m = D9 / D2
    return {'L': L, 'D2': D2, 'D9': D9, 'X2': D[19] * D2, 'C': 2 * c1 * abs(l1), 'm': m,
            'a0': D[17], 'a1': -2 * abs(l1) * D[13] / D[14], 'a2': D[13] / (c1 * D[14]) - m / D[11]}


def en_A(D, c, lam):
    """Membership in A = {X ≤ C} ∪ {min_[0,C] f ≤ 0}, exact (as a32_cobertura_exacta.py)."""
    Q = quantities_A(D, c, lam)
    if Q['X2'] <= Q['C'] ** 2:
        return True
    f = lambda x: Q['a0'] + Q['a1'] * x + Q['a2'] * x * x
    cand = [Fraction(0) if isinstance(Q['C'], Fraction) else 0.0, Q['C']]
    if Q['a2'] > 0:
        xv = -Q['a1'] / (2 * Q['a2'])
        if 0 <= xv <= Q['C']:
            cand.append(xv)
    return min(f(x) for x in cand) <= 0


def quantities_C(D, c, lam):
    """Recipe C (exact): x = −c0λ0, p = c1λ1, u², r², a, C_*, b, q², E (None where the recipe stops)."""
    c0, c1, c2, c3 = c
    l0, l1, l2, l3 = lam
    x, p = -c0 * l0, c1 * l1
    u2 = D[4] * (c1 - x ** 2 / D[6])
    r2 = D[13] * c1 * l1 ** 2
    a = c0 - p ** 2 / D[19]
    Cs = c0 * l0 ** 2 + c2 * l2 ** 2 - u2 / D[0]
    Q = {'x': x, 'p': p, 'u2': u2, 'r2': r2, 'a': a, 'Cs': Cs, 'b': None, 'q2': None, 'E': None}
    if Cs > 0:
        Q['b'] = c2 - (c2 * l2) ** 2 / Cs
        Q['q2'] = D[19] * a * Q['b'] / c0
        Q['E'] = D[17] - Q['q2'] / D[11] - r2 / D[14]
    return Q


def en_C(D, c, lam):
    Q = quantities_C(D, c, lam)
    if Q['u2'] < 0 or Q['a'] < 0 or Q['Cs'] <= 0:
        return False
    if Q['b'] < 0:
        return False
    return Q['E'] >= 0


def regions_60270(D, c, lam):
    Dr, cr, lr = refl(D, c, lam)
    return {'C': en_C(D, c, lam), "C'": en_C(Dr, cr, lr), 'A': en_A(D, c, lam), 'B': en_A(Dr, cr, lr)}


def first_region(reg):
    for k in ('C', "C'", 'A', 'B'):
        if reg[k]:
            return k
    return 'none'


def gram_C(D, c, lam, r_extra=0.0, q_sign=1.0):
    """The explicit Gram matrix of recipe C (full class, 16 cells). r_extra, q_sign: for the controls only."""
    Q = quantities_C(D, c, lam)
    G0 = gram0(EB, PAIRS_60270, D, c, lam)
    G = G0.copy()
    u = math.sqrt(max(0.0, float(Q['u2'])))
    q = q_sign * math.sqrt(max(0.0, float(Q['q2'])))
    r = math.sqrt(max(0.0, float(Q['r2']) + r_extra))
    for args in ((0, 7, 3, 4, u), (2, 7, 3, 6, float(Q['x'])), (2, 19, 3, 18, float(Q['p'])),
                 (9, 19, 11, 17, q), (13, 18, 14, 17, r)):
        rect(G, *args)
    return G, G0, Q


def path_A_stop(D, c, lam):
    """The stopping point x_fin of path A (floats): the first zero of f on [0, min(X, C)], else X (when X ≤ C)."""
    Q = quantities_A(D, c, lam)
    X, C = math.sqrt(float(Q['X2'])), float(Q['C'])
    a0, a1, a2 = float(Q['a0']), float(Q['a1']), float(Q['a2'])
    hi = min(X, C)
    roots = []
    if abs(a2) < 1e-300:
        if a1 != 0:
            roots = [-a0 / a1]
    else:
        disc = a1 * a1 - 4 * a2 * a0
        if disc >= 0:
            s = math.sqrt(disc)
            roots = [(-a1 - s) / (2 * a2), (-a1 + s) / (2 * a2)]
    roots = sorted(x for x in roots if 0 <= x <= hi * (1 + 1e-12))
    if roots:
        return min(roots[0], hi), 'the outer pivot f vanishes first', Q
    if X <= C:
        return X, 'full fusion (θ = 1) is reached', Q
    return None, 'no stop', Q


def gram_A(D, c, lam, q_sign=-1.0):
    """Path A at its stopping point on the subdisplay without (12,18), then the omitted square c3(u12 + λ3 u18)² added
    back. q_sign = −1 is the paper's pq = −d19 k θ; +1 is a control."""
    x, why, Q = path_A_stop(D, c, lam)
    if x is None:
        return None
    l0, l1, l2 = (float(v) for v in lam[:3])
    c1 = float(c[1])
    p = math.copysign(x, l1)
    q = q_sign * l0 * p / l2
    r = math.sqrt(max(0.0, float(D[13]) * x * (2 * abs(l1) - x / c1)))
    G0 = gram0(EB, PAIRS_60270, D, c, lam)
    G = G0.copy()
    for args in ((2, 19, 3, 18, p), (9, 19, 11, 17, q), (13, 18, 14, 17, r)):
        rect(G, *args)
    theta = x * x / float(Q['X2']) if Q['X2'] else 0.0
    return G, G0, {'x': x, 'theta': theta, 'why': why, 'X': math.sqrt(float(Q['X2'])), 'C': float(Q['C']),
                   'p': p, 'q': q, 'r': r}


def permute_back(G):
    """A Gram matrix of the reflected weights, carried back to the original cells: H[σx, σy] = G[x, y]."""
    np = _np()
    H = np.zeros((20, 20))
    for x in range(20):
        for y in range(20):
            H[sig(x), sig(y)] = G[x, y]
    return H


def build_60270(D, c, lam, which):
    """(G, G0, info) for the recipe which ∈ {A, B, C, C'}; None if not applicable."""
    if which in ('C', 'A'):
        if not regions_60270(D, c, lam)[which]:
            return None
        if which == 'C':
            G, G0, Q = gram_C(D, c, lam)
            return G, G0, {'Q': Q}
        return gram_A(D, c, lam)
    Dr, cr, lr = refl(D, c, lam)
    out = build_60270(Dr, cr, lr, 'C' if which == "C'" else 'A')
    if out is None:
        return None
    G, G0r, info = out
    return permute_back(G), gram0(EB, PAIRS_60270, D, c, lam), info


WEIGHT_NAMES_60270 = NAMES_D_EB + NAMES_C + NAMES_L


def weights_60270(p):
    Dn = parse_weights(p.get('d', '100'), NAMES_D_EB, 'd (cells 0,1,4,6,8,11,13,14,17,19)')
    cn = parse_weights(p.get('c', '1'), NAMES_C, 'c')
    ln = parse_weights(p.get('lam', '1'), NAMES_L, 'λ')
    D = {int(k[1:]): v for k, v in Dn.items()}
    c = [cn[n] for n in NAMES_C]
    lam = [ln[n] for n in NAMES_L]
    if any(v <= 0 for v in D.values()) or any(v <= 0 for v in c):
        raise ValueError('the weights d and c must be positive')
    if any(v == 0 for v in lam):
        raise ValueError('every λ must be nonzero (a 2-edge has λ ≠ 0)')
    return D, c, lam


def _set_weight(D, c, lam, name, val):
    D, c, lam = dict(D), list(c), list(lam)
    if name.startswith('d'):
        D[int(name[1:])] = val
    elif name.startswith('c'):
        c[int(name[1:])] = val
    else:
        lam[int(name[1:])] = val
    return D, c, lam


def _get_weight(D, c, lam, name):
    if name.startswith('d'):
        return D[int(name[1:])]
    return c[int(name[1:])] if name.startswith('c') else lam[int(name[1:])]


def _region_float(D, c, lam):
    """The same membership tests in floating point (for the maps only)."""
    Df = {k: float(v) for k, v in D.items()}
    return first_region(regions_60270(Df, [float(v) for v in c], [float(v) for v in lam]))


def run_60270(params):
    p = json.loads(params)
    try:
        D, c, lam = weights_60270(p)
    except (ValueError, ZeroDivisionError) as e:
        return K.error('Weights: %s.' % e)
    recipe = str(p.get('recipe', 'auto')).strip().replace('’', "'").replace('′', "'")
    if recipe not in ('auto', 'A', 'B', 'C', "C'"):
        return K.error("Recipe: auto, A, B, C or C'.")
    axes = [a.strip().replace('λ', 'l') for a in str(p.get('axes', 'd0, d19, d17')).split(',') if a.strip()]
    if len(axes) != 3 or len(set(axes)) != 3 or any(a not in WEIGHT_NAMES_60270 for a in axes):
        return K.error('Map axes: three different weight names among %s.' % ', '.join(WEIGHT_NAMES_60270))
    reg = regions_60270(D, c, lam)
    which = first_region(reg) if recipe == 'auto' else recipe
    QA, QC = quantities_A(D, c, lam), quantities_C(D, c, lam)
    # ---- 3D: a cube of weights around yours (three axes, log10 ± 1.5), coloured by the first region that holds
    n3 = 11
    vals0 = [_get_weight(D, c, lam, a) for a in axes]
    me = [round(math.log10(abs(float(v))), 3) for v in vals0]
    pts = {k: [] for k in REGION_COL}
    for i in range(n3):
        for j in range(n3):
            for k in range(n3):
                e = [-1.5 + 3.0 * t / (n3 - 1) for t in (i, j, k)]
                Dx, cx, lx = D, c, lam
                for a, v0, ee in zip(axes, vals0, e):
                    Dx, cx, lx = _set_weight(Dx, cx, lx, a, float(v0) * 10 ** ee)
                pts[_region_float(Dx, cx, lx)].append([round(m0 + ee, 3) for m0, ee in zip(me, e)])
    items = [K.points3(v, '%s (%d of %d)' % ('in none of the four' if k == 'none' else 'in ' + k.replace("'", '′'),
                                             len(v), n3 ** 3),
                       color=REGION_COL[k], size=4 if k != 'none' else 6, opacity=0.35 if k != 'none' else 0.9)
             for k, v in pts.items() if v]
    items.append(K.points3([me], 'your weight (%s)' % ('in none' if which == 'none' else 'in ' + first_region(reg)),
                           color='#000000', size=13, star=True))
    td = K.three_d(_pad3(items), 'Class 60270: the regions around your weight (log10 of %s)'
                   % ', '.join(a.replace('l', 'λ') for a in axes),
                   axes=tuple(a.replace('l', 'λ') for a in axes),
                   colorbar=K.colorbar('first region',
                                       stops=[[k.replace("'", '′'), REGION_COL[k]] for k in ('C', "C'", 'A', 'B')]
                                       + [['none', REGION_COL['none']]]))
    td['max_width'] = 900
    plots = [td]
    # ---- 2D: the slice of the first two axes
    n2 = 41
    xs, ys, cols = [], [], []
    for i in range(n2):
        for j in range(n2):
            e1, e2 = -2 + 4.0 * i / (n2 - 1), -2 + 4.0 * j / (n2 - 1)
            Dx, cx, lx = _set_weight(D, c, lam, axes[0], float(vals0[0]) * 10 ** e1)
            Dx, cx, lx = _set_weight(Dx, cx, lx, axes[1], float(vals0[1]) * 10 ** e2)
            xs.append(me[0] + e1)
            ys.append(me[1] + e2)
            cols.append(REGION_COL[_region_float(Dx, cx, lx)])
    series = [{'name': 'colour = first region (C green, C′ sky, A blue, B purple, none red)', 'x': xs, 'y': ys,
               'mode': 'points', 'colors': cols, 'size': 3.2},
              {'name': 'your weight', 'x': [me[0]], 'y': [me[1]], 'mode': 'points', 'color': '#000000', 'size': 6}]
    plots.append(K.svg_plot(series, title='Slice through your weight: %s and %s (log10, ± 2)'
                            % tuple(a.replace('l', 'λ') for a in axes[:2]),
                            xlabel='log10 |%s|' % axes[0].replace('l', 'λ'),
                            ylabel='log10 |%s|' % axes[1].replace('l', 'λ')))
    # ---- the recipe
    rows = [['A  (path: common neighbour 19, relay (3,18), payer 13)', 'yes' if reg['A'] else 'no',
             'X² = d19Δ2 = %s, C = 2c1|λ1| = %s, %s' % (_fmt(QA['X2']), _fmt(QA['C']),
                                                      'X ≤ C' if QA['X2'] <= QA['C'] ** 2 else 'X > C')],
            ['B  (the mirror of A)', 'yes' if reg['B'] else 'no', 'A at the reflected weight'],
            ['C  (two relays at once)', 'yes' if reg['C'] else 'no',
             'u² = %s, C_* = %s, a = %s, b = %s, E = %s' % (_fmt(QC['u2']), _fmt(QC['Cs']), _fmt(QC['a']),
                                                           _fmt(QC['b']) if QC['b'] is not None else '—',
                                                           _fmt(QC['E']) if QC['E'] is not None else '—')],
            ['C′ (the mirror of C)', 'yes' if reg["C'"] else 'no', 'C at the reflected weight']]
    txt = ('Class 60270 (E1 = %s; stars (2,7),(9,7) with centre 7 and (3,18),(12,18) with centre 18). Your weight is '
           'in %s (decided exactly, in fractions, by the closed formulas of Section 5). '
           % ('{' + ','.join(map(str, EB)) + '}',
              ', '.join(k.replace("'", '′') for k in ('A', 'B', 'C', "C'") if reg[k]) if any(reg.values())
              else 'none of A, B, C, C′'))
    if which == 'none' or not reg.get(which, False):
        if recipe != 'auto' and which != 'none':
            txt += 'The recipe %s does not apply here, so no Gram matrix is built. ' % which.replace("'", '′')
        else:
            txt += ('No recipe of the paper applies: the lab builds no Gram matrix. This does not mean the class is '
                    'irreducible at this weight: the regions are where the paper proves length ≤ 13, and their union '
                    'is not all weights (17 of 400 sampled weights and the rational w* lie outside). At w* a '
                    'numerical search of the supplement (a34) still finds an approximate rank-13 Gram matrix: '
                    'numerical evidence, not a proof. ')
        return K.result(txt, plots, K.table(['region', 'holds', 'exact quantities'], rows))
    G, G0, info = build_60270(D, c, lam, which)
    occ = occupied(EB, PAIRS_60270)
    ev, rank, mn = spectrum(G, occ)
    res = poly_residual(G, G0)
    scale = max(1.0, max(abs(float(v)) for v in list(D.values()) + c))
    if which in ('C', "C'"):
        Q = info['Q']
        pred = 11 + (1 if Q['E'] > 0 else 0) + (1 if Q['a'] + Q['b'] > 0 else 0)
        txt += ('Recipe %s: the Gram matrix with x = −c0λ0, p = c1λ1, u² = %s, r² = %s, q² = %s%s; the proof gives rank '
                '11 + [E > 0] + [a + b > 0] = %d. ' % (which.replace("'", '′'), _fmt(Q['u2']), _fmt(Q['r2']),
                                                     _fmt(Q['q2']), ' (computed at the reflected weight and carried '
                                                     'back by the symmetry)' if which == "C'" else '', pred))
    else:
        txt += ('Path %s: x = |p| runs from 0; X = %.6g (full fusion), C = %.6g (relay capacity). It stops at x = %.6g '
                '(θ = %.6g): %s. On the subdisplay without (12,18) the rank is at most 12; the omitted square adds '
                'one%s. ' % (which, info['X'], info['C'], info['x'], info['theta'], info['why'],
                             ' (computed at the reflected weight and carried back by the symmetry)' if which == 'B'
                             else ''))
        Dw, cw, lw = (D, c, lam) if which == 'A' else refl(D, c, lam)
        Q = quantities_A(Dw, cw, lw)
        top = max(info['X'], info['C']) * 1.05
        xx = [top * i / 200 for i in range(201)]
        fq = lambda x: float(Q['a0']) + float(Q['a1']) * x + float(Q['a2']) * x * x
        fx = [fq(x) for x in xx]
        plots.append(K.svg_plot([{'name': 'outer pivot f(x)', 'x': xx, 'y': fx, 'mode': 'line', 'color': AZUL},
                                 {'name': 'f = 0', 'x': [0, top], 'y': [0, 0], 'mode': 'line', 'color': GRIS},
                                 {'name': 'X (full fusion)', 'x': [info['X']] * 2, 'y': [min(fx + [0]), max(fx)],
                                  'mode': 'line', 'color': VERDE},
                                 {'name': 'C = 2c1|λ1| (relay capacity)', 'x': [info['C']] * 2,
                                  'y': [min(fx + [0]), max(fx)], 'mode': 'line', 'color': NARANJA},
                                 {'name': 'stop', 'x': [info['x']], 'y': [fq(info['x'])], 'mode': 'points',
                                  'color': BERMELLON, 'size': 6}],
                                title='Path %s: the outer pivot f along x = |p|' % which, xlabel='x = |p|',
                                ylabel='f(x)'))
    ok = rank <= 13 and mn > -1e-9 and res < 1e-9 * scale
    txt += ('Built here in floating point: polynomial residual %.1e, smallest eigenvalue %.2e (relative), numerical '
            'rank %d of 16 occupied cells: %s' % (res, mn, rank, 'a PSD Gram matrix of rank ≤ 13, so ℓ(P) ≤ 13 here.'
                                                  if ok else 'NOT a PSD Gram matrix of rank ≤ 13 (check the input).'))
    top_ev = max(abs(x) for x in ev)
    plots.append(K.svg_plot([{'name': 'eigenvalues of the Gram matrix (log10 |μ|; red: numerically zero)',
                              'x': list(range(1, len(ev) + 1)), 'y': [math.log10(max(abs(e), 1e-17)) for e in ev],
                              'mode': 'points', 'size': 4.5,
                              'colors': [BERMELLON if abs(e) <= 1e-9 * top_ev else AZUL for e in ev]}],
                            title='Spectrum of the Gram matrix of recipe %s: rank %d' % (which.replace("'", '′'), rank),
                            xlabel='index (ascending)', ylabel='log10 |eigenvalue|'))
    return K.result(txt, plots, K.table(['region', 'holds', 'exact quantities'], rows))


def random_60270():
    k = random.choice([1, 2, 3])
    f = lambda: _fmt(Fraction(10 ** random.uniform(-k, k)).limit_denominator(1000))
    return json.dumps({'d': ', '.join(f() for _ in EB), 'c': ', '.join(f() for _ in range(4)),
                       'lam': ', '.join(random.choice(['', '-']) + f() for _ in range(4)),
                       'recipe': random.choice(['auto', 'auto', 'auto', 'A', 'B', 'C', "C'"]),
                       'axes': random.choice(['d0, d19, d17', 'd6, d19, c1', 'd13, d14, l1', 'c0, c2, d19'])})


# ---------------------------------------------------------------------------------------- class 9770 (Section 5)
def weights_9770(p):
    Dn = parse_weights(p.get('d', '1'), NAMES_D_EA, 'd (cells 0,1,2,4,7,8,13,15,18,19)')
    cn = parse_weights(p.get('c', '1'), NAMES_C, 'c')
    ln = parse_weights(p.get('lam', '1'), NAMES_L, 'λ')
    D = {int(k[1:]): v for k, v in Dn.items()}
    c = [cn[n] for n in NAMES_C]
    lam = [ln[n] for n in NAMES_L]
    if any(v <= 0 for v in D.values()) or any(v <= 0 for v in c):
        raise ValueError('the weights d and c must be positive')
    if any(v == 0 for v in lam):
        raise ValueError('every λ must be nonzero')
    return D, c, lam


def quantities_9770(D, c, lam):
    """Exact: L, U, V, k, α² = d2U/λ2², the region R (α² ≤ 4c0²λ0²) and T = 4c0²λ0²/α²."""
    c0, c1, c2, c3 = c
    l0, l1, l2, l3 = lam
    L = c1 * l1 ** 2 + c3 * l3 ** 2
    U, V, k = c1 * c3 * l3 ** 2 / L, c1 * c3 * l1 ** 2 / L, c1 * c3 * l1 * l3 / L
    alpha2 = D[2] * U / l2 ** 2
    return {'L': L, 'U': U, 'V': V, 'k': k, 'alpha2': alpha2, 'cap2': 4 * c0 ** 2 * l0 ** 2,
            'inR': alpha2 <= 4 * c0 ** 2 * l0 ** 2, 'T': 4 * c0 ** 2 * l0 ** 2 / alpha2}


def FJ_poly(D, c, lam):
    """F and J as quadratics in x = √θ (floats): s = sgn(λ0) α x, F = d1c2 − α²x²,
    J = d0 − (d4/d7)(2|λ0|αx − α²x²/c0) − (d2V/d18)x²."""
    Q = quantities_9770(D, c, lam)
    a2 = float(Q['alpha2'])
    a = math.sqrt(a2)
    l0, c0 = abs(float(lam[0])), float(c[0])
    return {'F': (float(D[1]) * float(c[2]), 0.0, -a2),
            'J': (float(D[0]), -2 * float(D[4]) * l0 * a / float(D[7]),
                  float(D[4]) * a2 / (c0 * float(D[7])) - float(D[2]) * float(Q['V']) / float(D[18]))}, Q


def FJ(D, c, lam, x):
    P, _ = FJ_poly(D, c, lam)
    return tuple(p0 + p1 * x + p2 * x * x for p0, p1, p2 in (P['F'], P['J']))


def stop_9770(D, c, lam):
    """First zero of F or J on [0, √T*] in x = √θ, else x = 1 if in R; None outside R_ext."""
    P, Q = FJ_poly(D, c, lam)
    xhi = math.sqrt(min(1.0, float(Q['T'])))
    best = None
    for name, (p0, p1, p2) in P.items():
        if abs(p2) < 1e-300:
            rts = [-p0 / p1] if p1 else []
        else:
            disc = p1 * p1 - 4 * p2 * p0
            rts = [] if disc < 0 else [(-p1 - math.sqrt(disc)) / (2 * p2), (-p1 + math.sqrt(disc)) / (2 * p2)]
        for r in rts:
            if 0 <= r <= xhi * (1 + 1e-12) and (best is None or r < best[0]):
                best = (min(r, xhi), name)
    if best is not None:
        return best[0], '%s vanishes first' % best[1], Q
    if Q['inR']:
        return 1.0, 'the path reaches θ = 1 (full fusion)', Q
    return None, 'the relay reaches its capacity at θ = T < 1 before F or J vanish', Q


def gram_9770(D, c, lam, x, h_sign=1.0):
    """The full 17-cell Gram matrix of the path at x = √θ (the paper's s, h, z, with the fixed-pair lift of row 6).
    h_sign = −1 is a control (the wrong sign of the fusion entry)."""
    Q = quantities_9770(D, c, lam)
    c0 = float(c[0])
    l0, l2 = float(lam[0]), float(lam[2])
    th = x * x
    s = math.copysign(math.sqrt(float(D[2]) * float(Q['U']) * th) / abs(l2), l0)
    h = (-float(D[2]) * float(Q['k']) * th / (l2 * s)) * h_sign if s != 0 else 0.0
    z = math.sqrt(max(0.0, float(D[4]) * (2 * l0 * s - s * s / c0)))
    G0 = gram0(EA, PAIRS_9770, D, c, lam)
    G = G0.copy()
    for i, j, v in ((2, 5, -l2 * s), (1, 11, s), (3, 9, c0 * l0 - s), (2, 16, -h), (0, 18, h), (3, 4, -z), (0, 7, z)):
        G[i, j] = G[j, i] = v
    for j in range(20):
        if j != 6:
            G[6, j] = G[j, 6] = l2 * G[11, j]
    G[6, 6] = l2 ** 2 * G[11, 11]
    return G, G0, {'s': s, 'h': h, 'z': z, 'theta': th}


def run_9770(params):
    p = json.loads(params)
    try:
        D, c, lam = weights_9770(p)
    except (ValueError, ZeroDivisionError) as e:
        return K.error('Weights: %s.' % e)
    x, why, Q = stop_9770(D, c, lam)
    Ts = min(1.0, float(Q['T']))
    occ = occupied(EA, PAIRS_9770)
    # 3D: the path in the three rectangle coordinates (s, h, z), coloured green while F, J ≥ 0, with the stop
    n = 120
    xs = [math.sqrt(Ts) * i / n for i in range(n + 1)]
    pts, cols = [], []
    for xx in xs:
        inf = gram_9770(D, c, lam, xx)[2] if xx > 0 else {'s': 0.0, 'h': 0.0, 'z': 0.0}
        F, J = FJ(D, c, lam, xx)
        pts.append([inf['s'], inf['h'], inf['z']])
        cols.append(K.verdict(F >= -1e-12 and J >= -1e-12))
    good = [q for q, cc in zip(pts, cols) if cc == K.VERDICT['holds']]
    badp = [q for q, cc in zip(pts, cols) if cc != K.VERDICT['holds']]
    items = [K.curve3(good, 'the path while F, J ≥ 0 (all blocks PSD)', color=K.VERDICT['holds'], width=6)]
    if badp:
        items.append(K.curve3(([good[-1]] if good else []) + badp, 'beyond: F or J < 0, not PSD',
                              color=K.VERDICT['fails'], width=6))
    items.append(K.points3([pts[0]], 'start: G0 (θ = 0)', color=AZUL, size=10))
    if x is not None:
        inf = gram_9770(D, c, lam, x)[2] if x > 0 else {'s': 0.0, 'h': 0.0, 'z': 0.0}
        items.append(K.points3([[inf['s'], inf['h'], inf['z']]], 'stop: %s' % why, color='#000000', size=18,
                               star=True))
    else:
        items.append(K.points3([pts[-1]], 'end at θ = T: the relay is full, no block singular (no proof)',
                               color=K.VERDICT['fails'], size=14))
    td = K.three_d(_pad3(items), 'Class 9770: the path in the rectangle coordinates s (relay (9,3)), h (neighbour 2), z (payer 4)',
                   axes=('s', 'h', 'z'))
    td['max_width'] = 900
    th = [t * t for t in xs]
    FF = [FJ(D, c, lam, t) for t in xs]
    series = [{'name': 'F = d1c2 − s² (block (1,11))', 'x': th, 'y': [f for f, _ in FF], 'mode': 'line', 'color': AZUL},
              {'name': 'J = d0 − z²/d7 − h²/d18 (block (7,0,18))', 'x': th, 'y': [j for _, j in FF], 'mode': 'line',
               'color': NARANJA},
              {'name': 'zero', 'x': [0, Ts], 'y': [0, 0], 'mode': 'line', 'color': GRIS}]
    if x is not None:
        series.append({'name': 'stop', 'x': [x * x], 'y': [min(FJ(D, c, lam, x))], 'mode': 'points',
                       'color': BERMELLON, 'size': 6})
    fig = K.svg_plot(series, title='F and J along the path, θ ∈ [0, %s]' % ('1' if Ts >= 1 else 'T = %.4g' % Ts),
                     xlabel='θ', ylabel='value')
    rows = [['R: d2U/λ2² ≤ 4c0²λ0² (relay within capacity up to θ = 1)', 'yes' if Q['inR'] else 'no',
             ('%s ≤ %s' if Q['inR'] else '%s > %s') % (_fmt(Q['alpha2']), _fmt(Q['cap2']))],
            ['R_ext: R, or F or J vanishes on [0, T*]', 'yes' if x is not None else 'no', why]]
    txt = ('Class 9770 (E1 = {%s}; 2-edges (9,3), (5,14), {11,6} fixed, (16,14); weights (c, λ) numbered in this '
           'order). U = %s, V = %s, k = %s. ' % (','.join(map(str, EA)), _fmt(Q['U']), _fmt(Q['V']), _fmt(Q['k'])))
    plots = [td, fig]
    if x is None:
        txt += ('Your weight is outside R_ext: the relay (9,3) reaches its capacity 2c0|λ0| at θ = T = %.6g before F '
                'or J vanish, so this path proves nothing here; the paper has no other path for 9770, and the class '
                'stays open at this weight. ' % float(Q['T']))
        return K.result(txt, plots, K.table(['region', 'holds', 'why'], rows))
    G, G0, inf = gram_9770(D, c, lam, x)
    ev, rank, mn = spectrum(G, occ)
    res = poly_residual(G, G0)
    scale = max(1.0, max(abs(float(v)) for v in list(D.values()) + c))
    ok = rank <= 13 and mn > -1e-9 and res < 1e-9 * scale
    txt += ('Your weight is %s. The path stops at θ = %.6g (%s); there s = %.6g, h = %.6g, z = %.6g. Built here in '
            'floating point on the 17 occupied cells (row 6 is λ2 times row 11, the fixed pair): polynomial residual '
            '%.1e, smallest eigenvalue %.2e (relative), numerical rank %d: %s'
            % ('in R' if Q['inR'] else 'in R_ext but not in R', inf['theta'], why, inf['s'], inf['h'], inf['z'], res,
               mn, rank, 'a PSD Gram matrix of rank ≤ 13, so ℓ(P) ≤ 13.' if ok else
               'NOT a PSD Gram matrix of rank ≤ 13.'))
    return K.result(txt, plots, K.table(['region', 'holds', 'why'], rows))


def random_9770():
    k = random.choice([1, 2])
    f = lambda: _fmt(Fraction(10 ** random.uniform(-k, k)).limit_denominator(1000))
    return json.dumps({'d': ', '.join(f() for _ in EA), 'c': ', '.join(f() for _ in range(4)),
                       'lam': ', '.join(random.choice(['', '-']) + f() for _ in range(4))})


# ------------------------------------------------------------------------------------------- Lemma 7: star fusion
def fusion_matrix(c1, c2, l1, l2, t):
    """S(θ) = (1−θ)(c1aaᵀ + c2bbᵀ) + θ vvᵀ/L in the coordinates (ℓ1, ℓ2, z), exact for Fractions."""
    a, b = [1, 0, l1], [0, 1, l2]
    L = c1 * l1 ** 2 + c2 * l2 ** 2
    v = [c1 * l1 * a[i] + c2 * l2 * b[i] for i in range(3)]
    return [[(1 - t) * (c1 * a[i] * a[j] + c2 * b[i] * b[j]) + t * v[i] * v[j] / L for j in range(3)]
            for i in range(3)]


def fusion_checks(c1, c2, l1, l2, t):
    """The three claims of Lemma 7 and the two-square identity, in exact fractions."""
    L = c1 * l1 ** 2 + c2 * l2 ** 2
    S = fusion_matrix(c1, c2, l1, l2, t)
    S0 = fusion_matrix(c1, c2, l1, l2, Fraction(0))
    w = [l2, -l1, 0]
    deficit_ok = all(S0[i][j] - S[i][j] == t * c1 * c2 / L * w[i] * w[j] for i in range(3) for j in range(3))
    minor = S[0][0] * S[1][1] - S[0][1] ** 2
    ident = (c1 * c1 * l1 * l1 / L + c1 * c2 * l2 * l2 / L == c1 and c2 * c2 * l2 * l2 / L + c1 * c2 * l1 * l1 / L == c2
             and 2 * c1 * l1 * c2 * l2 / L - 2 * c1 * c2 * l2 * l1 / L == 0)
    return {'S': S, 'L': L, 'minor': minor, 'minor_ok': minor == c1 * c2 * (1 - t), 'deficit_ok': deficit_ok,
            'identity_ok': ident}


def run_fusion(params):
    p = json.loads(params)
    try:
        c1, c2, l1, l2, t = (_q(p.get(k, dflt)) for k, dflt in (('c1', '1'), ('c2', '1'), ('l1', '1'), ('l2', '1'),
                                                                 ('theta', '1/2')))
    except (ValueError, ZeroDivisionError):
        return K.error('Numbers only (fractions like 1/3 are fine).')
    if c1 <= 0 or c2 <= 0:
        return K.error('The weights c1, c2 must be positive.')
    if l1 == 0 or l2 == 0:
        return K.error('λ1 = 0 or λ2 = 0 is refused: a 2-edge has λ ≠ 0 (otherwise there is no star).')
    if not 0 <= t <= 1:
        return K.error('θ must lie in [0, 1].')
    np = _np()
    R = fusion_checks(c1, c2, l1, l2, t)
    S, L = R['S'], R['L']
    mu = np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in S]))
    rank = int((mu > 1e-12 * max(mu.max(), 1e-300)).sum())
    # 3D: the image of the unit ball under S(θ)^{1/2}, a flat ellipse in span(a, b), θ = 0, 0.1, …, 1 on the slider
    vals = [Fraction(k, 10) for k in range(11)]
    if t not in vals:
        vals = sorted(vals + [t])
    a3, b3 = [1.0, 0.0, float(l1)], [0.0, 1.0, float(l2)]
    vv = [float(c1 * l1) * a3[i] + float(c2 * l2) * b3[i] for i in range(3)]
    sL = math.sqrt(float(L))
    wn = math.sqrt(float(l1 * l1 + l2 * l2))

    def slide(tt):
        m, V = np.linalg.eigh(np.array([[float(x) for x in r] for r in fusion_matrix(c1, c2, l1, l2, tt)]))
        e1, e2 = V[:, 2] * math.sqrt(max(m[2], 0)), V[:, 1] * math.sqrt(max(m[1], 0))
        col = AZUL if tt < 1 else BERMELLON
        surf = K.surface3(lambda r, ph: [r * (math.cos(ph) * e1[i] + math.sin(ph) * e2[i]) for i in range(3)],
                          [k / 6 for k in range(7)], [2 * math.pi * k / 48 for k in range(49)],
                          name='S(θ)^{1/2}·(unit ball)', color=col, opacity=0.5)
        rim = K.curve3([[math.cos(ph) * e1[i] + math.sin(ph) * e2[i] for i in range(3)]
                        for ph in [2 * math.pi * k / 72 for k in range(73)]], 'rank %d at θ = %s'
                       % (2 if tt < 1 else 1, _fmt(tt)), color=col, width=3)
        dcap = math.sqrt(float(tt * c1 * c2 / L)) * wn
        dfc = K.curve3([[-dcap * float(l2) / wn, dcap * float(l1) / wn, 0],
                        [dcap * float(l2) / wn, -dcap * float(l1) / wn, 0]],
                       'deficit √(θc1c2/L)·w, on the leaves only', color=NARANJA, width=4)
        return [surf, rim, dfc]

    fixed = [K.curve3([[0, 0, 0], [x * math.sqrt(float(c1)) for x in a3]], '√c1·a, a = (1, 0, λ1)', color=VERDE,
                      width=2),
             K.curve3([[0, 0, 0], [x * math.sqrt(float(c2)) for x in b3]], '√c2·b, b = (0, 1, λ2)', color=PURPURA,
                      width=2),
             K.curve3([[0, 0, 0], [x / sL for x in vv]], 'v/√L (the merged square)', color=BERMELLON, width=3,
                      dash=True)]
    frames = [slide(tt) for tt in vals]
    pad = _pad3(fixed + [it for fr in frames for it in fr])[-1]     # one box for every frame: nothing jumps
    td = K.three_d(fixed + [pad], 'S(θ)^{1/2} on the unit ball: a disc in span(a, b) that closes onto the line of v '
                   'at θ = 1', axes=('ℓ1', 'ℓ2', 'z'),
                   slider={'label': 'θ', 'values': [_fmt(v) for v in vals], 'items': frames,
                           'start': vals.index(t)})
    td['max_width'] = 900
    # 2D: the spectrum of S(θ) and the two scalars of the lemma along θ
    ths = [k / 100 for k in range(101)]
    eigs = [np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in fusion_matrix(c1, c2, l1, l2, Fraction(k, 100))]))
            for k in range(101)]
    series = [{'name': 'eigenvalue %d of S(θ)' % (i + 1), 'x': ths, 'y': [float(e[i]) for e in eigs], 'mode': 'line',
               'color': [BERMELLON, NARANJA, AZUL][i]} for i in range(3)]
    series += [{'name': 'leaf minor c1c2(1 − θ)', 'x': ths, 'y': [float(c1 * c2) * (1 - x) for x in ths],
                'mode': 'line', 'color': VERDE},
               {'name': 'deficit eigenvalue θ(c1c2/L)(λ1² + λ2²)', 'x': ths,
                'y': [x * float(c1 * c2 / L * (l1 * l1 + l2 * l2)) for x in ths], 'mode': 'line', 'color': PURPURA},
               {'name': 'your θ', 'x': [float(t)] * 3, 'y': [float(m) for m in mu], 'mode': 'points',
                'color': '#000000', 'size': 5}]
    fig = K.svg_plot(series, title='Spectrum of S(θ) and the scalars of Lemma 7', xlabel='θ', ylabel='value')
    rows = [[['ℓ1', 'ℓ2', 'z'][i], '[' + ', '.join(_fmt(x) for x in S[i]) + ']', '%.6g' % mu[i]] for i in range(3)]
    yn = lambda b: 'yes' if b else 'NO'
    txt = ('Star with leaves ℓ1, ℓ2 and centre z: c1(u_ℓ1 + λ1u_z)² + c2(u_ℓ2 + λ2u_z)², L = c1λ1² + c2λ2² = %s. '
           'At θ = %s: S(θ) is PSD (smallest eigenvalue %.2e), rank %d (two for θ < 1, one at θ = 1); the leaf minor '
           'is %s = c1c2(1 − θ): %s; S(0) − S(θ) = θ(c1c2/L)wwᵀ with w = (λ2, −λ1, 0), exactly: %s; the two-square '
           'identity c1f1² + c2f2² = (1/L)(c1λ1f1 + c2λ2f2)² + (c1c2/L)(λ2f1 − λ1f2)², coefficient by coefficient: %s. '
           'The deficit lives on the leaves only (no centre term): it is what the rest of the Gram matrix must '
           'absorb, through a direct rectangle, a fixed pair or a common neighbour (the three channels of Section 3). '
           'Move the slider: the disc flattens onto the line of v.'
           % (_fmt(L), _fmt(t), mu[0], rank, _fmt(R['minor']), yn(R['minor_ok']), yn(R['deficit_ok']),
              yn(R['identity_ok'])))
    return K.result(txt, [td, fig], K.table(['row of S(θ)', 'entries (exact)', 'eigenvalue (ascending)'], rows))


def random_fusion():
    f = lambda: _fmt(Fraction(10 ** random.uniform(-1, 1)).limit_denominator(50))
    return json.dumps({'c1': f(), 'c2': f(), 'l1': random.choice(['', '-']) + f(), 'l2': random.choice(['', '-']) + f(),
                       'theta': _fmt(Fraction(random.randint(0, 10), 10))})


# ----------------------------------------------------------------------------------------- Lemma 10: the relay
def relay(c, l, p):
    """(det, PSD by the 2×2 test, PSD by the lemma's condition, payment s, payment s')."""
    B = [[c, c * l - p], [c * l - p, c * l * l]]
    det = B[0][0] * B[1][1] - B[0][1] ** 2
    psd = B[0][0] >= 0 and B[1][1] >= 0 and det >= 0
    cond = abs(p) <= 2 * c * abs(l) and p * l >= 0
    s = p * (2 * c * l - p) / c
    return det, psd, cond, s, s / (l * l)


def run_relay(params):
    p = json.loads(params)
    try:
        c, l, pp = (_q(p.get(k, dflt)) for k, dflt in (('c', '1'), ('l', '1'), ('p', '1')))
    except (ValueError, ZeroDivisionError):
        return K.error('Numbers only (fractions like 1/3 are fine).')
    if c <= 0:
        return K.error('c must be positive.')
    if l == 0:
        return K.error('λ = 0 is refused: a 2-edge has λ ≠ 0.')
    det, psd, cond, s, s2 = relay(c, l, pp)
    cap = 2 * c * abs(l)
    cf = float(c)
    # 3D: det = p(2cλ − p) over (λ, p), green where ≥ 0; its zero set is the two lines p = 0 and p = 2cλ
    lm = max(1.0, 1.5 * abs(float(l)))
    pm = max(2 * cf * lm, 1.3 * abs(float(pp)))
    lams = [-lm + 2 * lm * i / 30 for i in range(31)]
    ps = [-pm + 2 * pm * j / 30 for j in range(31)]
    top = cf * lm * lm                                    # the largest det on the grid (at p = cλ, |λ| = λmax)
    zs = lambda la, pv: max(-top, pv * (2 * cf * la - pv)) / top * lm   # scaled; clipped below at −top
    surf = K.surface3(zs, lams, ps, name='det, scaled and cut below (green: PSD, red: not)', opacity=0.75,
                      colorfn=lambda x, y, z: K.verdict(z >= 0))
    zero1 = K.curve3([[la, 0, 0] for la in lams], 'p = 0', color='#000000', width=2)
    zero2 = K.curve3([[la, 2 * cf * la, 0] for la in lams if abs(2 * cf * la) <= pm], 'p = 2cλ (capacity)',
                     color=NARANJA, width=3)
    me = K.points3([[float(l), float(pp), zs(float(l), float(pp))]], 'your (λ, p)', color='#000000', size=13,
                   star=True)
    td = K.three_d(_pad3([surf, zero1, zero2, me]), 'c = %s: the determinant p(2cλ − p) of the relay block over (λ, p)'
                   % _fmt(c), axes=('λ', 'p', 'det'),
                   colorbar=K.colorbar('2×2 block', stops=[['PSD', K.VERDICT['holds']],
                                                           ['not PSD', K.VERDICT['fails']]]))
    td['max_width'] = 900
    # 2D: det against p for your c, λ
    lo, hi = min(-0.5 * float(cap), float(pp)) - 0.1 * float(cap), max(1.5 * float(cap), float(pp)) + 0.1 * float(cap)
    xs = [lo + (hi - lo) * i / 200 for i in range(201)]
    ys = [x * (2 * cf * float(l) - x) for x in xs]
    fig = K.svg_plot([{'name': 'det = p(2cλ − p), green where the block is PSD', 'x': xs, 'y': ys, 'mode': 'points',
                       'size': 2, 'colors': [K.verdict(y >= 0) for y in ys]},
                      {'name': 'your p', 'x': [float(pp)], 'y': [float(det)], 'mode': 'points', 'color': '#000000',
                       'size': 6}], title='c = %s, λ = %s: PSD exactly for p between 0 and 2cλ = %s'
                     % (_fmt(c), _fmt(l), _fmt(2 * c * l)), xlabel='p', ylabel='det')
    rows = [['block', '[[%s, %s], [%s, %s]]' % (_fmt(c), _fmt(c * l - pp), _fmt(c * l - pp), _fmt(c * l * l))],
            ['det = p(2cλ − p)', _fmt(det)], ['PSD (2×2 test)', 'yes' if psd else 'no'],
            ['|p| ≤ 2c|λ| and pλ ≥ 0 (the lemma)', 'yes' if cond else 'no'],
            ['payment from cλ²: s = p(2cλ − p)/c', _fmt(s) if cond else '— (not PSD)'],
            ["payment from c instead: s' = s/λ²", _fmt(s2) if cond else '—']]
    txt = ('Relay block of a 2-edge with weight c = %s and ratio λ = %s, after a rectangle moves its off-diagonal entry '
           'from cλ to cλ − p with p = %s. The determinant is p(2cλ − p) = %s; the block is %s, and the lemma’s '
           'condition |p| ≤ 2c|λ| = %s and pλ ≥ 0 says %s (%s). '
           % (_fmt(c), _fmt(l), _fmt(pp), _fmt(det), 'PSD' if psd else 'NOT PSD', _fmt(cap), 'yes' if cond else 'no',
              'they agree' if psd == cond else 'they DO NOT agree, which would refute the lemma'))
    if cond:
        txt += ('Another cell pays s = %s off the diagonal cλ² (or s′ = %s off c) and the block keeps rank one: the '
                'relay passes p on without raising the rank. ' % (_fmt(s), _fmt(s2)))
    if pp == 2 * c * l:
        txt += 'At p = 2cλ the block is [[c, −cλ], [−cλ, cλ²]], the Gram matrix of c(u − λv)²: the bound is attained. '
    if not cond:
        txt += ('Not a relay: ' + ('|p| exceeds the capacity 2c|λ|.' if abs(pp) > cap else
                                   'p and λ have opposite signs.'))
    return K.result(txt, [td, fig], K.table(['', 'value (exact)'], rows))


def random_relay():
    f = lambda: _fmt(Fraction(10 ** random.uniform(-1, 1)).limit_denominator(20))
    return json.dumps({'c': f(), 'l': random.choice(['', '-']) + f(),
                       'p': _fmt(Fraction(random.uniform(-3, 3)).limit_denominator(10))})


if __name__ == '__main__':
    import time
    for f, a in ((run_fusion, {}), (run_relay, {}), (run_60270, {}), (run_60270, {'d': '1'}), (run_9770, {}),
                 (run_9770, {'d': '100'})):
        t = time.time()
        r = json.loads(f(json.dumps(a)))
        print(f.__name__, '%.1fs' % (time.time() - t), r.get('error') or r['text'][:900])
        print()
