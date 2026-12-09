# encaje: laboratorios del blueprint zagier-windmill («Zagier's windmill counts classes of binary quadratic forms»).
# Catálogo mirado: sos_algebraico/identidad_nc/sympy (identidades simbólicas, no dibujan ni recorren órbitas enteras) y
# los guiones de nota/codigo (molino_h.py, molino_general.py: ejecutan su main al importarse y Pyodide no ve esos
# ficheros), así que molino(), el recuento de Gauss (clases_K) y el paso de Farey se REIMPLEMENTAN aquí en aritmética
# entera exacta. lab/comprueba_lab.py los coteja con la nota, con controles que deben fallar; labweb los prueba después.
"""Labs of «Zagier's windmill counts classes of binary quadratic forms» (n = 1 mod 4, not a square, n <= 20000).

    run_step       Theorem 4 / Table 1: Q_{g(t)} = rho(Phi(Q_t)) for one point t of S(n)
    run_classes    Theorem 6: Farey cycles = classes, windmill orbits = folded unions of a class and its mirror
    run_principal  Corollary 9: is t on the orbit of (1,1,(n-1)/4)?  Two independent ways, and (u,v) with Q(u,v)=+-1

The 3D figure (S(n) on the hyperboloid x^2 + u^2 - v^2 = n, u = y+z, v = y-z) is always the FIRST plot."""
import json
import math
import random

import labkit as K

NMAX = 20000
GREY = '#B0B0B0'


class LabError(Exception):
    pass


# ------------------------------------------------------------------------------------------------ input
def parse_n(p):
    s = str(p.get('n', '229')).strip().replace('−', '-')
    try:
        n = int(s)
    except ValueError:
        raise LabError('n must be an integer (got %r).' % s)
    if n < 5:
        raise LabError('n must be at least 5.')
    if n % 4 != 1:
        raise LabError('n must be ≡ 1 (mod 4); %d ≡ %d (mod 4).' % (n, n % 4))
    if math.isqrt(n) ** 2 == n:
        raise LabError('n = %d is a square: A + B + C can vanish and the theory needs n not a square.' % n)
    if n > NMAX:
        raise LabError('n = %d is above %d: refused so that the lab runs in the browser.' % (n, NMAX))
    return n


def parse_t(p, n, key='t'):
    s = str(p.get(key, '')).strip().replace('−', '-')
    for ch in '()[];':
        s = s.replace(ch, ' ')
    s = s.replace(',', ' ')
    if not s.split():
        return (1, 1, (n - 1) // 4)
    try:
        v = [int(w) for w in s.split()]
    except ValueError:
        raise LabError('The point must be three integers x, y, z.')
    if len(v) != 3:
        raise LabError('The point must be three integers x, y, z (got %d).' % len(v))
    x, y, z = v
    if min(v) <= 0:
        raise LabError('x, y, z must be positive.')
    if x * x + 4 * y * z != n:
        raise LabError('(%d, %d, %d) is not in S(%d): x² + 4yz = %d.' % (x, y, z, n, x * x + 4 * y * z))
    return (x, y, z)


# ------------------------------------------------------------------------------------------------ the windmill
def S_of(n):
    out = []
    for x in range(1, math.isqrt(n) + 1, 2):
        r = n - x * x
        if r > 0 and r % 4 == 0:
            m = r // 4
            out += [(x, y, m // y) for y in range(1, m + 1) if m % y == 0]
    return out


def tau(t):
    return (t[0], t[2], t[1])


def omega_branch(w):
    x, y, z = w
    if x < y - z:
        return 1
    if x < 2 * y:
        return 2
    return 3


def omega(w):
    x, y, z = w
    b = omega_branch(w)
    if b == 1:
        return (x + 2 * z, z, y - x - z)
    if b == 2:
        return (2 * y - x, y, x - y + z)
    return (x - 2 * y, x - y + z, y)


def g(t):
    return omega(tau(t))


def g_orbit(t):
    out, u = [t], g(t)
    while u != t:
        out.append(u)
        u = g(u)
        if len(out) > 10 ** 6:
            raise ArithmeticError('g does not return')
    return out


def g_orbits(S):
    seen, orbs = set(), []
    for t in sorted(S):
        if t in seen:
            continue
        o = g_orbit(t)
        seen.update(o)
        orbs.append(o)
    return orbs


# ------------------------------------------------------------------------------------------------ forms
def form_of(t):
    return (t[1], t[0], -t[2])


def point_of(f):
    return (f[1], f[0], -f[2])          # for B > 0


def phi(f):
    """Farey step: Q∘(1 1;0 1) if A+B+C < 0, Q∘(1 0;1 1) if A+B+C > 0."""
    A, B, C = f
    s = A + B + C
    if s < 0:
        return (A, B + 2 * A, s)
    if s == 0:
        raise ArithmeticError('A + B + C = 0: n is a square?')
    return (s, B + 2 * C, C)


def phi_matrix(f):
    return (1, 1, 0, 1) if sum(f) < 0 else (1, 0, 1, 1)


def iota(f):
    return (-f[2], -f[1], -f[0])


def fold(f):
    return f if f[1] > 0 else iota(f)


def ev(f, u, v):
    return f[0] * u * u + f[1] * u * v + f[2] * v * v


def mmul(m, k):
    a, b, c, d = m
    e, f, gg, h = k
    return (a * e + b * gg, a * f + b * h, c * e + d * gg, c * f + d * h)


def compose(f, m):
    """Q∘M for M = (a b; c d): Q(aU+bV, cU+dV)."""
    a, b, c, d = m
    A, B, C = f
    return (ev(f, a, c), 2 * A * a * b + B * (a * d + b * c) + 2 * C * c * d, ev(f, b, d))


def divisors(m):
    small, big = [], []
    for d in range(1, math.isqrt(m) + 1):
        if m % d == 0:
            small.append(d)
            if d * d != m:
                big.append(m // d)
    return small + big[::-1]


def sigma_of(n):
    out = []
    r = math.isqrt(n)
    for B in range(-r, r + 1):
        if B % 2 == 0 or B * B >= n:
            continue
        m = (n - B * B) // 4
        for A in divisors(m):
            out.append((A, B, -(m // A)))
    return sorted(out)


def phi_cycle(f0, limit=10 ** 5):
    c, h = [f0], phi(f0)
    while h != f0:
        c.append(h)
        h = phi(h)
        if len(c) > limit:
            raise ArithmeticError('Φ does not return')
    return c


def phi_cycles(sig):
    seen, cyc = set(), []
    for f in sig:
        if f in seen:
            continue
        c = phi_cycle(f, len(sig) + 1)
        seen.update(c)
        cyc.append(c)
    return cyc


# ------------------------------------------------------------------------------------------------ Gauss reduction
def _lt(v, n):
    return v < 0 or v * v < n


def _gt(v, n):
    return v > 0 and v * v > n


def is_reduced(f, n):
    a, b, c = f
    return b > 0 and b * b < n and _gt(b + 2 * abs(a), n) and _lt(2 * abs(a) - b, n)


def gauss_rho(f, n):
    a, b, c = f
    m = 2 * abs(c)
    r = math.isqrt(n)
    bp = r - ((r + b) % m)
    return (c, bp, (bp * bp - n) // (4 * c))


def gauss_classes(n):
    """(number of proper classes, number of orbits of Θ:[a,b,c]->[-a,b,-c] on them, class id of each reduced form,
    Θ on class ids). Independent of the windmill and of Φ."""
    r = math.isqrt(n)
    red = set()
    for b in range(1, r + 1, 2):
        ac = (b * b - n) // 4
        if ac >= 0:
            continue
        for a0 in divisors(-ac):
            for a in (a0, -a0):
                f = (a, b, ac // a)
                if is_reduced(f, n):
                    red.add(f)
    cid, ncl, rest = {}, 0, set(red)
    while rest:
        f0 = rest.pop()
        cid[f0] = ncl
        f = gauss_rho(f0, n)
        while f != f0:
            rest.discard(f)
            cid[f] = ncl
            f = gauss_rho(f, n)
        ncl += 1
    Th = {cid[f]: cid[(-f[0], f[1], -f[2])] for f in red}
    npairs = sum(1 for c in Th if Th[c] == c) + sum(1 for c in Th if Th[c] != c) // 2
    return ncl, npairs, cid, Th


# ------------------------------------------------------------------------------------------------ analysis of S(n)
def analyse(n):
    S = S_of(n)
    orbs = g_orbits(S)
    sig = sigma_of(n)
    cyc = phi_cycles(sig)
    where = {f: i for i, c in enumerate(cyc) for f in c}
    pairs, seen = [], set()
    for i, c in enumerate(cyc):
        if i in seen:
            continue
        j = where[iota(c[0])]
        seen.update((i, j))
        pairs.append((i, j))
    expected = {}
    for (i, j) in pairs:
        pts = frozenset(point_of(f) for f in cyc[i] + (cyc[j] if j != i else []) if f[1] > 0)
        expected[pts] = (i, j)
    ncl, npairs, cid, Th = gauss_classes(n)
    info = []
    for o in orbs:
        key = frozenset(o)
        pr = expected.get(key)
        matched = pr is not None and len(o) == (len(cyc[pr[0]]) // 2 if pr[0] == pr[1] else len(cyc[pr[0]]))
        if pr is None:
            pr = (-1, -1)
        rep, gfix = None, None
        if pr[0] >= 0:
            reds = [f for f in cyc[pr[0]] if is_reduced(f, n)]
            if reds:
                rep = min(reds)
                gfix = Th[cid[rep]] == cid[rep]
        so = set(o)
        special = any(t[1] == t[2] or t[0] == t[1] for t in o)
        info.append({'orbit': o, 'pair': pr, 'length': len(o), 'N': len(cyc[pr[0]]) if pr[0] >= 0 else 0,
                     'iota_fixed': pr[0] == pr[1], 'matched': matched, 'rep': rep, 'gauss_fixed': gfix,
                     'special': special, 'tau_stable': all(tau(t) in so for t in o)})
    thm6 = (len(orbs) == len(pairs) and all(d['matched'] for d in info)
            and sum(len(o) for o in orbs) == len(S) and len(cyc) == ncl and len(pairs) == npairs)
    return {'n': n, 'S': S, 'orbits': orbs, 'sigma': sig, 'cycles': cyc, 'pairs': pairs, 'info': info,
            'gauss_classes': ncl, 'gauss_pairs': npairs, 'thm6': thm6}


# ------------------------------------------------------------------------------------------------ 3D scene
def windmill_rects(t):
    """Zagier's windmill of t = (x, y, z): the central square x × x and four y × z blades turned by 90° about it
    (area x² + 4yz). Each rectangle is (a0, a1, b0, b1)."""
    x, y, z = t
    r = (x / 2, x / 2 + z, -x / 2, y - x / 2)
    out = [(-x / 2, x / 2, -x / 2, x / 2)]
    for _ in range(4):
        out.append(r)
        a0, a1, b0, b1 = r
        r = (-b1, -b0, a0, a1)
    return out


def prism_items(rect, h, color, name, opacity=0.55):
    a0, a1, b0, b1 = rect
    b = [[a0, b0, 0], [a1, b0, 0], [a1, b1, 0], [a0, b1, 0]]
    t = [[p[0], p[1], h] for p in b]
    return [K.surface3(lambda a, c: [a, c, h], [a0, a1], [b0, b1], name=name, color=color, opacity=opacity),
            K.curve3([b[0], b[1], b[2], b[3], b[0], t[0], t[1], t[2], t[3], t[0]], color=color, width=2),
            K.curve3([b[1], t[1]], color=color, width=2), K.curve3([b[2], t[2]], color=color, width=2),
            K.curve3([b[3], t[3]], color=color, width=2)]


def windmill_frame(t, h, L):
    items = prism_items(windmill_rects(t)[0], h, K.PALETTE[0], 'central square x × x')
    for k, r in enumerate(windmill_rects(t)[1:]):
        items += prism_items(r, h, K.PALETTE[1], 'blades y × z' if k == 0 else '')
    items.append(K.curve3([[-L, -L, 0], [L, -L, 0], [L, L, 0], [-L, L, 0], [-L, -L, 0]], name='frame', color=GREY,
                          width=1, dash=True))
    return items


def windmill_figure(t, w, gt, n):
    frames = [t, w, gt]
    L = max(max(max(abs(r[0]), abs(r[1]), abs(r[2]), abs(r[3])) for r in windmill_rects(f)) for f in frames) * 1.05
    h = 0.06 * L
    labels = ['t = %s' % pstr(t), 'τ(t) = %s' % pstr(w), 'g(t) = %s' % pstr(gt)]
    return K.three_d([K.points3([[0, 0, 0]], name='centre', color=K.PALETTE[5], size=3)],
                     title="Zagier's windmill of t, τ(t) and g(t): a square x × x and four blades y × z, area x² + 4yz = %d" % n,
                     axes=('a', 'b', 'height (decorative)'),
                     slider={'label': 'point', 'values': labels, 'items': [windmill_frame(f, h, L) for f in frames]})


def ring_figure(a, n):
    cyc, pairs, info = a['cycles'], a['pairs'], a['info']
    cols = {}
    for k, d in enumerate(info):
        for tpt in d['orbit']:
            cols[tpt] = (k, K.PALETTE[k % len(K.PALETTE)])
    maxN = max(len(c) for c in cyc)
    gap = max(3.0, 0.1 * maxN)
    rad = lambda N: 3.0 + 0.1 * N
    pos, ring_of, slot, items, s = {}, {}, 0, [], 0
    for (i, j) in pairs:
        Ni = len(cyc[i])
        idx = {f: m for m, f in enumerate(cyc[i])}
        for m, f in enumerate(cyc[i]):
            pos[f] = (s, m, Ni)
        if j != i:
            for f in cyc[j]:
                pos[f] = (s + 1, idx[iota(f)], Ni)
        ring_of[(i, j)] = s
        s += 1 if i == j else 2
        s += 0.6
    coord = lambda f: [rad(pos[f][2]) * math.cos(2 * math.pi * pos[f][1] / pos[f][2]),
                       rad(pos[f][2]) * math.sin(2 * math.pi * pos[f][1] / pos[f][2]), pos[f][0] * gap]
    fill, hol = {}, {}
    for f in pos:
        k, col = cols.get(point_of(fold(f)), (0, K.PALETTE[5]))
        (fill if f[1] > 0 else hol).setdefault(k, []).append(coord(f))
    for k in sorted(set(fill) | set(hol)):
        col = K.PALETTE[k % len(K.PALETTE)]
        if k in hol:
            items.append(K.points3(hol[k], name='', color=col, size=2.5, opacity=0.35))
        if k in fill:
            items.append(K.points3(fill[k], name='orbit %d (%d points, B > 0)' % (k + 1, len(info[k]['orbit'])),
                                   color=col, size=5, opacity=0.95))
    for (i, j) in pairs:                               # each ring is a smooth circle; the g-orbit is read by colour
        for idx, sl in ((i, ring_of[(i, j)]), (j, ring_of[(i, j)] + 1)):
            if idx == j and j == i and sl != ring_of[(i, j)]:
                continue
            Nr = len(cyc[idx])
            items.append(K.curve3([[rad(Nr) * math.cos(2 * math.pi * q / 120), rad(Nr) * math.sin(2 * math.pi * q / 120),
                                    sl * gap] for q in range(121)],
                                  name='ring: one Φ-cycle (class)' if (i, j) == pairs[0] and idx == i else '',
                                  color='#B8B8B8', width=1))
    for (i, j) in pairs:
        s0 = ring_of[(i, j)]
        if i == j:                                     # ι = half-turn of the ring: its axis
            r0 = rad(len(cyc[i]))
            items.append(K.curve3([[0, 0, s0 * gap - 0.45 * gap], [0, 0, s0 * gap + 0.45 * gap]], name='axis of ι (ΘA = A)'
                                  if i == pairs[0][0] else '', color='#333333', width=2, dash=True))
            f = cyc[i][0]
            items.append(K.curve3([coord(f), coord(iota(f))], name='', color='#999999', width=1, dash=True))
        else:
            step = max(1, len(cyc[i]) // 24)
            for m in range(0, len(cyc[i]), step):
                f = cyc[i][m]
                items.append(K.curve3([coord(f), coord(iota(f))], name='ι: ΘA ≠ A' if (i, j) == pairs[0] and m == 0 else '',
                                      color='#999999', width=1, dash=True))
    return K.three_d(items, title='Farey cycles as rings: one ring per class (a pair of rings if ΘA ≠ A), coloured by g-orbit',
                     axes=('R cos θ', 'R sin θ', 'class (ring)'))


def level_runs(Q, c, R, K_=120):
    """Real level curve Q(u,v) = c (c = ±1) inside the box |u|,|v| <= R, as runs of [u, v, c] points."""
    A, B, C = Q
    n = B * B - 4 * A * C
    runs = []

    def v_of(u, s):
        d = n * u * u + 4 * C * c
        if d < 0:
            return None
        return (-B * u + s * math.sqrt(d)) / (2 * C)

    def clip(seq):
        cur = []
        for u, v in seq:
            if v is not None and abs(v) <= R:
                cur.append([u, v, c])
            else:
                if len(cur) > 1:
                    runs.append(cur)
                cur = []
        if len(cur) > 1:
            runs.append(cur)

    if 4 * C * c < 0:                                  # a gap |u| < u0: two branches turning at u0
        u0 = math.sqrt(-4 * C * c / n)
        if u0 <= R:
            us = [u0 + (R - u0) * (k / K_) ** 2 for k in range(K_ + 1)]
            clip([(u, v_of(u, -1)) for u in reversed(us)] + [(u, v_of(u, 1)) for u in us[1:]])
            clip([(-u, v_of(-u, 1)) for u in reversed(us)] + [(-u, v_of(-u, -1)) for u in us[1:]])
    else:                                              # two separate branches, one per sign of the root
        us = [-R + 2 * R * k / (2 * K_) for k in range(2 * K_ + 1)]
        for s in (-1, 1):
            clip([(u, v_of(u, s)) for u in us])
    return runs


def saddle_figure(Q, R, uv, val):
    def squash(q):                                     # exact for |Q| <= 3, then slowly (log) so that the walls do not tower
        return q if abs(q) <= 3 else math.copysign(3 + math.log(abs(q) - 2), q)
    zc = squash(max(abs(ev(Q, u, v)) for u in (-R, R) for v in (-R, R)) or 1.0)
    zc = max(zc, 3.0)
    Kg = 32
    grid = [-R + 2 * R * k / Kg for k in range(Kg + 1)]
    surf = K.surface3(lambda u, v: [u, v, squash(ev(Q, u, v))], grid, grid,
                      name='z = Q_t(u, v) (exact up to |z| = 3, then compressed)', opacity=0.6,
                      colorfn=lambda u, v, z: K.scale(z, -zc, zc))
    items = [surf]
    for c, col in ((1, K.PALETTE[2]), (-1, K.PALETTE[4])):
        for k, run_ in enumerate(level_runs(Q, c, R)):
            items.append(K.curve3(run_, name=('Q = %+d' % c) if k == 0 else '', color=col, width=3))
        lat = [[u, v, c] for u in range(-R, R + 1) for v in range(-R, R + 1) if ev(Q, u, v) == c]
        if lat:
            items.append(K.points3(lat, name='integer (u, v) with Q = %+d' % c, color=col, size=4))
    if uv is not None and max(abs(uv[0]), abs(uv[1])) <= R:
        items.append(K.points3([[uv[0], uv[1], val]], name='the (u, v) found: Q = %+d' % val, color='#000000', size=9,
                               star=True, opacity=1.0))
    return K.three_d(items, title='The saddle z = Q_t(u, v) with the level curves Q = +1 and Q = −1',
                     axes=('u', 'v', 'Q_t(u, v)'))


def fig_signature(plot):
    items = list(plot.get('items', [])) + [i for fr in plot.get('slider', {}).get('items', []) for i in fr]
    return (tuple(plot.get('axes', ())), tuple(sorted({i['type'] for i in items})), 'slider' in plot)


def fm(f):
    return '[%d, %d, %d]' % tuple(f)


def pstr(t):
    return '(%d, %d, %d)' % tuple(t)


def cycle_clock(c, title, colour, mark=None):
    N = len(c)
    on = {i for i, f in enumerate(c) if f[1] > 0}
    labels = None if N <= 40 else [''] * N
    return K.clock(on, N, labels=labels, polygon=mark, colour=colour, title=title)


# ------------------------------------------------------------------------------------------------ run_step
def run_step(params):
    p = json.loads(params)
    try:
        n = parse_n(p)
        t = parse_t(p, n)
    except LabError as e:
        return K.error(str(e))
    try:
        S = S_of(n)
        w = tau(t)
        br = omega_branch(w)
        gt = omega(w)
        Q = form_of(t)
        s = sum(Q)
        Ph = phi(Q)
        fo = fold(Ph)
        Qg = form_of(gt)
        ok = fo == Qg
        row_form = 1 if s < 0 else (2 if Ph[1] > 0 else 3)
        row_omega = {1: 1, 2: 3, 3: 2}[br]
        orb = g_orbit(t)
        cyc = phi_cycle(Q)
    except ArithmeticError as e:
        return K.error('computation failed: %s' % e)
    rows_txt = {1: 'x + y < z: Φ with A+B+C < 0, B stays > 0, no fold',
                2: 'x + y > z and x > 2z: Φ with A+B+C > 0, B = x − 2z > 0, no fold',
                3: 'x + y > z and x < 2z: Φ with A+B+C > 0, B = x − 2z < 0, fold by the mirror ι'}
    bdesc = {1: 'first branch (x < y − z on τ(t) = (x, z, y), i.e. x + y < z)',
             2: 'middle branch (y − z < x < 2y on τ(t), i.e. z − y < x < 2z)',
             3: 'last branch (x > 2y on τ(t), i.e. x > 2z)'}
    table = K.table(['quantity', 'value'], [
        ['t = (x, y, z)', pstr(t)],
        ['τ(t) = (x, z, y)', pstr(w)],
        ['branch of ω used', '%d: %s' % (br, bdesc[br])],
        ['g(t) = ω(τ(t))', pstr(gt)],
        ['Q_t = [y, x, −z]', fm(Q)],
        ['A + B + C = x + y − z', '%d  (%s)' % (s, 'negative: Q∘(1 1;0 1)' if s < 0 else 'positive: Q∘(1 0;1 1)')],
        ['Φ(Q_t)', fm(Ph)],
        ['B of Φ(Q_t)', '%d  (%s)' % (Ph[1], 'positive: no fold' if Ph[1] > 0 else 'negative: fold by ι')],
        ['ρ(Φ(Q_t))', fm(fo)],
        ['Q_{g(t)} = [y′, x′, −z′]', fm(Qg)],
        ['Q_{g(t)} = ρ(Φ(Q_t))', 'yes' if ok else 'NO'],
        ['row of Table 1 (by the form / by the windmill branch)', '%d / %d' % (row_form, row_omega)],
    ])
    good = ok and row_form == row_omega
    verdict = ('Theorem 4 CHECK OK: Q_{g(t)} = ρ(Φ(Q_t)) exactly, and the row of the form is the row of the branch.'
               if good else
               'Theorem 4 CHECK FAILS: Q_{g(t)} = %s, ρ(Φ(Q_t)) = %s (rows %d/%d).' % (fm(Qg), fm(fo), row_form,
                                                                                         row_omega))
    text = ('n = %d, t = %s ∈ S(%d) (|S(n)| = %d).\n' % (n, pstr(t), n, len(S)) +
            'The windmill sends t to g(t) = %s using the %s.\n' % (pstr(gt), bdesc[br]) +
            'On forms: Q_t = %s, A+B+C = %d, so Φ(Q_t) = %s; B = %d, so ρ is %s: ρ(Φ(Q_t)) = %s.\n'
            % (fm(Q), s, fm(Ph), Ph[1], 'the identity' if Ph[1] > 0 else 'the mirror ι', fm(fo)) +
            'Table 1, row %d (%s).\n' % (row_form, rows_txt[row_form]) + verdict +
            '\nThe g-orbit of t has %d point(s); the Farey cycle of Q_t has %d forms, %d with B > 0.'
            % (len(orb), len(cyc), sum(1 for f in cyc if f[1] > 0)))
    plots = [windmill_figure(t, w, gt, n),
             cycle_clock(cyc, 'Farey cycle of Q_t (%d forms; filled: B > 0; step Q_t → Φ(Q_t) drawn)' % len(cyc),
                         K.PALETTE[0], mark=[0, 1 % len(cyc)])]
    return K.result(text, plots, table)


def _rand_n(hi):
    while True:
        n = 4 * random.randint(1, hi // 4) + 1
        if n >= 5 and math.isqrt(n) ** 2 != n:
            return n


def random_step():
    n = _rand_n(3000)
    t = random.choice(S_of(n))
    return json.dumps({'n': str(n), 't': '%d, %d, %d' % t})


# ------------------------------------------------------------------------------------------------ run_classes
def run_classes(params):
    p = json.loads(params)
    try:
        n = parse_n(p)
    except LabError as e:
        return K.error(str(e))
    try:
        a = analyse(n)
    except (ArithmeticError, KeyError) as e:
        return K.error('computation failed: %r' % (e,))
    info = sorted(a['info'], key=lambda d: (-d['length'], d['rep'] or ()))
    cyc = a['cycles']
    rows = []
    for k, d in enumerate(info):
        rows.append([k + 1, d['length'], d['N'], 'yes' if d['iota_fixed'] else 'no',
                     fm(d['rep']) if d['rep'] else '-', 'yes' if d['special'] else 'no',
                     'yes' if d['tau_stable'] else 'no', 'yes' if d['matched'] else 'NO'])
    table = K.table(['orbit', 'length', 'N(A) (Φ-cycle)', 'ΘA = A', 'reduced representative', 'special', 'τ-stable',
                     'Thm 6 length'], rows)
    lengths = sorted((d['length'] for d in a['info']), reverse=True)
    text = ('n = %d: |S(n)| = %d, |Σ(n)| = %d simple forms.\n' % (n, len(a['S']), len(a['sigma'])) +
            'Φ splits Σ(n) into %d cycles (proper classes); the mirror ι pairs them into %d pair(s) {A, ΘA}.\n'
            % (len(cyc), len(a['pairs'])) +
            'The windmill g has %d orbit(s) on S(n), of lengths %s.\n' % (len(a['orbits']), ', '.join(map(str, lengths))) +
            'Independent count by Gauss reduction cycles: %d classes, %d orbits of Θ.\n'
            % (a['gauss_classes'], a['gauss_pairs']) +
            ('Theorem 6 CHECK OK: every g-orbit is the fold of (A ∪ ΘA) ∩ Σ(n), with N(A)/2 points if ΘA = A and N(A) '
             'otherwise; orbits = pairs = Gauss count.' if a['thm6'] else
             'Theorem 6 CHECK FAILS: the orbits do not match the classes (see the last column).'))
    pal = K.PALETTE
    a['info'] = info                                   # same order as the table: orbit k of the table = colour k
    plots = [ring_figure(a, n)]
    shown = 0
    for k, (i, j) in enumerate(a['pairs']):
        for idx in ((i,) if i == j else (i, j)):
            if shown >= 8:
                break
            c = cyc[idx]
            plots.append(cycle_clock(c, 'Φ-cycle %d (N = %d; filled: B > 0)%s' % (idx + 1, len(c), '' if i == j else
                                                                                 ', pair %d' % (k + 1)),
                                     pal[k % len(pal)]))
            shown += 1
    if len(cyc) > shown:
        text += '\nOnly the first %d Φ-cycles are drawn as clocks.' % shown
    return K.result(text, plots, table)


def random_classes():
    return json.dumps({'n': str(_rand_n(5000))})


# ------------------------------------------------------------------------------------------------ run_principal
def cycle_find(f0, target):
    """Walk the Φ-cycle of f0 accumulating γ (product of (1 1;0 1), (1 0;1 1)) with f0∘γ = current form. Returns
    (γ, steps) when the current form equals target, else None."""
    gam, f, steps = (1, 0, 0, 1), f0, 0
    while True:
        if f == target:
            return gam, steps
        gam = mmul(gam, phi_matrix(f))
        f = phi(f)
        steps += 1
        if f == f0 or steps > 10 ** 6:
            return None


def principal_ways(n, t):
    """(a) windmill orbit of (1,1,(n-1)/4); (b) Φ-cycle of Q_t, then of ιQ_t, looking for P = [1,1,-(n-1)/4]."""
    fixed = (1, 1, (n - 1) // 4)
    in_a = t in set(g_orbit(fixed))
    Q = form_of(t)
    P = (1, 1, -((n - 1) // 4))
    uv, which = None, None
    r = cycle_find(Q, P)
    if r:
        gam, steps = r
        assert compose(Q, gam) == P
        uv, which = (gam[0], gam[2]), 'Q'
    else:
        iQ = iota(Q)
        r = cycle_find(iQ, P)
        if r:
            gam, steps = r
            assert compose(iQ, gam) == P
            uv, which = (gam[2], gam[0]), 'iQ'      # ιQ(u,v) = 1 and ιQ(U,V) = −Q(V,U): Q(v,u) = −1
    return in_a, uv, which, Q, P


def run_principal(params):
    p = json.loads(params)
    try:
        n = parse_n(p)
        t = parse_t(p, n)
    except LabError as e:
        return K.error(str(e))
    try:
        S = S_of(n)
        in_a, uv, which, Q, P = principal_ways(n, t)
        orb_p = g_orbit((1, 1, (n - 1) // 4))
        orb_t = g_orbit(t)
    except (ArithmeticError, AssertionError) as e:
        return K.error('computation failed: %r' % (e,))
    in_b = uv is not None
    val = ev(Q, *uv) if in_b else None
    agree = in_a == in_b and (not in_b or val in (1, -1))
    lines = ['n = %d, t = %s, Q_t = %s.' % (n, pstr(t), fm(Q)),
             '(a) The windmill from (1, 1, %d) (orbit of %d points) %s t.'
             % ((n - 1) // 4, len(orb_p), 'reaches' if in_a else 'does not reach'),
             '(b) The Farey cycle of Q_t %s P = %s%s.'
             % ('contains' if which == 'Q' else 'does not contain', fm(P),
                '' if which != 'iQ' else '; the cycle of ιQ_t = %s does' % fm(iota(Q)))]
    if in_b:
        lines.append('Accumulating γ along the cycle gives (u, v) = (%d, %d) with Q_t(u, v) = %d.' % (uv[0], uv[1], val))
        if which == 'iQ':
            lines.append('(It was read on ιQ_t, whose value is +1 at the first column of γ; as ιQ(U,V) = −Q(V,U), '
                         'the swapped pair gives −1 for Q_t.)')
    else:
        lines.append('Neither the cycle of Q_t nor that of ιQ_t contains P: Q_t represents neither +1 nor −1 '
                     '(Lemma 2: the cycle is the whole class in Σ(n)).')
    lines.append('The two ways %s: %s.' % ('AGREE' if agree else 'DISAGREE',
                                           'the point is on the principal orbit' if in_a else 'the point is not on the '
                                           'principal orbit'))
    if in_b:
        lines.append('Final check: Q_t(%d, %d) = %d %s.' % (uv[0], uv[1], val, '(OK)' if val in (1, -1) else '(FAILS)'))
    text = '\n'.join(lines)
    R = 6 if not in_b else min(25, max(6, abs(uv[0]), abs(uv[1])) + 1)
    plots = [saddle_figure(Q, R, uv, val)]
    if in_b and max(abs(uv[0]), abs(uv[1])) > R:
        text += '\n(The (u, v) found lies outside the box drawn.)'
    if not in_b:
        text += '\nNot principal: no point (u, v, ±1) is marked on the saddle.'
    us, vs, one, mone = [], [], ([], []), ([], [])
    for u in range(-R, R + 1):
        for v in range(-R, R + 1):
            q = ev(Q, u, v)
            us.append(u)
            vs.append(v)
            if q == 1:
                one[0].append(u)
                one[1].append(v)
            elif q == -1:
                mone[0].append(u)
                mone[1].append(v)
    series = [{'name': 'Q_t(u, v) ≠ ±1', 'x': us, 'y': vs, 'mode': 'points', 'color': GREY, 'size': 2.5}]
    if one[0]:
        series.append({'name': 'Q_t(u, v) = +1', 'x': one[0], 'y': one[1], 'mode': 'points', 'color': K.PALETTE[2],
                       'size': 5})
    if mone[0]:
        series.append({'name': 'Q_t(u, v) = −1', 'x': mone[0], 'y': mone[1], 'mode': 'points', 'color': K.PALETTE[4],
                       'size': 5})
    plots.append(K.svg_plot(series, title='where Q_t = [%d, %d, %d] takes the values ±1 (box |u|, |v| ≤ %d)' % (Q + (R,)),
                            xlabel='u', ylabel='v'))
    return K.result(text, plots)


def random_principal():
    n = _rand_n(3000)
    t = random.choice(S_of(n))
    return json.dumps({'n': str(n), 't': '%d, %d, %d' % t})


if __name__ == '__main__':
    for f, a in ((run_step, {}), (run_classes, {}), (run_principal, {})):
        r = json.loads(f(json.dumps(a)))
        print(f.__name__, r.get('error') or r['text'])
        print()
