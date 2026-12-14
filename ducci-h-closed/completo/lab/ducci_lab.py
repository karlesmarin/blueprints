"""Ducci I/II companion labs. Main Codex thread, model and effort not exposed.

Exact modular iteration in all finite controls. Analytical densities are
reference lines and are not used to compute the observed prime frequencies.
"""

from collections import Counter
from itertools import product
import json
from math import cos, gcd, isqrt, lcm, pi, prod, sin
from random import choice, randint

from labkit import curve3, error, points3, result, svg_plot, table, three_d


LIMIT = 150_000


def params_pair(params, max_length=16):
    n, m = int(params['n']), int(params['m'])
    if not 2 <= n <= max_length or not 2 <= m <= 250:
        raise ValueError(f'Outside range / Fuera del alcance: 2 ≤ n ≤ {max_length}, 2 ≤ m ≤ 250.')
    return n, m


def ducci(vector, m):
    n = len(vector)
    return tuple((v + vector[(i + 1) % n]) % m for i, v in enumerate(vector))


def shift(vector, b):
    return vector[b:] + vector[:b]


def orbit(vector, m):
    seen, path = {}, []
    while vector not in seen:
        if len(path) == LIMIT:
            raise ValueError('Outside orbit budget / Fuera del límite de 150 000 pasos.')
        seen[vector] = len(path)
        path.append(vector)
        vector = ducci(vector, m)
    cut = seen[vector]
    return path[:cut], path[cut:]


def relations(n, m):
    # As in Excovery dinamica_finita: the periodic image of the basis vector
    # generates K by translations and linear combinations.
    tail, cycle = orbit((0,) * (n - 1) + (1,), m)
    first = {v: i or len(cycle) for i, v in enumerate(cycle)}
    shifts = {b: first[shift(cycle[0], b)] for b in range(n) if shift(cycle[0], b) in first}
    return tail, cycle, shifts


def factors(m):
    out = {}
    for p in range(2, isqrt(m) + 1):
        while m % p == 0:
            out[p] = out.get(p, 0) + 1
            m //= p
    if m > 1:
        out[m] = 1
    return out


def sign(b, n):
    return b if b <= n // 2 else b - n


def shift_sphere(advances, n):
    angles = [2 * pi * i / 48 for i in range(49)]
    def equator(theta):
        return cos(theta), sin(theta), 0
    rings = [curve3([equator(t) for t in angles], color='#aec2cc', width=1.5)]
    for longitude in angles[::8][:-1]:
        rings.append(curve3([(cos(t) * cos(longitude), cos(t) * sin(longitude), sin(t)) for t in angles],
                            color='#c9d6dc', width=1))
    rings.append(points3([equator(2 * pi * b / n) for b in range(n)], color='#949da2', size=3,
                         name='Candidate shifts / Giros posibles'))
    rings.append(points3([equator(2 * pi * b / n) for b in advances], color='#087e8b', size=5,
                         name='Realized shifts / Giros realizables'))
    frames, labels = [], []
    for b, a in sorted(advances.items(), key=lambda item: (item[1], item[0])):
        signed = sign(b, n)
        sweep = [equator(2 * pi * signed * i / (n * 24)) for i in range(25)]
        frames.append([curve3(sweep, color='#c05e25', width=4),
                       points3([sweep[-1]], color='#c05e25', size=7, name='Selected / Seleccionado')])
        labels.append(f'D^{a} = H^{signed}')
    return three_d(rings, 'Shift angles on the equator / Ángulos de giro en el ecuador', ('', '', ''),
                   slider={'label': 'First relation / Primera relación', 'values': labels, 'items': frames, 'start': 0})


def run_shifts(params):
    params = json.loads(params)
    try:
        n, m = params_pair(params)
        tail, cycle, advances = relations(n, m)
    except ValueError as exc:
        return error(str(exc))
    parts = factors(m)
    def phi(components):
        return prod((p - 1) * p ** (k - 1) for p, k in components.items())
    predictions = []
    if n % 2 == 0 and all(p % n == n - 1 for p in parts):
        k = sum(parts.values())
        if len(parts) == 1:
            predictions.append(('A', phi(parts), (-1)**k))
        predictions.append(('B', phi(parts), 2**(len(parts) - 1) * (-1)**k))
    odd = {p: k for p, k in parts.items() if p != 2}
    if n & (n - 1) == 0 and len(odd) == 1:
        p, k = next(iter(odd.items()))
        if p % n == n - 1:
            predictions.append(('C', phi(odd), (-1)**k))
    checks = []
    for label, alpha, beta in predictions:
        ok = cycle[alpha % len(cycle)] == shift(cycle[0], beta % n)
        checks.append(f'{label}: D^{alpha} = H^{sign(beta % n, n)} → ' + ('match / coincide' if ok else 'MISMATCH / DISCREPA'))
    if (n, m) == (9, 53):
        checks.append('Lewis–Tefft: D^52 = H^-1; D^53 is not a shift / D^53 no es un giro.')
        assert advances[8] == 52 and all(t % len(cycle) != 53 for t in advances.values())
    elif (n, m) in {(4, 21), (5, 13), (6, 3), (6, 9), (10, 5), (12, 2)}:
        beta, alpha = min(((b, a) for b, a in advances.items() if b), key=lambda item: item[1])
        checks.append(f'Lewis–Tefft check / Contraste: D^{alpha} = H^{sign(beta, n)}.')
    summary = ' | '.join(checks) or 'A–C do not apply / No se aplican A–C.'
    return result(f'Period / Período: {len(cycle)}. Transient / Transitorio: {len(tail)}. '
                  f'Classes in B / Clases en B: {len(advances)}. {summary}',
                  [shift_sphere(advances, n)],
                  table(('Shift β / Giro β', 'First time / Primer tiempo'),
                        [(sign(b, n), a) for b, a in sorted(advances.items(), key=lambda item: item[1])]))


def torus_point(time_angle, index_angle, radius=.62):
    distance = 1.65 + radius * cos(index_angle)
    return distance * cos(time_angle), distance * sin(time_angle), radius * sin(index_angle)


def torus_orbit(cycle, m, times, cut, selected):
    angles = [2 * pi * i / 32 for i in range(33)]
    outline = [curve3([torus_point(t, u) for t in angles], color='#bdccd4', width=1)
               for u in angles[::4]]
    frames = []
    for t in times:
        if t < cut:
            frames.append([])
            continue
        index = (t - cut) % len(cycle)
        phase = 2 * pi * index / len(cycle)
        ring = curve3([torus_point(phase, theta) for theta in angles], color='#a35b2b', width=2)
        markers = [torus_point(phase, 2 * pi * i / len(cycle[index]), .63 + .27 * v / (m - 1))
                   for i, v in enumerate(cycle[index])]
        vertices = points3(markers, name='Residues / Residuos', color='#087e8b', size=5)
        frames.append([ring, vertices])
    return three_d(outline, 'Periodic orbit on a torus / Órbita periódica en un toro', ('', '', ''),
                   slider={'label': 'Time / Tiempo', 'values': times, 'items': frames,
                           'start': times.index(selected)})


def vertex_plot(vector, time):
    n = len(vector)
    offset = pi / 4 if n == 4 else pi / 2
    coords = [(160 + 88 * cos(offset + i * 2 * pi / n),
               122 - 88 * sin(offset + i * 2 * pi / n)) for i in range(n)]
    vertices = ' '.join(f'{x:.2f},{y:.2f}' for x, y in coords)
    marks = ''.join(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="13" fill="#087e8b"/>'
                    f'<text x="{x:.2f}" y="{y + 4:.2f}" text-anchor="middle" fill="white" font-size="12">{v}</text>'
                    for (x, y), v in zip(coords, vector))
    graphic = (f'<svg viewBox="0 0 320 245" xmlns="http://www.w3.org/2000/svg" role="img" '
               f'aria-label="Tuple at time {time}"><polygon points="{vertices}" fill="#e9f5f6" '
               f'stroke="#087e8b" stroke-width="2"/>{marks}'
               f'<text x="160" y="126" text-anchor="middle" font-size="14">t = {time}</text></svg>')
    return {'kind': 'svg', 'title': 'Residues at the vertices / Residuos en los vértices', 'svg': graphic}


def run_polygon(params):
    params = json.loads(params)
    try:
        n, m = params_pair(params)
        raw = params.get('start', '').strip()
        start = tuple(int(v.strip()) % m for v in raw.split(',')) if raw else (0,) * (n - 1) + (1,)
        if len(start) != n:
            raise ValueError(f'Outside input / Fuera del alcance: give {n} coordinates / indica {n} coordenadas.')
        tail, cycle = orbit(start, m)
    except ValueError as exc:
        return error(str(exc))
    steps = tail + cycle + cycle[:1]
    times = sorted(set(range(min(60, len(steps)))) | {len(tail), len(steps) - 1})
    positions = {v: i or len(cycle) for i, v in enumerate(cycle)}
    alpha, beta = min((positions[shift(cycle[0], b)], b)
                      for b in range(n) if shift(cycle[0], b) in positions)
    times = sorted(set(times) | {len(tail) + alpha})
    selected = len(tail) + alpha
    show_torus = params.get('geometry', 'torus') == 'torus'
    if not show_torus:
        try:
            requested = int(params.get('step', '-1'))
        except ValueError:
            return error('Invalid time / Tiempo no válido.')
        if requested < -1:
            return error('Outside time range / Fuera del alcance: t ≥ −1.')
        selected = selected if requested == -1 else requested
    current = steps[selected] if selected < len(tail) else cycle[(selected - len(tail)) % len(cycle)]
    plot = torus_orbit(cycle, m, times, len(tail), selected) if show_torus else vertex_plot(current, selected)
    check = tuple(steps[len(tail) + alpha]) == shift(cycle[0], beta)
    return result(f'First periodic point / Primer punto periódico: t={len(tail)}. '
                  f'First shift relation on this orbit / Primer giro en esta órbita: '
                  f'D^{alpha} = H^{sign(beta, n)} · ' + ('match / coincide.' if check else 'MISMATCH / DISCREPA.')
                  + (' Along the torus: cycle time; around its tube: coordinate index; marker offset: residue. '
                     '/ En la vuelta mayor: tiempo; alrededor del tubo: índice; separación del punto: residuo.'
                     if show_torus else f' t={selected}: {current}.'), [plot],
                  table(('Time / Tiempo', 'Tuple / Tupla'), [(t, steps[t]) for t in sorted({0, len(tail), len(tail) + alpha})]))


def run_radical(params):
    params = json.loads(params)
    try:
        n, m = params_pair(params)
        radical = prod(factors(m))
        _, cycle, shifts = relations(n, m)
        _, reduced, radical_shifts = relations(n, radical)
    except ValueError as exc:
        return error(str(exc))
    ok = shifts.keys() == radical_shifts.keys()
    original = [len(cycle), min(shifts.values())]
    reduced_times = [len(reduced), min(radical_shifts.values())]
    comparison = svg_plot([
        {'x': [0, 1], 'y': original, 'name': f'm = {m}', 'color': '#006f88', 'size': 5},
        {'x': [0, 1], 'y': reduced_times, 'name': f'rad m = {radical}', 'color': '#b75b21', 'size': 3},
    ], title='Times before and after reduction / Tiempos antes y después de reducir',
        xlabel='0 = period / período · 1 = first return / primer retorno', ylabel='Steps / Pasos')
    return result(f'rad({m}) = {radical}. B(n,m) = B(n,rad m): '
                  + ('match / coincide' if ok else 'MISMATCH / DISCREPA')
                  + f'. Periods / Períodos: {len(cycle)} versus {len(reduced)}. '
                  + f'Common shift classes / Clases de giro comunes: {sorted(shifts.keys() & radical_shifts.keys())}.',
                  [comparison],
                  table(('Modulus / Módulo', 'Period / Período', 'First return / Primer retorno', 'B'),
                        [(m, len(cycle), min(shifts.values()), sorted(shifts)),
                         (radical, len(reduced), min(radical_shifts.values()), sorted(radical_shifts))]))


def order(base, modulus, signs=False):
    if modulus == 1:
        return 1
    current, exponent = base % modulus, 1
    while current != 1 and not (signs and current == modulus - 1):
        current = current * base % modulus
        exponent += 1
    return exponent


def run_six(params):
    params = json.loads(params)
    try:
        _, m = params_pair({'n': 6, 'm': params['m']})
        _, cycle, shifts = relations(6, m)
    except ValueError as exc:
        return error(str(exc))
    parts = factors(m)
    k, ell = parts.get(2, 0), parts.get(3, 0)
    u = m // (2**k * 3**ell)
    modulus = 2**(k + 1) * u if k else u
    exponent = lcm(order(4, u), order(3, modulus, signs=True), 3**ell)
    delta = int(modulus > 1 and pow(3, exponent, modulus) != 1)
    beta = (exponent + 3 * delta) % 6
    expected_size = 6 // gcd(6, beta)
    # W = D² H⁻¹, tested on the same cyclic module as the direct return.
    w_power = shift(cycle[(2 * exponent) % len(cycle)], (-exponent) % 6)
    ok = min(shifts.values()) == 2 * exponent and shifts.get(beta) == 2 * exponent
    ok = ok and len(shifts) == expected_size and w_power == shift(cycle[0], 3 * delta)
    effective = len({shift(cycle[0], b) for b in shifts})
    first_times = svg_plot([
        {'x': sorted(shifts), 'y': [shifts[b] for b in sorted(shifts)],
         'name': 'Direct first times / Primeros tiempos directos', 'color': '#006f88', 'size': 5},
        {'x': [beta], 'y': [2 * exponent], 'name': 'Predicted first return / Primer retorno predicho',
         'color': '#b75b21', 'size': 3},
    ], title='When each shift is first reached / Cuándo se alcanza cada giro',
        xlabel='Shift exponent / Exponente de giro', ylabel='Time / Tiempo')
    return result(f'W^{exponent} = H^{3 * delta}; first return / primer retorno: '
                  f'D^{2 * exponent} = H^{beta}. Exact check / Control exacto: '
                  + ('match / coincide' if ok else 'MISMATCH / DISCREPA')
                  + f'. Classes / Clases: {len(shifts)}. Distinct actions / Acciones distintas: {effective}.',
                  [first_times],
                  table(('E', 'δ', 'Computed / Calculado', 'Predicted / Predicho'),
                        [(exponent, delta, min(shifts.values()), 2 * exponent)]))


def run_spectrum(params):
    params = json.loads(params)
    try:
        n, m = params_pair(params, 8)
        if m**n > 10_000:
            raise ValueError('Outside enumeration budget / Fuera del límite de 10 000 tuplas.')
        _, cycle, _ = relations(n, m)
    except ValueError as exc:
        return error(str(exc))
    from sympy import Matrix, ZZ, divisors, eye
    from sympy.matrices.normalforms import smith_normal_form
    matrix = Matrix(n, n, lambda i, j: int(j in (i, (i + 1) % n)))
    enum = Counter()
    for v in product(range(m), repeat=n):
        _, cyc = orbit(v, m)
        enum[len(cyc)] += 1
    divisors_of_period = divisors(len(cycle))
    exact = {}
    for d in divisors_of_period:
        snf = smith_normal_form(matrix**d - eye(n), domain=ZZ)
        fixed = prod(gcd(m, int(snf[i, i])) for i in range(n))
        exact[d] = fixed - sum(count for e, count in exact.items() if d % e == 0)
    stable = sum(exact.values())
    assert m**n % stable == 0
    smith = {d: count * (m**n // stable) for d, count in exact.items() if count}
    ok = dict(enum) == smith
    plot = svg_plot([{'x': sorted(enum), 'y': [enum[d] for d in sorted(enum)], 'name': 'Enumeration / Enumeración'}],
                    title='Eventual periods / Períodos eventuales', xlabel='Period / Período', ylabel='Tuples / Tuplas')
    return result(f'{m**n} initial tuples / tuplas iniciales. Stable points / Puntos periódicos: {stable}. '
                  + ('Smith and enumeration match / Smith y enumeración coinciden.' if ok else 'MISMATCH / DISCREPA.'),
                  [plot], table(('Period / Período', 'Enumeration / Enumeración', 'Smith–Möbius'),
                                [(d, enum[d], smith.get(d, 0)) for d in sorted(enum)]))


def histogram_column(r, s, height, colour, label):
    corners = [(r + dx, s + dy) for dx, dy in ((-.32, -.32), (.32, -.32), (.32, .32), (-.32, .32))]
    peak = (r, s, height)
    faces = [[[(*a, 0), (*b, 0)], [peak, peak]] for a, b in zip(corners, corners[1:] + corners[:1])]
    return [{'type': 'surface', 'grid': grid, 'color': colour,
             'opacity': .92 if i == 0 else .78, 'name': label if i == 0 else ''}
            for i, grid in enumerate(faces)]


def density_heatmap(strata):
    side = max(max(r, s) for r, s, _ in strata) + 1
    step = 208 / side
    peak = max(strata.values())
    cells = []
    for (r, s, even), count in strata.items():
        x, y = 44 + step * r, 224 - step * (s + 1)
        colour = '#087e8b' if even else '#8a8074'
        cells.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{step - 1:.2f}" height="{step - 1:.2f}" '
                     f'fill="{colour}" fill-opacity="{.18 + .82 * (count / peak)**.5:.3f}">'
                     f'<title>r={r}, s={s}, count={count}</title></rect>')
    ticks = ''.join(f'<text x="{44 + (i + .5) * step:.1f}" y="239">{i}</text>'
                    f'<text x="32" y="{227 - (i + .5) * step:.1f}">{i}</text>' for i in range(side))
    graphic = ('<svg viewBox="0 0 296 280" xmlns="http://www.w3.org/2000/svg" role="img" '
               'aria-label="Heatmap of two-adic order cells"><rect x="44" y="16" width="208" height="208" '
               'fill="#f4f7f9" stroke="#cfd9dd"/>' + ''.join(cells) +
               f'<g text-anchor="middle" font-size="10">{ticks}<text x="148" y="257">v₂ ordₚ 2</text>'
               '<text x="14" y="120" transform="rotate(-90 14 120)">v₂ ordₚ 3</text>'
               '<rect x="113" y="266" width="9" height="9" fill="#087e8b"/><text x="134" y="274">A₂</text>'
               '<rect x="155" y="266" width="9" height="9" fill="#8a8074"/><text x="180" y="274">¬A₂</text></g></svg>')
    return {'kind': 'svg', 'title': 'Order cells / Celdas de órdenes', 'svg': graphic}


def run_density(params):
    from ducci_density_data import ROWS
    params = json.loads(params)
    try:
        bound = int(params['bound'])
        if not 100 <= bound <= 200_000:
            raise ValueError('Outside cached range / Fuera de la caché: 100 ≤ P ≤ 200 000.')
    except ValueError as exc:
        return error(str(exc))
    records = []
    for line in ROWS.splitlines():
        p, r, s, count = map(int, line.split(','))
        if p >= bound:
            break
        records.append((p, r, s, count))
    strata = Counter((r, s, count % 2 == 0) for _, r, s, count in records if r >= 0)
    split_count = sum(strata.values())
    bars, labelled = [], set()
    for (r, s, even), value in sorted(strata.items()):
        label = 'Even shift count / Recuento par' if even else 'Odd shift count / Recuento impar'
        bars.extend(histogram_column(r, s, 30 * value / split_count,
                                     '#007d76' if even else '#8a8074',
                                     '' if even in labelled else label))
        labelled.add(even)
    errors = sum(value for (r, s, even), value in strata.items()
                 if even != ((s == 0 and r <= 1) or (s >= 2 and s >= r)))
    cuts = sorted({100, bound, *(10**k for k in range(3, 6) if 10**k < bound), *(bound * i // 10 for i in range(1, 10) if bound * i // 10 > 100)})
    names = ('Strong / Fuerte', 'Weak only / Solo débil', 'Neither / Ninguno', '|B| = 2')
    references = (737/1456, 155/1456, 141/364, 27/364)
    colours = ('#087e8b', '#a95621', '#495fa5', '#865caa')
    series = []
    for i, (name, ref, colour) in enumerate(zip(names, references, colours)):
        proportions = []
        for cut in cuts:
            eligible = [b for p, _, _, b in records if p < cut]
            counts = (eligible.count(6), eligible.count(2) + eligible.count(3), eligible.count(1), eligible.count(2))
            proportions.append(counts[i] / len(eligible))
        series.append({'x': cuts, 'y': proportions, 'name': name, 'color': colour})
        series.append({'x': [cuts[0], cuts[-1]], 'y': [ref, ref], 'color': colour, 'mode': 'line'})
    plot = svg_plot(series, title='Prime frequencies / Frecuencias entre primos', xlabel='Prime cutoff / Cota de primos', ylabel='Fraction / Fracción')
    spatial = three_d(bars, 'Frequency pyramids / Pirámides de frecuencia', ('v₂ ord 2', 'v₂ ord 3', 'share / fracción'))
    spatial['zoom'] = .82
    use_pyramids = params.get('geometry', 'heatmap') == 'pyramids'
    cells = spatial if use_pyramids else density_heatmap(strata)
    return result(f'{len(records)} direct prime records / registros directos. '
                  f'Order cells / Celdas de órdenes: {split_count} split primes / primos escindidos. A₂: {errors} discrepancies / discrepancias. '
                  'Points are finite frequencies and lines mark the theoretical limits / Los puntos son frecuencias finitas y las líneas indican los límites teóricos.',
                  [cells, plot],
                  table(('Class / Clase', 'Frequency / Frecuencia', 'Limit / Límite'),
                        [(name, f'{series[2*i]["y"][-1]:.5f}', f'{references[i]:.5f}') for i, name in enumerate(names)]))


def random_shifts():
    n, m = choice(((4, 7), (4, 21), (4, 12), (5, 13), (6, 9), (8, 7), (9, 53), (12, 2)))
    return json.dumps({'n': str(n), 'm': str(m)})


def random_polygon():
    n, m = choice(((4, 7), (4, 11), (5, 13), (6, 2), (6, 7), (8, 7)))
    start = ','.join(str(randint(0, m - 1)) for _ in range(n))
    return json.dumps({'n': str(n), 'm': str(m), 'start': start,
                       'geometry': choice(('torus', 'polygon')), 'step': str(choice((-1, 0, 1, 2)))})


def random_radical():
    n, m = choice(((3, 25), (4, 9), (4, 49), (5, 27), (6, 25), (6, 49), (8, 18)))
    return json.dumps({'n': str(n), 'm': str(m)})


def random_six():
    return json.dumps({'m': str(choice((2, 3, 5, 7, 9, 14, 18, 25, 28, 49)))})


def random_density():
    return json.dumps({'bound': str(randint(5, 200) * 1000), 'geometry': choice(('heatmap', 'pyramids'))})


def random_spectrum():
    n, m = choice(((3, 3), (3, 9), (4, 2), (4, 3), (5, 3), (6, 2)))
    return json.dumps({'n': str(n), 'm': str(m)})
