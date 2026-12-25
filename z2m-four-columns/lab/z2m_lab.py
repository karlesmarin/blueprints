# encaje: labs del blueprint z2m-four-columns (nota z_2M(m,4), m = 5,6,7). Python puro (Pyodide); reutiliza la logica del
# juez independiente juez.py del paquete depositado (psd_rango, rango, forma_matriz, certificados), no inventa formato.
# No es una herramienta de Excovery: es la demostracion en vivo de dos pasos de la nota.
"""Two labs for the note «Exact values of the extended second-order Zarankiewicz number z_2M(m,4) for m = 5, 6, 7».

run_cert:  one base certificate of the m = 5 census, checked in exact fractions (the logic of juez.py: relation,
           rational Gram matrix, non-extreme Gram matrix, subgrid; the 22 Krawczyk witnesses are not checked here).
run_count: the counting argument of Section 4 (cells per row, pigeonhole on the 2-edges, the row that can be deleted)
           and an exhaustive recomputation of z(m,4) for m = 4..7.

Cell numbering as in the checker: cell a = 4·row + column, rows and columns from 0. A display on the m×4 grid has
1-edges (one cell each, the form x_i y_j) and 2-edges (two cells, the form x_i y_j + x_k y_l)."""
import json
import random
import time
from collections import Counter
from fractions import Fraction as Fr
from math import comb, factorial

import labkit as K
import z2m_m5_data as DM

N4 = 4
DATA = DM.DATA
E1 = {int(k): v for k, v in DATA['E1'].items()}
CERTS = DATA['certs']
Z2 = {5: 13, 6: 16, 7: 19}           # z_2(m,4) of the literature the note cites (Löfberg–Qi; Xu–Yan Thm 4.2)
KIND_NAME = {'relacion': 'quadratic relation', 'gram': 'rational Gram matrix of rank ≤ N−1',
             'no_extremo': 'Gram matrix that is not extreme', 'subrejilla': 'subgrid with two rows or two columns',
             'krawczyk': 'Krawczyk test (interval arithmetic)'}


# ---------------------------------------------------------------- exact linear algebra (as in juez.py)
def psd_rank(G):
    """(is positive semidefinite, rank) of a symmetric rational matrix, by elimination with diagonal pivots."""
    G = [[Fr(x) for x in f] for f in G]
    live = list(range(len(G)))
    rank = 0
    while live:
        p = next((i for i in live if G[i][i] != 0), None)
        if p is None:
            return all(G[i][j] == 0 for i in live for j in live), rank
        if G[p][p] < 0:
            return False, rank
        live.remove(p)
        rank += 1
        for i in live:
            if G[i][p] != 0:
                f = G[i][p] / G[p][p]
                for j in live:
                    G[i][j] -= f * G[p][j]
        if any(G[i][i] < 0 for i in live):
            return False, rank
    return True, rank


def mat_rank(A):
    A = [[Fr(x) for x in f] for f in A]
    r = 0
    for c in range(len(A[0]) if A else 0):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        for i in range(r + 1, len(A)):
            if A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def mono(a, b):
    """The monomial x_i x_k y_j y_l of the product of the cell variables a = (i,j) and b = (k,l)."""
    return (tuple(sorted((a // N4, b // N4))), tuple(sorted((a % N4, b % N4))))


def form_of_matrix(G, cells):
    P = Counter()
    for i, a in enumerate(cells):
        for j, b in enumerate(cells):
            if G[i][j]:
                P[mono(a, b)] += Fr(G[i][j])
    return {k: v for k, v in P.items() if v}


def form_of_display(forms):
    P = Counter()
    for f in forms:
        for a in f:
            for b in f:
                P[mono(a, b)] += 1
    return dict(P)


def symmetric(G):
    return all(len(f) == len(G) for f in G) and all(G[i][j] == G[j][i] for i in range(len(G)) for j in range(i))


# ---------------------------------------------------------------- one certificate
def display_forms(cert):
    singles = E1[cert['g1']]
    pairs = [tuple(p) for p in cert['pares']]
    return singles, pairs, [[c] for c in singles] + [list(p) for p in pairs]


def cert_steps(cert):
    """(verdict, steps): verdict True / False / None (cannot be checked here); steps = [(what, value, ok)]."""
    singles, pairs, forms = display_forms(cert)
    n_forms = len(forms)
    free = set(range(5 * N4)) - set(singles)
    steps = []
    valid = (all(p != q and p in free and q in free for p, q in pairs) and
             len(set(map(frozenset, pairs))) == len(pairs))
    steps.append(('the 2-edges are distinct pairs of cells outside the 1-edges E1',
                  '%d one-cell forms + %d two-cell forms: N = %d' % (len(singles), len(pairs), n_forms), valid))
    kind = cert['tipo']
    if not valid:
        return False, steps
    P = form_of_display(forms)
    if kind == 'relacion':
        fs = cert['formas']
        same = sorted(map(sorted, fs)) == sorted(map(sorted, forms))
        steps.append(('the forms of the certificate are those of the display', '%d forms' % len(fs), same))
        cs = cert['c']
        shape = all(0 <= i <= j < len(fs) and int(v) == v for i, j, v in cs)
        nonzero = sum(1 for _, _, v in cs if v != 0)
        steps.append(('C has integer entries c_ij (i ≤ j) and is not zero', '%d nonzero entries: %s' % (
            nonzero, ', '.join('c(%d,%d)=%s' % (i, j, v) for i, j, v in cs if v != 0)), shape and nonzero > 0))
        if not (same and shape):
            return False, steps
        S = Counter()
        for i, j, v in cs:
            for a in fs[i]:
                for b in fs[j]:
                    S[mono(a, b)] += v
        left = sum(1 for v in S.values() if v != 0)
        steps.append(('the polynomial Σ c_ij f_i f_j, expanded', '%d monomials appear, %d have a nonzero coefficient' % (
            len(S), left), left == 0))
        return nonzero > 0 and left == 0, steps
    if kind == 'gram':
        cells = cert['celdas']
        G = [[Fr(x) for x in f] for f in cert['G']]
        sq = len(G) == len(cells) and len(set(cells)) == len(cells) and symmetric(G)
        steps.append(('G is a symmetric matrix indexed by %d distinct cells' % len(cells), '%d × %d' % (len(G), len(G)), sq))
        if not sq:
            return False, steps
        same = form_of_matrix(G, cells) == {k: Fr(v) for k, v in P.items() if v}
        steps.append(('the polynomial of G equals P_G', '%d monomials in P_G' % len(P), same))
        psd, r = psd_rank(G)
        steps.append(('G is positive semidefinite (exact elimination)', 'rank %d' % r, psd))
        steps.append(('rank G ≤ N − 1', '%d ≤ %d' % (r, n_forms - 1), psd and r <= n_forms - 1))
        return same and psd and r <= n_forms - 1, steps
    if kind == 'no_extremo':
        cells = cert['celdas']
        G1 = [[Fr(x) for x in f] for f in cert['G1']]
        D = [[Fr(x) for x in f] for f in cert['D']]
        sq = (len(G1) == len(cells) and len(D) == len(cells) and len(set(cells)) == len(cells) and
              symmetric(G1) and symmetric(D))
        steps.append(('G1 and D are symmetric matrices indexed by %d distinct cells' % len(cells), '%d × %d' % (
            len(G1), len(G1)), sq))
        if not sq:
            return False, steps
        nz = sum(1 for f in D for x in f if x != 0)
        steps.append(('D is not zero', '%d nonzero entries' % nz, nz > 0))
        same = form_of_matrix(G1, cells) == {k: Fr(v) for k, v in P.items() if v}
        steps.append(('the polynomial of G1 equals P_G', '%d monomials in P_G' % len(P), same))
        dz = form_of_matrix(D, cells)
        steps.append(('the polynomial of D is zero (u^T D u ≡ 0)', '%d monomials left' % len(dz), not dz))
        psd, r = psd_rank(G1)
        steps.append(('G1 is positive semidefinite of rank ≤ N', 'rank %d, N = %d' % (r, n_forms), psd and r <= n_forms))
        inside = mat_rank(G1 + D) == mat_rank(G1)
        steps.append(('ker G1 ⊆ ker D (the rows of D lie in the row space of G1)', 'rank [G1; D] = rank G1 = %d' % mat_rank(
            G1) if inside else 'rank [G1; D] ≠ rank G1', inside))
        return nz > 0 and same and not dz and psd and r <= n_forms and inside, steps
    if kind == 'subrejilla':
        R, C = set(cert['filas']), set(cert['columnas'])
        two = min(len(R), len(C)) == 2
        steps.append(('the subgrid R × C has two rows or two columns', 'rows %s, columns %s' % (sorted(R), sorted(C)), two))
        inside = sum(1 for f in forms if all(c // N4 in R and c % N4 in C for c in f))
        need = max(len(R), len(C)) + 1
        steps.append(('forms of the display lying inside R × C, against max(|R|,|C|) + 1 = BSR(a,2)',
                      '%d > %d' % (inside, need), inside > need))
        return two and inside > need, steps
    steps.append(('a rational enclosure of a real PSD Gram matrix of rank N − 1 (Krawczyk test)',
                  'the witness is validated by interval arithmetic (numpy, mpmath) in the supplement, not in this lab',
                  None))
    return None, steps


def tamper(cert):
    """A copy with one thing changed so that the certificate must be rejected (None for Krawczyk: no witness here)."""
    c = json.loads(json.dumps(cert))
    k = c['tipo']
    if k == 'relacion':
        c['c'][0][2] += 1
        return c, 'the coefficient c(%d,%d) was raised by 1' % (c['c'][0][0], c['c'][0][1])
    if k in ('gram', 'no_extremo'):
        key = 'G' if k == 'gram' else 'G1'
        M = c[key]
        i, j = next(((i, j) for i in range(len(M)) for j in range(i) if Fr(M[i][j]) != 0), (0, 0))
        v = str(Fr(M[i][j]) + Fr(1, 7))
        M[i][j] = M[j][i] = v
        return c, 'the entry (%d,%d) of %s was raised by 1/7' % (i, j, key)
    if k == 'subrejilla':
        R, C = c['filas'], c['columnas']
        _, _, forms = display_forms(c)
        side = 'columnas' if len(C) == 2 else 'filas'
        best = None
        for pair in [(a, b) for a in range(5 if side == 'filas' else 4) for b in range(a)]:
            R2, C2 = (R, list(pair)) if side == 'columnas' else (list(pair), C)
            n = sum(1 for f in forms if all(x // N4 in R2 and x % N4 in C2 for x in f))
            if best is None or n < best[0]:
                best = (n, list(pair))
        c[side] = best[1]
        return c, 'the two %s were replaced by %s' % ('columns' if side == 'columnas' else 'rows', best[1])
    return None, 'a Krawczyk witness is not shipped, so it cannot be tampered with here'


def grid_svg(m, singles, edges, title='', deleted=None, c4=None, cell=44):
    colours = K.PALETTE[1:] + ['#00838F', '#AD1457']
    ox, oy, w = 34, 26, 4 * cell
    H = oy + m * cell + 34
    pos = {}
    o = ['<svg viewBox="0 0 %d %d" style="max-width:100%%;background:#fff" xmlns="http://www.w3.org/2000/svg">'
         % (ox + w + 130, H), '<text x="%d" y="16" font-size="12" text-anchor="middle">%s</text>' % (ox + w / 2, K.esc(title))]
    ecol = {}
    for k, (a, b) in enumerate(edges):
        ecol[a] = ecol[b] = colours[k % len(colours)]
    sset = set(singles)
    for r in range(m):
        o.append('<text x="%d" y="%d" font-size="10" text-anchor="end" fill="#555">row %d</text>' % (ox - 4, oy + r * cell + cell / 2 + 3, r))
        for c in range(4):
            a = r * 4 + c
            x, y = ox + c * cell, oy + r * cell
            pos[a] = (x + cell / 2, y + cell / 2)
            if a in sset:
                fill, txt = '#1B6F8C', '#fff'
            elif a in ecol:
                fill, txt = ecol[a], '#fff'
            else:
                fill, txt = '#fff', '#999'
            o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s" stroke="#bbb"/>' % (x, y, cell, cell, fill))
            o.append('<text x="%.1f" y="%.1f" font-size="11" text-anchor="middle" fill="%s">%d</text>' % (x + cell / 2, y + cell / 2 + 4, txt, a))
    for k, (a, b) in enumerate(edges):
        (x1, y1), (x2, y2) = pos[a], pos[b]
        o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="3" opacity="0.7"/>'
                 % (x1, y1, x2, y2, colours[k % len(colours)]))
    if c4:
        i, j, cols = c4
        for r in (i, j):
            o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="#C62828" stroke-width="3"/>'
                     % (ox - 2, oy + r * cell - 2, w + 4, cell + 4))
    if deleted is not None:
        o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="#C62828" stroke-width="3" stroke-dasharray="6 3"/>'
                 % (ox - 2, oy + deleted * cell - 2, w + 4, cell + 4))
    o.append('<rect x="%d" y="%d" width="10" height="10" fill="#1B6F8C"/><text x="%d" y="%d" font-size="11">1-edge cell</text>'
             % (ox + w + 12, oy + 4, ox + w + 26, oy + 13))
    o.append('<rect x="%d" y="%d" width="10" height="10" fill="%s"/><text x="%d" y="%d" font-size="11">2-edge (joined)</text>'
             % (ox + w + 12, oy + 22, colours[0], ox + w + 26, oy + 31))
    o.append('</svg>')
    return {'kind': 'svg', 'svg': ''.join(o), 'title': ''}


def run_cert(params):
    p = json.loads(params)
    try:
        idx = int(p.get('index', 0))
        tam = int(p.get('tamper', 0))
    except (ValueError, TypeError):
        return K.error('index and tamper must be integers.')
    if not 0 <= idx < len(CERTS) or tam not in (0, 1):
        return K.error('Choose an index from 0 to %d and tamper 0 or 1.' % (len(CERTS) - 1))
    cert = CERTS[idx]
    note = ''
    if tam:
        cert2, what = tamper(cert)
        if cert2 is None:
            note = ' (Tamper requested, but %s.)' % what
        else:
            cert, note = cert2, ' Tampered: %s.' % what
    singles, pairs, forms = display_forms(cert)
    verdict, steps = cert_steps(cert)
    kinds = Counter(c['tipo'] for c in CERTS)
    lay = {1: 'one 2-edge', 2: 'two 2-edges', 3: 'three 2-edges', 4: 'four 2-edges'}.get(len(pairs), '%d 2-edges' % len(pairs))
    head = ('Certificate %d of %d: %s. It is attached to the 5×4 display with the 10 cells of E1 class %d (of the 3 classes '
            'of C4-free 10-cell sets under row and column permutations) and %s, %s; N = %d forms, so reducibility means '
            'fewer than %d squares.' % (idx, len(CERTS), KIND_NAME[cert['tipo']], cert['g1'], lay,
                                        ', '.join('%d+%d' % tuple(q) for q in pairs), len(forms), len(forms)))
    if verdict is True:
        end = ' Exact check: ACCEPTED, so this display is reducible.'
    elif verdict is False:
        end = ' Exact check: REJECTED' + (' (as it must be after tampering).' if tam and note.startswith(' Tampered') else '.')
    else:
        end = (' This certificate is of the Krawczyk kind: its witness is checked by interval arithmetic outside the '
               'browser, so this lab does not verify it (verdict: not checked here).')
    census = ', '.join('%d %s' % (kinds[k], k_) for k, k_ in (('relacion', 'by relation'), ('gram', 'by rational Gram'),
                                                               ('no_extremo', 'by non-extremality'),
                                                               ('subrejilla', 'by subgrid'), ('krawczyk', 'by Krawczyk')))
    txt = (head + note + end + ' The census has %d base certificates: %s; %d of them are checked here.'
           % (len(CERTS), census, len(CERTS) - kinds['krawczyk']))
    fig = grid_svg(5, singles, [tuple(q) for q in pairs],
                   title='certificate %d: E1 class %d with its %d two-cell form(s)' % (idx, cert['g1'], len(pairs)))
    rows = [[w, v, 'not checked here' if ok is None else ('yes' if ok else 'NO')] for w, v, ok in steps]
    return K.result(txt, [fig], K.table(['step of the check', 'value', 'result'], rows))


def random_cert():
    return json.dumps({'index': str(random.randint(0, len(CERTS) - 1)), 'tamper': str(random.randint(0, 1))})


# ---------------------------------------------------------------- C4-free sets of cells on the m×4 grid
POP = [bin(a).count('1') for a in range(16)]
BIG = [a for a in range(16) if POP[a] >= 2]


def _compatible_sets():
    out = []

    def rec(i, chosen):
        out.append(tuple(chosen))
        for j in range(i, len(BIG)):
            if all(POP[BIG[j] & c] <= 1 for c in chosen):
                chosen.append(BIG[j])
                rec(j + 1, chosen)
                chosen.pop()
    rec(0, [])
    return out


def extremal(m, sets=None):
    """z(m,4) and the structures of the extremal sets, by symmetry. A C4-free set is a list of m rows, each a subset of
    the 4 columns, any two sharing at most one column. Rows with two or more cells are pairwise different (two equal
    ones share ≥ 2 columns), the others carry one cell or none, and a row with one cell never hurts: so the best
    total for a set S of 'big' rows is Σ|row| + (m − |S|). Returns (z, [(S, weight)], number of labelled extremal sets)."""
    sets = sets or _compatible_sets()
    best, opt = -1, []
    for S in sets:
        if len(S) > m:
            continue
        tot = sum(POP[a] for a in S) + m - len(S)
        if tot > best:
            best, opt = tot, []
        if tot == best:
            opt.append((S, factorial(m) // factorial(m - len(S)) * 4 ** (m - len(S))))
    return best, opt, sum(w for _, w in opt)


def random_extremal(m, rng, sets=None):
    z, opt, _ = extremal(m, sets)
    S = rng.choices([s for s, _ in opt], weights=[w for _, w in opt])[0]
    rows = list(S) + [1 << rng.randrange(4) for _ in range(m - len(S))]
    rng.shuffle(rows)
    return cells_of(rows)


def cells_of(rows):
    return [4 * r + c for r, mk in enumerate(rows) for c in range(4) if mk >> c & 1]


def rows_of(cells, m):
    rows = [0] * m
    for a in cells:
        rows[a // 4] |= 1 << (a % 4)
    return rows


def find_c4(rows):
    for i in range(len(rows)):
        for j in range(i):
            both = rows[i] & rows[j]
            if POP[both] >= 2:
                return j, i, [c for c in range(4) if both >> c & 1][:2]
    return None


def parse_ints(s):
    return [int(x) for x in str(s).replace(',', ' ').replace(';', ' ').split()]


def parse_edges(s):
    out = []
    for tok in str(s).replace(',', ' ').replace(';', ' ').split():
        a, b = tok.split('-')
        out.append((int(a), int(b)))
    return out


def is_star_forest(edges):
    deg = Counter(c for e in edges for c in e)
    return len(set(map(frozenset, edges))) == len(edges) and all(deg[a] == 1 or deg[b] == 1 for a, b in edges)


def random_edges(m, cells, k, rng):
    free = [c for c in range(4 * m) if c not in set(cells)]
    for _ in range(5000):
        edges = []
        while len(edges) < k:
            a, b = rng.sample(free, 2)
            if (a, b) not in edges and (b, a) not in edges:
                edges.append((a, b))
        if is_star_forest(edges):
            return edges
    return None


def argument(m, cells, edges, z):
    """The counting argument of Section 4 on a concrete display: for each row, how many cells of E1 and how many
    2-edges touch it; the row with the fewest touches; what is left after deleting it."""
    rows = rows_of(cells, m)
    per_row = [POP[a] for a in rows]
    touch = [0] * m
    for a, b in edges:
        for r in {a // 4, b // 4}:
            touch[r] += 1
    r_del = min(range(m), key=lambda r: (touch[r], r))
    left_cells = len(cells) - per_row[r_del]
    left_edges = len(edges) - touch[r_del]
    pair_use = sum(comb(x, 2) for x in per_row)
    return dict(per_row=per_row, touch=touch, r_del=r_del, left_cells=left_cells, left_edges=left_edges,
                pair_use=pair_use, K=len(edges), extremal=len(cells) == z, uniform=all(x == 2 for x in per_row))


def run_count(params):
    p = json.loads(params)
    try:
        m = int(p.get('m', 6))
        seed = int(p.get('seed', 1))
    except (ValueError, TypeError):
        return K.error('m and the seed must be integers.')
    if not 4 <= m <= 7:
        return K.error('Choose 4 ≤ m ≤ 7: the note computes z(m,4) and uses the counting argument for m = 6; the '
                       'enumeration here is exact for these sizes.')
    t0 = time.perf_counter()
    sets = _compatible_sets()
    zt = {mm: extremal(mm, sets) for mm in range(4, 8)}
    ms = (time.perf_counter() - t0) * 1000
    z, _, n_opt = zt[m]
    rng = random.Random(seed)
    cells_txt = str(p.get('cells', '')).strip()
    try:
        if cells_txt:
            cells = sorted(set(parse_ints(cells_txt)))
            if not cells or cells[0] < 0 or cells[-1] >= 4 * m:
                return K.error('Cells are numbers from 0 to %d (cell = 4·row + column).' % (4 * m - 1))
            drawn = False
        else:
            cells, drawn = sorted(random_extremal(m, rng, sets)), True
    except ValueError:
        return K.error('Cells: integers separated by commas, e.g. 0,1,4,6,…')
    rows = rows_of(cells, m)
    summary = ('Exhaustive recomputation (%.1f ms in this browser): z(4..7, 4) = %s; the number of extremal sets '
               '(labelled, all rows distinguishable) is %s; here m = %d: z(%d,4) = %d, with %d extremal sets. '
               % (ms, ', '.join(str(zt[mm][0]) for mm in range(4, 8)), ', '.join(str(zt[mm][2]) for mm in range(4, 8)),
                  m, m, z, n_opt))
    c4 = find_c4(rows)
    if c4:
        i, j, cc = c4
        fig = grid_svg(m, cells, [], title='REJECTED: rows %d and %d share columns %d and %d' % (i, j, cc[0], cc[1]), c4=c4)
        txt = ('The set of %d cells is NOT C4-free: rows %d and %d both contain columns %d and %d, the four cells '
               '%s form a 4-cycle. Rejected; the counting argument is only for C4-free sets. %s'
               % (len(cells), i, j, cc[0], cc[1], ', '.join(str(4 * r + c) for r in (i, j) for c in cc), summary))
        return K.result(txt, [fig], K.table(['row', 'cells of E1', 'columns'],
                                            [[r, bin(rows[r]).count('1'), ' '.join(str(c) for c in range(4) if rows[r] >> c & 1)]
                                             for r in range(m)]))
    if len(cells) > z:
        return K.error('A C4-free set with %d > z(%d,4) = %d cells cannot exist; the exhaustive search says z = %d.'
                       % (len(cells), m, z, z))
    edges, how = [], ''
    if m >= 5:
        k = Z2[m] - z + 1
        edges_txt = str(p.get('edges', '')).strip()
        try:
            if edges_txt:
                edges = parse_edges(edges_txt)
                how = 'the ones you gave'
            else:
                edges = random_edges(m, cells, k, rng) or []
                how = 'drawn at random from the seed as a star forest, the shape of the m = 5 census'
        except ValueError:
            return K.error('Edges: pairs a-b of cells, e.g. 3-5, 7-9.')
        free = set(range(4 * m)) - set(cells)
        if any(a == b or a not in free or b not in free for a, b in edges) or len(set(map(frozenset, edges))) != len(edges):
            return K.error('Every 2-edge joins two different cells outside E1, and no 2-edge is repeated.')
    A = argument(m, cells, edges, z)
    dele = A['r_del'] if (m == 6 and A['extremal'] and A['uniform'] and edges) else None
    fig = grid_svg(m, cells, edges, title='m = %d: %d cells%s%s' % (m, len(cells), ' (random, seed %d)' % seed if drawn else '',
                                                                     ', %d 2-edges' % len(edges) if edges else ''), deleted=dele)
    lines = ['The set of %d cells is C4-free (no two rows share two columns). ' % len(cells)]
    lines.append('It has %s z(%d,4) = %d cells. ' % ('exactly' if len(cells) == z else 'fewer than', m, z))
    lines.append('Cells per row: %s; column pairs used: Σ C(r,2) = %d, and a 4-column row can offer only C(4,2) = 6 '
                 'different pairs. ' % (', '.join(str(x) for x in A['per_row']), A['pair_use']))
    if m == 6 and A['extremal']:
        lines.append('With 12 cells in 6 rows, Σ C(r,2) ≤ 6 forces every row to have exactly 2 (by convexity: 6 rows of '
                     'size 2 use exactly 6 pairs, any other split uses more). ')
    if edges:
        lines.append('The display has %d 2-edges on free cells (%s; the note needs z_2 − z + 1 = %d); the number of 2-edges '
                     'touching each row is %s, and these add up to at most 2·%d = %d. '
                     % (len(edges), how, Z2[m] - z + 1, ', '.join(str(x) for x in A['touch']), len(edges), 2 * len(edges)))
        if m == 6 and A['extremal'] and A['uniform']:
            r = A['r_del']
            lines.append('There are 6 rows, and 6 rows each touched by ≥ 2 two-edges would need ≥ 12 > %d touches, so some '
                         'row is touched by at most one: row %d, touched by %d. Deleting it removes %d cells of E1 and %d '
                         'two-edge(s), leaving %d cells on 5 rows (C4-free, z(5,4) = 10: %s) and %d 2-edges: %s the m = 5 case '
                         '(every such display with 10 cells and at least four 2-edges is reducible), hence, by heredity, so '
                         'is this 6×4 display. '
                         % (2 * len(edges), r, A['touch'][r], A['per_row'][r], A['touch'][r], A['left_cells'],
                            'yes' if A['left_cells'] == 10 else 'NO', A['left_edges'],
                            'at least four remain, so the display is reduced to' if A['left_edges'] >= 4
                            else 'only %d remain, FEWER than the four the census covers; the argument does not apply to this' % A['left_edges']))
        else:
            lines.append('The note uses this deletion only for m = 6 with an extremal set (every row has exactly two '
                         'cells); here it is not claimed: %s. '
                         % ('the set is not extremal' if not A['extremal'] else
                            'rows have different numbers of cells, so deleting one does not leave a z(m−1,4)-cell set'
                            if not A['uniform'] else 'm = %d is proved by the SAT refutation of Section 5, not by deletion' % m))
    elif m == 4:
        lines.append('For m = 4 the note has no 2-edge statement; only z(4,4) = %d is recomputed. ' % z)
    txt = ''.join(lines) + summary
    rows_t = [[r, A['per_row'][r], ' '.join(str(c) for c in range(4) if rows[r] >> c & 1),
               A['touch'][r] if edges else '-', 'deleted' if dele == r else ''] for r in range(m)]
    return K.result(txt, [fig], K.table(['row', 'cells of E1', 'columns', '2-edges touching it', ''], rows_t))


def random_count():
    return json.dumps({'m': str(random.choice([5, 6, 6, 6, 7])), 'seed': str(random.randint(0, 9999)), 'cells': '', 'edges': ''})


if __name__ == '__main__':
    for f, a in ((run_cert, {'index': '0'}), (run_count, {'m': '6'})):
        t = time.perf_counter()
        r = json.loads(f(json.dumps(a)))
        print(f.__name__, '%.4fs' % (time.perf_counter() - t), r.get('error') or r['text'][:900])
