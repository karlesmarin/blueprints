# encaje: lab del blueprint z2m-four-columns (Lema 6, lem:skel), contenido de un lab de Lemmario (excovery.lemmario,
# probado con labweb): un conjunto C4-free en m×4 leído sobre el tetraedro de las 4 columnas. Python puro (Pyodide);
# usa labkit.three_d (lab3d.js) y z2m_lab (extremal, rows_of, random_extremal, E1 del paquete). No es herramienta.
"""Lab «the four columns as a tetrahedron» (Lemma 6 of the note and the remark on Čulík after it).

The four columns are the vertices of a tetrahedron and the C(4,2) = 6 column pairs its edges. A row with two cells is
an edge, a row with three cells a face (its three edges), a row with four cells the whole tetrahedron (all six edges),
a row with one cell a ball at its vertex. Two rows share two columns (a rectangle, a C4) exactly when some edge is
used twice. Cells are numbered as in the other labs: cell = 4·row + column, from 0."""
import json
import random
from itertools import combinations, permutations

import labkit as K
import z2m_lab as Z

VERT = [(1.0, 1.0, 1.0), (1.0, -1.0, -1.0), (-1.0, 1.0, -1.0), (-1.0, -1.0, 1.0)]
COLCOL = ['#6A1B9A', '#2E7D32', '#B5530F', '#00838F']          # one colour per column (vertex)
ROWCOL = ['#1B6F8C', '#D81B60', '#7CB342', '#F9A825', '#5E35B1', '#00897B', '#8D6E63', '#3949AB', '#C0CA33']
RED = '#C62828'
SINGLE = '#263238'
PERMS = list(permutations(range(4)))
ZOOM = 0.55   # lab3d.js fits the data box (the cube [-1,1]^3) to the panel; the turning tetrahedron needs ~√3 of it


def cols(mask):
    return [c for c in range(4) if mask >> c & 1]


def canon(rows):
    """The class of a set under row and column permutations: the least sorted tuple of row masks over the 24
    permutations of the columns (rows are a multiset, so sorting removes the row order)."""
    best = None
    for p in PERMS:
        t = tuple(sorted(sum(1 << p[c] for c in cols(r)) for r in rows))
        if best is None or t < best:
            best = t
    return best


def classes(m, sets=None):
    """z(m,4), the number of classes of extremal sets under S_m × S_4, the number of labelled extremal sets, and the
    classes. The rows outside the big rows S carry one cell each (an empty row would lose a cell)."""
    z, opt, n_lab = Z.extremal(m, sets)
    seen = set()
    for S, _ in opt:
        k = m - len(S)

        def rec(start, acc):
            if len(acc) == k:
                seen.add(canon(list(S) + [1 << c for c in acc]))
                return
            for c in range(start, 4):
                rec(c, acc + [c])
        rec(0, [])
    return z, len(seen), n_lab, seen


def partitions_le4(n):
    """p_{≤4}(n): partitions of n into at most 4 parts."""
    def rec(n, maxp, parts):
        if n == 0:
            return 1
        if parts == 0:
            return 0
        return sum(rec(n - x, x, parts - 1) for x in range(min(n, maxp), 0, -1))
    return rec(n, n, 4)


E1_CANON = {k: canon(Z.rows_of(v, 5)) for k, v in Z.E1.items()}


def edge_use(rows):
    """For each column pair, the rows whose cells contain it."""
    use = {pr: [] for pr in combinations(range(4), 2)}
    for r, mk in enumerate(rows):
        for pr in combinations(cols(mk), 2):
            use[pr].append(r)
    return use


def tetra_items(rows):
    """The 3D items of one set: faces, edges (red when used twice), unused edges, the vertices and the balls."""
    use = edge_use(rows)
    items = []
    for r, mk in enumerate(rows):
        cs = cols(mk)
        col = ROWCOL[r % len(ROWCOL)]
        if len(cs) >= 3:
            for k, (a, b, c) in enumerate(combinations(cs, 3)):
                A, B, C = (list(VERT[x]) for x in (a, b, c))
                items.append({'type': 'surface', 'grid': [[A, B], [C, C]], 'color': col, 'opacity': 0.38,
                              'name': ('row %d: columns %s, a face' % (r, ', '.join(map(str, cs))) if len(cs) == 3
                                       else 'row %d: all four columns, every face' % r) if k == 0 else ''})
    for (a, b), rs in sorted(use.items()):
        pts = [list(VERT[a]), list(VERT[b])]
        if len(rs) >= 2:
            items.append(K.curve3(pts, name='columns %d–%d used by rows %s: a rectangle (C4)'
                                  % (a, b, ' and '.join(map(str, rs))), color=RED, width=7))
        elif len(rs) == 1:
            r = rs[0]
            n = len(cols(rows[r]))
            items.append(K.curve3(pts, name=('row %d: columns %d–%d' % (r, a, b)) if n == 2 else '',
                                  color=ROWCOL[r % len(ROWCOL)], width=5 if n == 2 else 3))
        else:
            items.append(K.curve3(pts, name='', color='#B0BEC5', width=1.5, dash=True))
    for c in range(4):
        items.append(K.points3([list(VERT[c])], name='column %d' % c, color=COLCOL[c], size=9, opacity=1))
    balls, k_at = [], [0] * 4
    for r, mk in enumerate(rows):
        cs = cols(mk)
        if len(cs) == 1:
            c = cs[0]
            f = 1.22 + 0.2 * k_at[c]
            k_at[c] += 1
            balls.append([VERT[c][0] * f, VERT[c][1] * f, VERT[c][2] * f])
    if balls:
        items.append(K.points3(balls, name='a row with one cell (a ball at its column)', color=SINGLE, size=6, opacity=1))
    return items


def grid2d(sets, titles, cell=30):
    """The m×4 grids side by side: the cells of a row in the row's colour, single cells dark, the rows of a
    rectangle framed in red; columns headed in the colour of their vertex."""
    gw = 4 * cell + 120
    m_max = max(len(r) for r in sets)
    W, H = gw * len(sets) + 10, 44 + m_max * cell + 10
    # natural width (with only max-width the svg filled the panel: a 6×4 grid 800 px wide pushed the 3D figure away)
    o = ['<svg width="%d" viewBox="0 0 %d %d" style="max-width:100%%;height:auto;background:#fff" '
         'xmlns="http://www.w3.org/2000/svg">' % (int(W * 1.3), W, H)]
    for g, (rows, title) in enumerate(zip(sets, titles)):
        ox, oy = 46 + g * gw, 40
        o.append('<text x="%d" y="13" font-size="12" text-anchor="middle">%s</text>' % (ox + 2 * cell, K.esc(title)))
        for c in range(4):
            o.append('<text x="%d" y="%d" font-size="11" font-weight="bold" text-anchor="middle" fill="%s">col %d</text>'
                     % (ox + c * cell + cell / 2, oy - 6, COLCOL[c], c))
        use = edge_use(rows)
        bad = {r for rs in use.values() if len(rs) >= 2 for r in rs}
        for r, mk in enumerate(rows):
            n = len(cols(mk))
            fillrow = SINGLE if n == 1 else ROWCOL[r % len(ROWCOL)]
            o.append('<text x="%d" y="%d" font-size="10" text-anchor="end" fill="#555">row %d</text>'
                     % (ox - 4, oy + r * cell + cell / 2 + 3, r))
            for c in range(4):
                on = mk >> c & 1
                o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s" stroke="#bbb"/>'
                         % (ox + c * cell, oy + r * cell, cell, cell, fillrow if on else '#fff'))
                o.append('<text x="%.1f" y="%.1f" font-size="10" text-anchor="middle" fill="%s">%d</text>'
                         % (ox + c * cell + cell / 2, oy + r * cell + cell / 2 + 4, '#fff' if on else '#aaa', 4 * r + c))
            what = {0: 'empty', 1: 'vertex %s' % ''.join(map(str, cols(mk))), 2: 'edge %s' % '–'.join(map(str, cols(mk))),
                    3: 'face %s' % ''.join(map(str, cols(mk))), 4: 'all'}[n]
            o.append('<text x="%d" y="%d" font-size="10" fill="%s">%s</text>'
                     % (ox + 4 * cell + 6, oy + r * cell + cell / 2 + 3, RED if r in bad else '#555', what))
            if r in bad:
                o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s" stroke-width="2.5"/>'
                         % (ox - 1, oy + r * cell - 1, 4 * cell + 2, cell + 2, RED))
    o.append('</svg>')
    return {'kind': 'svg', 'svg': ''.join(o), 'title': ''}


def describe(rows, m, z, n_cls):
    """The verdict on one set: C4-free, extremal, the partition (m ≥ 6) or the class of E1 (m = 5)."""
    use = edge_use(rows)
    n = sum(len(cols(r)) for r in rows)
    twice = [(pr, rs) for pr, rs in sorted(use.items()) if len(rs) >= 2]
    sizes = [len(cols(r)) for r in rows]
    if twice:
        return ('NOT C4-free: %s. Two rows with two common columns are a rectangle, so this set is not allowed. '
                % '; '.join('the edge %d–%d is used by rows %s' % (a, b, ' and '.join(map(str, rs)))
                            for (a, b), rs in twice)), False
    out = []
    used = sum(1 for rs in use.values() if rs)
    out.append('C4-free: no edge of the tetrahedron is used twice (%d of the 6 edges used). ' % used)
    excess = sum(s - 1 for s in sizes if s >= 1)
    out.append('Cells: %d = %d non-empty rows + %d cells beyond the first in each row; the second number is at most '
               'Σ C(r,2) = %d ≤ 6, so |E| ≤ m + 6 = %d. ' % (n, sum(1 for s in sizes if s), excess,
                                                           sum(s * (s - 1) // 2 for s in sizes), m + 6))
    if n == z:
        out.append('EXTREMAL: %d = z(%d,4) cells. ' % (n, m))
    else:
        out.append('Not extremal: %d < z(%d,4) = %d. ' % (n, m, z))
    if m >= 6 and n == z:
        at = [sum(1 for r in rows if cols(r) == [c]) for c in range(4)]
        part = sorted([x for x in at if x], reverse=True)
        if m == 6:
            out.append('As Lemma 6 says, the six rows use the six edges once each and no row is left for a ball: '
                       'm − 6 = 0, the empty partition. ')
        else:
            out.append('As Lemma 6 says, six rows use the six edges once each and the other %d row%s one cell; the '
                       'balls per vertex (%s) give the partition %d = %s of m − 6 into at most 4 parts. '
                       % (m - 6, ' has' if m == 7 else 's have', ', '.join('column %d: %d' % (c, at[c]) for c in range(4)),
                          m - 6, ' + '.join(map(str, part))))
    if m == 5 and n == z:
        k = [c for c, cn in E1_CANON.items() if cn == canon(rows)]
        out.append('This is E1 class %s of the note (of the 3 classes of C4-free 10-cell sets in 5×4); row sizes %s. '
                   % (k[0] if k else '?', ', '.join(map(str, sizes))))
    if any(s >= 3 for s in sizes):
        out.append('A row with three cells is a face: it uses three edges for two extra cells, where three rows of two '
                   'cells would give three. ')
    return ''.join(out), True


def run_tetra(params):
    p = json.loads(params)
    try:
        m = int(p.get('m', 6))
        seed = int(p.get('seed', 1))
    except (ValueError, TypeError):
        return K.error('m and the seed must be integers.')
    if not 4 <= m <= 9:
        return K.error('Choose 4 ≤ m ≤ 9.')
    sets = Z._compatible_sets()
    z, n_cls, n_lab, _ = classes(m, sets)
    txt_cells = str(p.get('cells', '')).strip()
    head = ('Exhaustive search: z(%d,4) = %d; %d labelled extremal sets in %d class%s under row and column '
            'permutations%s.' % (m, z, n_lab, n_cls, '' if n_cls == 1 else 'es',
                                 ', and p≤4(m − 6) = %d' % partitions_le4(m - 6) if m >= 6 else ''))
    if txt_cells.upper() == 'E1':
        if m != 5:
            return K.error('The three classes of E1 are for m = 5: set m = 5.')
        ks = sorted(Z.E1)
        rows3 = [Z.rows_of(Z.E1[k], 5) for k in ks]
        fig2 = grid2d(rows3, ['E1 class %d' % k for k in ks])
        fig3 = K.three_d([], title='the three classes of E1 (m = 5) on the tetrahedron of the columns', axes=('', '', ''),
                         slider={'label': 'E1 class', 'values': ks, 'items': [tetra_items(r) for r in rows3], 'start': 0})
        fig3['zoom'] = ZOOM
        txt = ('The three classes of C4-free sets of z(5,4) = 10 cells in 5×4, the representatives of the note (from the '
               'deposited archive); the slider under the tetrahedron goes through them. Class 0: the face 012, the three '
               'edges to vertex 3, and a ball at a vertex of the face. Class 1: the same face and edges, the ball at '
               'vertex 3. Class 2: five rows of two cells on five of the six edges (all but 2–3). With five rows there is '
               'no room for six edges and a ball, so each class is a part of the tetrahedron. ' + head)
        tab = K.table(['class', 'cells', 'row sizes', 'edges used'],
                      [[k, ','.join(map(str, Z.E1[k])), ' '.join(str(len(cols(r))) for r in rows3[i]),
                        sum(1 for rs in edge_use(rows3[i]).values() if rs)] for i, k in enumerate(ks)])
        return K.result(txt, [fig2, fig3], tab)
    if txt_cells:
        try:
            cells = sorted(set(Z.parse_ints(txt_cells)))
        except ValueError:
            return K.error('Cells: integers separated by commas, e.g. 0,1,4,6,… (or E1 with m = 5).')
        if not cells or cells[0] < 0 or cells[-1] >= 4 * m:
            return K.error('Cells are numbers from 0 to %d (cell = 4·row + column).' % (4 * m - 1))
        where = 'your %d cells' % len(cells)
    else:
        cells = sorted(Z.random_extremal(m, random.Random(seed), sets))
        where = 'a random extremal set (seed %d)' % seed
    rows = Z.rows_of(cells, m)
    verdict, _ = describe(rows, m, z, n_cls)
    fig2 = grid2d([rows], ['m = %d: %s' % (m, where)])
    fig3 = K.three_d(tetra_items(rows), title='the rows on the tetrahedron of the four columns', axes=('', '', ''))
    fig3['zoom'] = ZOOM
    tab = K.table(['row', 'columns', 'on the tetrahedron'],
                  [[r, ' '.join(map(str, cols(mk))) or '-',
                    {0: 'nothing', 1: 'a ball at vertex', 2: 'the edge', 3: 'the face', 4: 'everything'}[len(cols(mk))]
                    + ('' if len(cols(mk)) in (0, 4) else ' ' + '–'.join(map(str, cols(mk))))]
                   for r, mk in enumerate(rows)])
    return K.result(verdict + head, [fig2, fig3], tab)


def random_tetra():
    return json.dumps({'m': str(random.randint(4, 9)), 'seed': str(random.randint(0, 9999)), 'cells': ''})


if __name__ == '__main__':
    for a in ({'m': '6'}, {'m': '5', 'cells': 'E1'}, {'m': '9', 'seed': '2'},
              {'m': '6', 'cells': '0,1,4,5,8,11,13,14,17,19,22,23'}):
        r = json.loads(run_tetra(json.dumps(a)))
        print(a, '->', r.get('error') or r['text'][:700])
