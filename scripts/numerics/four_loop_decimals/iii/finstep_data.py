"""The exact data of the finite step of group III, collected in one file.

usage: finstep_data.py      writes QED_WORK/finstep/data.pkl

The finite step compares three things: the vertex with the row `V` of the closed system, and the
derivative of each of the 91 masters in T with its row of the matrix `D`. This script collects
  the 19 pairs                          QED_WORK/sol/TAG.sol          (solve_pair.py)
  the reductions of single labels       QED_WORK/sol/TAG_GROUP/*.pkl  (rows.py)
  the closed system, the products, the counterterms, the special masters: from the Lean files.
Labels of different sectors which have the same value get the same number (`canon`).

Conventions: e = d - 4. A polynomial is a list of (power of T, power of e, integer). A label is
(sector, powers of the nine lines).
"""
import collections, functools, itertools, math, pickle, re
import paths

TAGS = 'a0 a1 d0 d1 i0 i1 c0 c1 b0 b1 b2 g0 g2 h0 h1 j0 j1 j2 d2'.split()
MULTIPLICITY = dict(a0=2, a1=1, b0=2, b1=2, b2=2, c0=2, c1=1, d0=2, d1=2, d2=2, g0=2, g2=1, h0=1,
                    h1=2, i0=1, i1=2, j0=1, j1=1, j2=1)
ROWS = {0: 'a0', 1: 'a1', 6: 'c0', 7: 'c1'}      # the sectors with reductions of single labels
CUT = {7: 9}                                     # they are used modulo e^9 in sector 7, else e^10
FOLDER = paths.WORK / 'finstep'
FOLDER.mkdir(parents=True, exist_ok=True)

sector = lambda tag: 3 * 'abcdghij'.index(tag[0]) + int(tag[1])
powers = lambda x: tuple((x >> 4 * i & 15) - 6 for i in range(9))
unpack = lambda x: (x >> 36, powers(x))
pack = lambda k, n: (k << 36) + sum((x + 6) << 4 * i for i, x in enumerate(n))
sign = lambda n: -1 if sum(n) % 2 else 1
massive = lambda k: 1 if k in (1, 7, 26) else 0  # the massive line of the sectors that are used
poly = lambda p: [(int(m[0]), int(m[1]), int(c)) for m, c in p.items()]


# ---------------------------------------------------------------- the Lean files

@functools.lru_cache(None)
def lean(name):
    return (paths.SRC / name).read_text()


def body(name, what):
    """the text of a definition"""
    t = re.split(rf'\bdef {what}\b', lean(name), maxsplit=1)[1]
    return ' '.join(re.split(r':=(?=\s)', t, maxsplit=1)[1].split('\n\n')[0].split())


def times(p, q):
    o = collections.defaultdict(int)
    for a, b, c in p:
        for x, y, z in q:
            o[a + x, b + y] += c * z
    return [(a, b, c) for (a, b), c in sorted(o.items()) if c]


def from_d(p):
    """from (power of d, power of T, integer)"""
    o = collections.defaultdict(int)
    for a, b, c in p:
        for j in range(a + 1):
            o[b, j] += c * math.comb(a, j) * 4 ** (a - j)
    return [(a, b, c) for (a, b), c in sorted(o.items()) if c]


FACTORS = {'fc': lambda c: [(0, 0, c)], 'fd': lambda k: [(1, 0, 1), (0, 0, -k)],
           'f3': lambda k: [(1, 0, 3), (0, 0, -k)], 'ft': lambda k: [(0, 1, 1), (0, 0, -k)],
           'fm': [(1, 1, 1), (1, 0, -2), (0, 1, -4), (0, 0, 6)]}


def value(name, what, **names):
    """a list of numbers, or of factors `fc c`, `fd k`, ..., or of named polynomials"""
    t = re.sub(r'\b(f[cdt3]) \(?(-?\d+)\)?', r'\1(\2)', body(name, what))
    return eval(t, dict(FACTORS), names)


def denominator(name, what):
    return functools.reduce(times, map(from_d, value(name, what)), [(0, 0, 1)])


def digits(x):
    """`polyOfNat`: the outer list belongs to e, the inner lists to T"""
    w, n, k = x & 255, x >> 8 & 255, x >> 16 & 255
    x >>= 24
    c = [(x >> w * i & (1 << w) - 1) - (1 << w >> 1) for i in range(k * n)]
    return [c[n * i:n * i + n] for i in range(k)]


class Poly(list):
    """for the formulas of the special masters"""
    def of(x): return x if isinstance(x, Poly) else Poly([(0, 0, x)] if x else [])
    def __add__(s, o): return Poly(times(list(s) + list(Poly.of(o)), [(0, 0, 1)]))
    def __mul__(s, o): return Poly(times(s, Poly.of(o)))
    def __neg__(s): return s * -1
    def __pow__(s, n): return functools.reduce(Poly.__mul__, [s] * n)
    __radd__, __rmul__ = __add__, __mul__


def fraction(text):
    """a formula A / B in d and T"""
    t, depth, cut = text.replace('(d - 4)', 'e').replace('(d - 4)', 'e').replace('^', '**'), 0, None
    for i, c in enumerate(t):
        depth += (c == '(') - (c == ')')
        cut = i if c == '/' and not depth else cut
    names = dict(e=Poly([(0, 1, 1)]), T=Poly([(1, 0, 1)]))
    return [list(Poly.of(eval(x, {}, names))) for x in ((t[:cut], t[cut + 1:]) if cut else (t, '1'))]


# ---------------------------------------------------------------- equal labels

@functools.lru_cache(None)
def lines():
    t = body('Sectors.lean', 'prob').replace('⟨', '(').replace('⟩', ')')
    return [s[2] for s in eval(t)[3]]


def determinant(M):
    if not M:
        return {(): 1}
    r = collections.defaultdict(int)
    for j in range(len(M)):
        if M[0][j]:
            minor = determinant([[x for i, x in enumerate(l) if i != j] for l in M[1:]])
            for a, c in M[0][j].items():
                for b, e in minor.items():
                    r[tuple(sorted(a + b))] += (-1) ** j * c * e
    return {a: c for a, c in r.items() if c}


@functools.lru_cache(None)
def canon(l):
    """The graph polynomials of a label with powers >= 0, with the masses and the powers of the lines:
    the smallest form under a change of the names of the lines. Equal forms: equal values."""
    k, n = l
    if min(n) < 0:
        return l
    V, I = lines()[k], [i for i in range(9) if n[i]]
    M = [[{(h,): V[i][2][a] * V[i][2][b] for h, i in enumerate(I) if V[i][2][a] * V[i][2][b]}
          for b in range(4)] for a in range(4)]
    U, W = determinant([r[:3] for r in M[:3]]), determinant(M)
    t = [(n[i], V[i][0], V[i][1]) for i in I]
    o = sorted(range(len(I)), key=lambda i: t[i])
    groups = [list(g) for _, g in itertools.groupby(range(len(I)), key=lambda j: t[o[j]])]
    best = None
    for ps in itertools.product(*map(itertools.permutations, groups)):
        inv = {o[j]: i for i, j in enumerate(j for g in ps for j in g)}
        named = lambda Q: tuple(sorted((tuple(sorted(inv[x] for x in a)), c) for a, c in Q.items()))
        x = (tuple(t[i] for i in o), named(U), named(W))
        best = x if best is None or x < best else best
    return best


# ---------------------------------------------------------------- the solutions

@functools.lru_cache(None)
def pair(tag):
    """the denominator and {powers of a master: coefficient}, modulo e^9"""
    d = pickle.loads((paths.SOL / f'{tag}.sol').read_bytes())
    at = range(d['nT'], d['nT'] + d['nM'])
    return poly(d['q']), {powers(d['meta'][i][1] & (1 << 36) - 1): poly(d['Y'][i]) for i in at}


@functools.lru_cache(None)
def solutions():
    """{label: file} for the reductions of single labels"""
    o = {}
    for k, tag in ROWS.items():
        for f in sorted(paths.SOL.glob(f'{tag}_G*/*.pkl')):
            o.setdefault((k, tuple(map(int, re.findall(r'-?\d', f.stem)))), f)
    return o


def main():
    # the classes of equal labels, in the order of the pairs, then the 14 labels of the products
    classes = {}
    for tag in TAGS:
        for n in pair(tag)[1]:
            classes.setdefault(canon((sector(tag), n)), {}).setdefault(tag, []).append(n)
    cells = lambda what, file: {unpack(x): from_d(p) for x, p in value(file, what)}
    prods = {canon((int(k), tuple(map(int, n)))):
             (denominator('ProductRows.lean', f'prD{k}_{n}'), cells(f'prR{k}_{n}', 'ProductRows.lean'))
             for k, n in re.findall(r'polyComb 1 prD(\d+)_(\d+)', body('ProductRows.lean', 'productRows'))}
    total = lean('CtRed/Total.lean')
    names = {x: from_d(value('CtRed/Total.lean', x)) for x in re.findall(r'def (p2[56]_\d+)', total)}
    ct = {unpack(x): p for x, p in value('CtRed/Total.lean', 'rTot', **names)}
    last = sorted(set(ct) | {l for _, y in prods.values() for l in y})
    number = {c: i for i, c in enumerate([*classes, *last])}
    assert len(last) == 14 and all(c in classes for c in prods)

    # A master of one sector can be reduced in another sector: a link. This leaves independent columns.
    direct = {k: {canon((k, n)) for n in pair(tag)[1]} for k, tag in ROWS.items()}
    found, link = {}, {}
    for l in solutions():
        c = canon(l)
        if min(l[1]) >= 0 and c in classes and c not in prods and c not in direct[l[0]]:
            found.setdefault((c, l[0]), l)
    a, b = map(int, re.search(r'ofLabel (\d+) \[\(fun _ _ => 1, (\d+)\)\]', body('AssemblyData.lean', 'rowI0')).groups())
    found[canon(unpack(a)), 0] = unpack(b)
    for c in classes:
        l = next((found[c, k] for k in ROWS if (c, k) in found), None)
        if l:
            link[c] = l

    rows = {}

    def row(l):
        """the reduction of a label, for the numbers of the classes"""
        if l not in rows:
            d, m, cut = pickle.loads(solutions()[l].read_bytes()), {}, CUT.get(l[0], 10)
            assert tuple(d['label']) == l[1] and d['N'] >= cut
            short = lambda p, s=1: [(a, b, s * c) for a, b, c in poly(p) if b < cut]
            for n, y in d['M'].items():
                m.setdefault(number[canon((l[0], n))], []).extend(short(y[0], sign(l[1]) * sign(n)))
            rows[l] = (short(d['q']), m)
        return ('row', l)

    def ref(l):
        """a label: a class, or a row"""
        c = canon(l)
        if l in number:
            return ('class', number[l])
        if c in classes and (c in prods or c in link or c in direct[l[0]]):
            return ('class', number[c])
        return ('row', l) if l in rows else row(l)

    # the derivatives of the masters in T raise the massive line; for the products they are exact
    glue = lambda a, b: (a[0], b[0], b[1], a[1], b[2], b[3], b[4], 0, 0)
    text = body('AssemblyData.lean', 'raisedRows')
    for x, q, y, n in re.findall(r'ofLabel (\d+) \(polyComb 1 (\w+) \(keys 25 \(prodLabs pat25 (\w+) \[\(fc 1, (\[.*?\])\)\]', text):
        rows[unpack(int(x))] = (denominator('CtRed/OneLoop.lean', q),
                                {number[25, glue(a, eval(n))]: from_d(p) for p, a in value('CtRed/Rows.lean', y)})
    for x, q, r in re.findall(r'ofLabel (\d+) \(polyComb 1 (dS\w+) (rS\w+)\)', text):
        rows[unpack(int(x))] = (denominator('CtRed/Slopes.lean', q),
                                {number[l]: p for l, p in cells(r, 'CtRed/Slopes.lean').items()})
    exact = set(rows)

    # the masters of the closed system and their derivatives: lists of (numerator, denominator, label)
    special = []
    for t in re.split(r'\], \[', body('AssemblyKeys.lean', 'specialSlope').split(':= ')[-1]):
        special.append([(fraction(f), int(x), fraction(g), int(n), int(y)) for f, x, g, n, y in
                        re.findall(r'\(\(fun d \w => (.*?), (\d+)\), fun [d_] _ => (.*?), (\d), (\d+)\)', t)])
    masters, slopes, table = [], [], []
    for c, x, j in re.findall(r'\.inl \((-?\d+), (\d+)\)|\.inr (\d+)', body('AssemblyKeys.lean', 'keyTab')):
        one = lambda c: [[(0, 0, c)], [(0, 0, 1)]]
        if j:
            masters.append([(*f, ref(unpack(x))) for f, x, *_ in special[int(j)]])
            slopes.append([(*g, ref(unpack(x))) for _, x, g, *_ in special[int(j)] if g[0]] +
                          [(times(f[0], [(0, 0, -n)]), f[1], ref(unpack(y))) for f, _, _, n, y in special[int(j)] if n])
            table.append(None)
        else:
            c, (k, n) = int(c), unpack(int(x))
            m = n[massive(k)]
            masters.append([(*one(c), ref((k, n)))])
            slopes.append([(*one(-m * c), ref(unpack(int(x) + 16 ** massive(k))))] if m else [])
            table.append(int(x))
    links = {number[c]: row(l)[1] for c, l in link.items()}
    assert len(masters) == 91 and len(special) == 7

    entry = lambda x, c, e: (int(c), eval(e), digits(int(x, 0))) if x and int(x, 0) else None
    matrix = [[entry(x, c, e) for x, c, e in
               re.findall(r'⟨(\w+), (\d+), (\[.*?\])⟩|\.o\b', body(f'System/DataD{f}.lean', f'dNat{a}'))]
              for a in range(91) for f in range(3) if re.search(rf'def dNat{a}\b', lean(f'System/DataD{f}.lean'))]
    c, e = re.search(r'⟨x, (\d+), (\[.*?\])⟩', body('FinStep/Vertex.lean', 'vertexEnts')).groups()
    vertex = [entry(x, c, e) for x in body('System/DataV.lean', 'vertexNat').strip('[ ]').split(', ')]
    depth = value('System/Data.lean', 'depths')
    assert len(matrix) == len(depth) == 91

    kept = sorted({c for s in direct.values() for c in s} - set(prods) - set(link), key=str)
    poles = dict(value('AssemblyOrders.lean', 'poleList'))
    data = dict(
        classes=classes, number=number, last=[number[l] for l in last],
        columns=[number[c] for c in kept] + [number[l] for l in last],
        poles=poles, rows=rows, exact=exact, links=links,
        products={number[c]: (q, {number[l]: p for l, p in y.items()}) for c, (q, y) in prods.items()},
        pairs={t: (pair(t)[0], collect((number[canon((sector(t), n))], y, sign(n) * MULTIPLICITY[t]) for n, y in pair(t)[1].items())) for t in TAGS},
        ct=(denominator('CtRed/Total.lean', 'qTot'), {number[l]: p for l, p in ct.items()}),
        masters=masters, slopes=slopes, table=table, depth=depth, matrix=matrix, vertex=vertex)
    (FOLDER / 'data.pkl').write_bytes(pickle.dumps(data))
    print('classes', len(number), 'rows', len(rows), 'links', len(links), 'products', len(prods), 'columns', len(kept) + 14)


def collect(terms):
    o = {}
    for m, y, s in terms:
        o.setdefault(m, []).extend((a, b, s * c) for a, b, c in y)
    return o


if __name__ == '__main__':
    main()
