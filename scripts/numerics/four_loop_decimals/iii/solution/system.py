"""The closed system F' = (A + e B1 + e^2 B2) F, e = d - 4: writes System/Key.lean, Data.lean, DataB*, DataC*, DataD*, DataV.

usage: system.py

F = C b: 50 functions F by 91 masters b; b' = D b. The matrices C (numbers cNat) and D (dNat) and the numerators of B (bNat) are read
from the Lean files of the repository. Then the script tests exactly over Q(T) that C' + C D = B C + R with R of positive order in e
and that the row 0 is the vertex, computes the denominators, the orders of the poles and the row of the vertex, and writes the files.
So it is a second, independent test of the identity and the writer of the format, NOT the origin of C and D: see the README.
"""
import re, sys, textwrap
from math import lcm
from flint import fmpq, fmpq_poly
from place import OUT, SRC as SOURCE, unpack
PT = (0, 1, 2, 4, 16)
LIN = [fmpq_poly([-z, 1]) for z in PT]
SRC = SOURCE / 'System'
# the masters that are values of one label: sign, name, family, powers; b85, b45, b81, b72, b66 are replaced by g83, g44, g75, g69, g59
LABELS = '''
-b1:a0:000120220, -b2:a1:001220200, -b3:a0:100020220, -b4:a0:200010220, +b7:a0:100020230, -b11:a0:000121120, -b12:a1:010120120,
-b13:a1:011120200, -b14:a0:100110220, -b15:a0:101120200, -b16:a1:111020200, -b17:a0:111020200, -b18:c0:210011020,
-b19:a0:211010200, +b20:a1:011120300, +b21:a0:100110230, +b23:a1:111020300, +b24:a0:111030200, +b25:a1:121020200,
+b27:c0:210011030, -b28:a0:100111120, -b29:a0:101110210, -b30:a1:101110210, -b31:a0:111020110, -b32:a0:111110200,
-b33:a1:111110200, -b34:a0:211010110, +b35:a1:010121120, +b36:a0:100111130, +b37:a0:100111220, +b38:a0:100112120,
+b39:a0:101110310, +b40:a0:111020210, +b41:a0:111110300, +b42:a0:111120200, +b43:a0:111210200, -b44:a1:111110110,
-b46:c0:011102110, -b47:c0:011111200, -b48:c0:011112100, -b49:c0:110011120, -b50:c0:110011210, -b51:c0:110021110,
-b52:c0:110111020, -b53:c0:111011200, -b54:c0:111012100, -b55:c0:111021100, -b56:c0:111102010, +b57:c0:011102210,
+b58:c0:011103110, -b59:c0:111101110, -b60:c0:111111100, +b61:c0:111101210, +b62:c0:111102110, +b63:c0:111111200,
+b64:c0:111112100, +b65:c0:111121100, +b67:c0:111211100, +b68:c0:211111100, +b69:c0:111111110, -b70:c0:111111210,
-b71:c0:111112110, -b73:c1:010111120, -b74:c1:010112110, -b75:c1:110111020, -b76:c1:111011200, -b77:c1:111012100,
-b78:c1:111102010, -b79:c1:121011100, -b80:c1:121101010, +b82:c1:111012200, +b83:c1:111111110, -b84:c1:111111210,
-b86:c0:211101210, -g44:a1:121110110, -g59:c0:211101110, +g69:c0:211111110, -g75:c1:120111020, +g83:c1:121111110
'''


SPEC = ['1', 'Lg', 'Bt', 'w.1', 'w.Lg', 's.1', 's.Lg', 'w.Bt', 's.Bt']
LAB = {}
for x in LABELS.replace(',', ' ').split():
    m, fam, nn = x[1:].split(':')
    LAB[m] = (fam, tuple(map(int, nn)), -1 if x[0] == '-' else 1)
MS = SPEC + ['V', 'M8', 'S212'] + list(LAB)
m_ = len(MS)
tau = 2


# ---- the data of the repository
def field(name):
    t = (SRC / 'Data.lean').read_text()
    return eval(re.search(rf'^  {name} := (.*?)(?=^  \S+ := )', t, re.M | re.S)[1])


def packed(files, name, ty):
    t = ''.join(p.read_text() for p in SRC.glob(files))
    return {int(i): x for i, x in re.findall(rf'def {name}Nat(\d+) : List {ty} := (\[.*?\])\n\n', t, re.S)}


def matrix(files, name):
    d = packed(files, name, 'ℕ')
    return [[unpack(int(x, 0)) for x in re.findall(r'0x[0-9a-f]+|\b0\b', d[i])] for i in range(len(d))]


n = field('n')
qk, qe, BK, BE = field('qk'), field('qe'), field('bk'), field('be')
U, BM = [r + [[]] * (m_ - len(r)) for r in matrix('DataC*.lean', 'c')], [r + [[]] * (n - len(r)) for r in matrix('DataB*.lean', 'b')]
dent = {}
for i, t in packed('DataD*.lean', 'd', 'PEnt').items():
    for j, x in enumerate(re.findall(r'⟨(0x[0-9a-f]+),\s+(\d+),\s+\[([\d,\s]*)\]⟩|(\.o)(?![a-z])', t)):
        if x[0]:
            dent[MS[i], MS[j]] = (unpack(int(x[0], 0)), int(x[1]), [int(y) for y in x[2].split(',')][1:])
assert len(U) == len(BM) == n == 50 and m_ == 91


# ---- the exact test
def check():
    """C' + C D - B C has only positive powers of e; C has the common denominator qk prod F^qe and the powers e^(-tau) and higher"""
    p1 = lambda c: fmpq_poly(c)
    F = lambda e: __import__('math').prod([LIN[i] ** e[i] for i in range(5)], start=fmpq_poly([1]))
    dc, dd = [max(max(x[2][i] for x in dent.values()), 0) for i in range(5)], [max(e[i] for e in BE) for i in range(5)]
    com = [max(a, b, 1) for a, b in zip(dc, dd)]                     # denominator of D, B and of the derivative
    q, L1 = F(qe), fmpq_poly([1])
    for i in range(5):
        L1 = L1 * LIN[i]
    dl = sum((qe[i] * divmod(L1, LIN[i])[0] for i in range(5)), fmpq_poly([0]))     # q' / q = dl / L1
    c = [{a: [p1(x) for x in U[i][a]] for a in range(m_) if U[i][a]} for i in range(n)]
    up = lambda e: F([x - y for x, y in zip(com, e)])
    D = {}
    for (a, b), (x, k, e) in dent.items():
        D.setdefault(MS.index(a), []).append((MS.index(b), [p1(y) * up(e) / k for y in x]))
    G = F(com)
    left = divmod(G, L1)[0]
    for i in range(n):
        o = {}

        def add(b, k, x):
            if k <= tau and x:
                o[b, k] = o.get((b, k), fmpq_poly([0])) + x
        for a, x in c[i].items():
            for k, y in enumerate(x):
                add(a, k, (y.derivative() * L1 - y * dl) * left)
                for b, z in D.get(a, ()):
                    for l, w in enumerate(z):
                        add(b, k + l, y * w)
        for j in range(n):
            for l, w in enumerate(BM[i][j]):
                w = p1(w) * up(BE[i]) / BK[i]
                for a, x in c[j].items() if w else ():
                    for k, y in enumerate(x):
                        add(a, k + l, -w * y)
        assert not any(o.values()), i
    print("C' + C D = B C + R exactly, R has only positive powers of e;", sum(map(len, c)), 'entries of C,', len(dent), 'of D')


check()


# ---- the derived numbers
def reduced(xs, k, e):
    """the polynomials xs / (k prod F^e): the least common denominator, and the numerators for it"""
    e, xs = list(e), [[fmpq_poly(r) for r in x] for x in xs]
    for i, z in enumerate(PT):
        while e[i] and all(r(fmpq(z)) == 0 for x in xs for r in x):
            xs, e[i] = [[divmod(r, LIN[i])[0] for r in x] for x in xs], e[i] - 1
    g = lcm(1, *[int((fmpq(c) / k).q) for x in xs for r in x for c in r.coeffs()])
    return g, e, [[[int((c * g / k).p) for c in r.coeffs()] for r in x] for x in xs]


dep = {m: max([tau - k for r in U for k, x in enumerate(r[a]) if x] + [0]) for a, m in enumerate(MS)}
dk, de = lcm(*[x[1] for x in dent.values()]), [max(x[2][i] for x in dent.values()) for i in range(5)]
rk, re_, rm = reduced(U[0], qk, qe)
q = fmpq_poly([qk])
for i in range(5):
    q = q * LIN[i] ** qe[i]
ql = [int(c.p) for c in q.coeffs()]
FAR = {4: 54, 5: -48, 7: 1}


# ---- Lean: the packed numbers as lists
def cb(m):
    doc, nm, i, body = m.groups(); body = body.strip()[1:-1]; pat = r'polyOfNat\s+(0x[0-9a-f]+)|(\[\])'
    assert not re.sub(pat + r'|[,\s]', '', body); t = [a or '0' for a, _ in re.findall(pat, body)]; lines = []; cur = ''
    for k, x in enumerate(t):
        x += ',' if k < len(t) - 1 else ']'
        if len(x) > 95: lines += ([cur] if cur else []) + ['  ' + x]; cur = ''
        elif len(cur) + 1 + len(x) > 98: lines.append(cur); cur = '  ' + x
        else: cur = cur + ' ' + x if cur else '  ' + x
    b = '[\n' + '\n'.join(lines + ([cur] if cur else [])) if t else '[]'
    return f'/-- {doc}, packed. -/\ndef {nm}Nat{i} : List ℕ := {b}\n\n/-- {doc}. -/\ndef {nm}Row{i} : List (List (List ℤ)) := {nm}Nat{i}.map polyOfNat\n'
def d(m):
    doc, i, body = m.groups(); body = body.strip()[1:-1]; pat = r'⟨polyOfNat\s+(0x[0-9a-f]+),\s+(\d+),\s+(\[[\d,\s]*\])⟩|(\.o)(?![a-z])'
    assert not re.sub(pat + r'|[,\s]', '', body)
    t = ', '.join(o or f"⟨{a}, {b}, {' '.join(c.split())}⟩" for a, b, c, o in re.findall(pat, body))
    b = textwrap.fill(f'def dNat{i} : List PEnt := [{t}]', 98, subsequent_indent='  ', break_long_words=False, break_on_hyphens=False)
    return f'/-- {doc}, packed. -/\n{b}\n\n/-- {doc}. -/\ndef dRow{i} : List Ent := dNat{i}.map PEnt.ent\n'


def write(name, text):
    if name[:5] == 'DataD':
        text = re.sub(r'/-- ([^\n]*?)\. -/\ndef dRow(\d+) : List Ent := (.*?\])\n(?=\n)', d, text, flags=re.S).replace('Num.PackedPoly\n', 'Num.PackedLoad\n')
    elif name[:5] in ('DataB', 'DataC'):
        text = re.sub(r'/-- ([^\n]*?)\. -/\ndef ([cb])Row(\d+) : List \(List \(List ℤ\)\) := (\[.*?\]|\[\])\n(?=\n)', cb, text, flags=re.S)
    elif name == 'DataV':
        text = re.sub(r'/-- The (vertex, row 0)\. -/\ndef (vertex)Row(0) : List \(List \(List ℤ\)\) := (\[.*?\])\n(?=\n)', cb, text, flags=re.S)
        text = text.replace('vertex, row 0, packed', 'The packed numerators of the vertex').replace('Nat0', 'Nat').replace('/-- vertex, row', '/-- The vertex, row')
    (OUT / 'System').mkdir(parents=True, exist_ok=True)
    (OUT / 'System' / (name + '.lean')).write_text(text)


HEAD = '''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
%s
-/

@[expose] public section

%s
namespace QED.FourLoop.SetThree.Num.System

'''
END = '\n\nend QED.FourLoop.SetThree.Num.System\n\nend\n'
def wr(t, ind='  '):
    return '\n'.join(textwrap.wrap(t, 96, initial_indent='', subsequent_indent=ind, break_long_words=False, break_on_hyphens=False))
L = lambda x: '[' + ', '.join(map(L, x)) + ']' if isinstance(x, (list, tuple)) else str(x)
TY = {0: 'ℤ', 1: 'List ℤ', 2: 'List (List ℤ)', 3: 'List (List (List ℤ))', 4: 'List (List (List (List ℤ)))'}
# labels
sec = lambda fam: 3 * 'abcdghij'.index(fam[0]) + int(fam[1])
pk = lambda k, n: k * 16 ** 9 + sum((x + 6) << 4 * i for i, x in enumerate(tuple(n) + (0,) * (9 - len(n))))
lab = lambda k, n: f'{pk(k, n)}'
P2 = {'u': (0, 0, 3, 0, 3), 'o': (1, 1, 0, 1, 0), 's': (0, 0, 2, 2, 1)}; P1 = {'one': (0, 3), 'l': (3, 0), 'b': (1, 2)}
S25 = {x + y: pk(25, (P1[x][0],) + P2[y][:2] + (P1[x][1],) + P2[y][2:]) for x in P1 for y in P2}
e = '(d - 4)'; rho = '(1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))'; rd = '(1 + 2 * (d - 4))'
R_ = lambda c, p, f='': f'-({f}{rho}) / ({c} * {rd}' + (f' * {e} ^ {p})' if p > 1 else f' * {e})' if p else ')')
# 1/(R0 e^2) = -rho / (16 (1 + 2 e)), w.X = X (S0/R0 - 4 tt)/e^2, s.X = X (-S3/e + (S0/R0 - 4 tt)/(2 e^3))
SPK = {'Lg': [(f'2 * T / {e}', 'lu'), (f'-2 / {e}', 'oneu')],
  'w.1': [(R_(8, 0), 'oneo'), (f'-8 / {e} ^ 2', 'oneu')],
  'w.Lg': [(R_(32, 1, 'T * '), 'lo'), (f'{rho} / (32 * {rd} * {e})', 'oneo'), (f'-2 * T / {e} ^ 3', 'lu'), (f'2 / {e} ^ 3', 'oneu')],
  'w.Bt': [(R_(32, 0), 'bo'), (f'-2 / {e} ^ 2', 'bu')],
  's.1': [(f'-2 / {e}', 'ones'), (R_(16, 1), 'oneo'), (f'-4 / {e} ^ 3', 'oneu')],
  's.Lg': [(f'-T / (2 * {e} ^ 2)', 'ls'), (f'1 / (2 * {e} ^ 2)', 'ones'), (R_(64, 2, 'T * '), 'lo'), (f'{rho} / (64 * {rd} * {e} ^ 2)', 'oneo'), (f'-T / {e} ^ 4', 'lu'), (f'1 / {e} ^ 4', 'oneu')],
  's.Bt': [(f'-1 / (2 * {e})', 'bs'), (R_(64, 1), 'bo'), (f'-1 / {e} ^ 3', 'bu')]}
ORD7 = ['Lg', 'w.1', 'w.Lg', 'w.Bt', 's.1', 's.Lg', 's.Bt']
DOC7 = {'Lg': '`L = (T J(3,0) - J(0,3)) / (2 (d - 4))`, with the tadpole of a line of squared mass `T`.', 'w.1': '`w = (S₀ / R₀ - 1) / (d - 4) ^ 2`.', 'w.Lg': 'The product of `w` and `L`.', 'w.Bt': 'The product of `w` and `J(1,2) / 2`.', 's.1': '`s = -S₃ / (d - 4) + w / (2 (d - 4))`.', 's.Lg': 'The product of `s` and `L`.', 's.Bt': 'The product of `s` and `J(1,2) / 2`.'}
nb = lambda c: c.replace('(d - 4)', '(d~-~4)').replace(' * (d~-~4)', '~*~(d~-~4)')
lam = lambda c: f'fun {"d" if "d" in c.replace("and", "") else "_"} {"T" if "T" in c else "_"} => {c}'
o = HEAD % ('public import QED.FourLoop.SetThree.Num.Statement', '''# The closed system of group III: the masters

There are 91 masters. Most of them are values of single labels of `prob`, up to a sign or a power
of `2`. Seven are combinations of labels of the sector 25 whose poles at `d = 4` cancel (`special`).

A label of the sector 25 is a one-loop integral with a massive photon and an electron times a
two-loop integral with massless photons. In the one-loop part, `J(a,b)` has the photon to the power
`a` and the electron to the power `b`. In the two-loop part, `S₀` is the integral with two photons
and one electron, `S₃` the one with the three electrons to the powers 2, 2, 1, and the product of
two tadpoles of the electron takes the place of the constant. `R₀` is the rational function
`-16 (1 + 2 t) / (t ^ 2 (1 + t) (4 + 3 t) (2 + 3 t))` of `t = d - 4`.''', '')
o += 'noncomputable section\n\n/-- **The masters that are no single labels.** -/\ndef special : Fin 7 → Comb := ![\n'
o += ',\n'.join(f'  -- {DOC7[m]}\n  [' + ',\n    '.join(wr(nb(f'({lam(c)}, {S25[l]})'), '      ').replace('~', ' ') for c, l in SPK[m]) + ']' for m in ORD7) + ']\n\n'
one = {'1': (8, S25['oneu']), 'Bt': (2, S25['bu']), 'V': (-2, pk(26, (0, 2, 0, 3, 0, 2, 1))), 'S212': (-2, pk(26, (0, 2, 1, 3, 0, 2, 0))), 'M8': (-2, pk(26, (0, 1, 0, 3, 1, 2, 1)))}
for m, (fam, nn, sg) in LAB.items(): one[m] = (sg, pk(sec(fam), nn))
o += '/-- **The masters**, in the order of the matrices. -/\ndef keyList : List Comb := [\n  ' + ',\n  '.join(f'special {ORD7.index(m)}' if m in ORD7 else f'[(fun _ _ => {one[m][0]}, {one[m][1]})]' for m in MS) + ']\n\n'
o += f'''/-- The master with the number `a`. -/
def key (a : Fin {m_}) : Comb := keyList.getD a []

theorem length_keyList : keyList.length = {m_} := rfl

end'''
write('Key', o + END)
# matrices
def chunk(name, rows, ty, doc, files, imp):
    """rows as definitions name_i in files of at most 1300 lines; returns the modules"""
    blocks = [f'/-- {doc}, row {i}. -/\n' + wr(f'def {name}{i} : {ty} := {r}') for i, r in enumerate(rows)]
    out = [[]]; ln = 0
    for b in blocks:
        c = b.count('\n') + 2
        if out[-1] and (ln + c > 1300 or sum(map(len, out[-1])) + len(b) > 150000): out.append([]); ln = 0
        out[-1].append(b); ln += c
    mods = []
    for i, b in enumerate(out):
        fn = files + (str(i) if len(out) > 1 else ''); mods.append(fn)
        write(fn, HEAD % (imp, f'# The closed system of group III: {doc.lower()}' + (f', part {i + 1}' if len(out) > 1 else '') + '\n\nThe polynomials are lists, read by `polyOfNat`: the outer list belongs to `d - 4`, the inner lists\nto `T`.', 'open QED.FourLoop.QuenchedLoop.Num.Red (Ent)\n' if 'Ent' in ty else '') + '\n\n'.join(b) + END)
    return mods
def pn(p):
    """the number of a list of lists for polyOfNat; [] for zero"""
    k = len(p); ln = max((len(r) for r in p), default=0)
    if not any(c for r in p for c in r): return None
    w = max(2, 1 + max(abs(c).bit_length() for r in p for c in r)); x = 0; b = 1 << (w - 1); i = 0; assert w < 256
    for r in p:
        for c in list(r) + [0] * (ln - len(r)): x |= (c + b) << (w * i); i += 1
    x = x << 24 | k << 16 | ln << 8 | w
    y = x >> 24; assert [[(y >> (w * (ln * a + j)) & ((1 << w) - 1)) - b for j in range(ln)] for a in range(k)] == [list(r) + [0] * (ln - len(r)) for r in p]
    return hex(x)
def T0(l, z):
    while l and l[-1] == z: l = l[:-1]
    return l
prow = lambda r: '[' + ', '.join(T0([('[]' if pn(p) is None else f'polyOfNat {pn(p)}') for p in r], '[]')) + ']'
entl = lambda x: '.o' if x is None else f'⟨polyOfNat {pn(x[0])}, {x[1]}, {L([0] + x[2])}⟩'
def trim(l):
    while l and l[-1] == '.o': l = l[:-1]
    return '[' + ', '.join(l) + ']'
IMP = 'public import QED.FourLoop.SetThree.Num.LimitSys\npublic import QED.FourLoop.SetThree.Num.PackedPoly'
M = chunk('cRow', [prow(r) for r in U], TY[3], 'The coefficients of the functions', 'DataC', IMP)
M += chunk('dRow', [trim([entl(dent.get((a, b))) for b in MS]) for a in MS], 'List Ent', 'The derivatives of the masters', 'DataD', IMP)
M += chunk('bRow', [prow(r) for r in BM], TY[3], 'The matrix of the system', 'DataB', IMP)
M += chunk('vertexRow', [prow(r) for r in [rm]], TY[3], 'The vertex', 'DataV', IMP)
unit = lambda j: [[[1]] if i == j else [] for i in range(n)]
fl = [FAR.get(i, 0) for i in range(8)]
lst = lambda nme, k: '[' + ', '.join(f'{nme}{i}' for i in range(k)) + ']'
rows = lambda x: L(x)
body = f'''/-- **The closed system.** There are {n} functions of {m_} masters. The function `0` is the vertex.
Three start rows are the functions `1`, `3` and `6`: each of them is a rational multiple of one
master without a massive photon. The row at infinity says that `F₇ + 54 F₄ - 48 F₅` tends to zero. -/
noncomputable def data : SysData where
  m := {m_}
  n := {n}
  J := 3
  key := key
  order _ := 0
  depth a := depths.getD a 0
  i₀ := 0
  bad := {{1, 2, 4, 6, 16}}
  sing := {{1, 4, 16}}
  F := Final.fac
  dk := {dk}
  κ := 0
  de := {L(de)}
  dm := {{D}}
  τ := {tau}
  qk := {qk}
  qe := {L(qe)}
  q := {L([ql])}
  U := {{U}}
  bk := {L(BK)}
  be := {L(BE)}
  bm := {{B}}
  ak := Final.ak
  ae := Final.ae
  am := Final.am
  rk := {rk}
  re := {L(re_)}
  rm := vertexRow0
  lk := [1, 1, 1]
  le := [[], [], []]
  lm := [[[], [[1]]], [[], [], [], [[1]]], [[], [], [], [], [], [], [[1]]]]
  qm := [cRow1, cRow3, cRow6]
  fm := {L(fl)}'''
for t, v in (('D', lst('dRow', m_)), ('U', lst('cRow', n)), ('B', lst('bRow', n))): body = body.replace('{%s}' % t, v)
body = '\n'.join(l if len(l) <= 100 else textwrap.fill(l, 98, subsequent_indent='    ', break_long_words=False, break_on_hyphens=False) for l in body.split('\n'))
dp = '/-- The orders of the poles of the coefficients. -/\n' + wr(f'def depths : List ℕ := {L([dep[a] for a in MS])}')
imp = 'public import QED.FourLoop.SetThree.Num.FinalA\npublic import QED.FourLoop.SetThree.Num.System.Key\n' + '\n'.join(f'public import QED.FourLoop.SetThree.Num.System.{x}' for x in M)
write('Data', HEAD % (imp, '# The closed system of group III: the data\n\nThe masters are listed in `keyList`. All masters are finite at `d = 4`.', '') + dp + '\n\n' + body + END)
