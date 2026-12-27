"""The Lean files of the finite step with the reductions and the checks.

usage: finstep_lean.py      writes QED_OUT/FinStep:
  Red, Slopes, Lev, Pairs   the reductions of the masters, of their derivatives, of the labels in
                            the certificates, and of the 19 pairs and the counterterms
  Check0, ..., Check18      the finite checks for the derivatives of the masters, five in a file
  CheckV                    the finite check for the vertex

Large polynomials are packed in numbers (`polyOfNat`). The bounds W, D, J, K, E of a check are
computed here in the same way as in Lean.
"""
import math, pickle, re
import paths
from finstep_data import FOLDER, MULTIPLICITY, pack
from finstep_exact import LEAN
from finstep_series import load

OUT = paths.OUT / 'FinStep'
OUT.mkdir(parents=True, exist_ok=True)
MODULE = 'QED.FourLoop.SetThree.Num.FinStep'
HEAD = '''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
END = f'end {MODULE}\n\nend\n'


# ---------------------------------------------------------------- the text of Lean files

def wrap(s, indent='  '):
    o, cur = [], ''
    for w in s.split(' '):
        if cur and len(cur) + 1 + len(w) > 98:
            o.append(cur)
            cur = indent + w
        else:
            cur = cur + ' ' + w if cur else w
    return '\n'.join(o + [cur])


numbers = lambda l: '[' + ', '.join(map(str, l)) + ']'
define = lambda name, type, value, indent='  ': wrap(f'def {name} : {type} := {value}', indent) + '\n'
row_text = lambda r: '⟨%d, %s, %s⟩' % (r.con, numbers(r.exp), numbers(packed(r.num.get(i)) for i in range(max(r.num, default=-1) + 1)))
entry_text = lambda x: '⟨%s, %d, %s⟩' % (packed(x[2]), x[0], numbers(x[1])) if x else '.o'


def start(imports, title, text, more=''):
    return HEAD + ''.join(f'public import {i}\n' for i in imports) + f'''
/-!
# {title}

{text}
-/

@[expose] public section
{more}
namespace {MODULE}

'''


def write(name, text):
    (OUT / f'{name}.lean').write_text(text)
    print(name, len(text), flush=True)


# ---------------------------------------------------------------- packed polynomials and their bounds

def width(p):
    """the number of bits for a coefficient and the number of coefficients of a row; None for zero"""
    if not p or not any(map(any, p)):
        return None
    return max(abs(c) for r in p for c in r).bit_length() + 1, max(i + 1 for r in p for i, c in enumerate(r) if c)


def packed(p):
    if not width(p):
        return '0'
    b, n = width(p)
    assert b < 256 and n < 256 and len(p) < 256
    c = [x for r in p for x in (list(r) + [0] * n)[:n]]
    return hex(b | n << 8 | len(p) << 16 | sum(x + (1 << b >> 1) << b * i for i, x in enumerate(c)) << 24)


def bound(p):
    """the bound of the values and the length which Lean finds for a packed polynomial"""
    if not width(p):
        return 0, 0
    b, n = width(p)
    return len(p) * (1 << (b - 1 + n)) + (1 << 31), n


NORM = [sum(abs(c) << i for r in p for i, c in enumerate(r)) for p in LEAN]
LENGTH = [max(map(len, p)) for p in LEAN]
get = lambda e, i: e[i] if i < len(e) else 0


def lift(u, n, K, E, con, *exps):
    """the bound u and the length n after the change to the denominator K * product of LEAN^E"""
    u *= K // con
    for i, y in enumerate(E):
        y -= sum(get(e, i) for e in exps)
        u, n = u * NORM[i] ** y, n + LENGTH[i] * y
    return u, n


def bounds(terms, k, poles):
    """W, D, J, K, E for the sum of the products (con, exp, polynomial) * reduction, below e^k"""
    K = math.lcm(*(c * r.con for (c, _, _), r in terms))
    E = [max(get(e, i) + get(r.exp, i) for (_, e, _), r in terms) for i in range(max(max(len(e), len(r.exp)) for (_, e, _), r in terms))]
    size, D = [0] * len(poles), 0
    for (c, e, p), r in terms:
        u, n = lift(*bound(p), K, E, c * r.con, e, r.exp)
        for m, q in r.num.items():
            v, l = bound(q)
            if v:
                size[m] += u * v
                D = max(D, n + l)
    return (2 * max(size)).bit_length(), D + 1, max(poles) + k + get(E, 0), K, E


# ---------------------------------------------------------------- the files

def certificate_labels():
    """the masters (sector, powers) in the certificates of the rows and of the pairs, read from the Lean files"""
    cells = lambda t, end: {tuple(map(int, n.split(','))) for n in re.findall(r'\(\[([-\d, ]+)\], ' + end, t.split('def masters', 1)[1].split('\n\n')[0])}
    o = set()
    for f in paths.SRC.glob('Rows[AC][01]/G*/L[0-9]*.lean'):
        t = f.read_text()
        k = int(re.search(r'packLab\s+(\d+)\s+\[', t)[1])
        o |= {(k, n) for n in cells(t, 'coeff')}
    for m, k in re.findall(r'rightComb (Cut\w+)\.box Cut\w+\.q 1 (\d+)', (paths.SRC / 'AssemblyData.lean').read_text()):
        o |= {(int(k), n) for n in cells(''.join(f.read_text() for f in sorted(paths.SRC.glob(m + '/*.lean'))), '')}
    return sorted(o)


def label_table(d, orders):
    """{label: (order, class)} for the masters in the certificates"""
    tags = {3 * 'abcdghij'.index(t[0]) + int(t[1]): t for t in d['pairs']}
    number = {(t, n): d['number'][c] for c, v in d['classes'].items() for t, l in v.items() for n in l}
    return {pack(k, n): (orders[m], m) for k, n in certificate_labels() for m in [number[tags[k], n]]}


def main():
    d = load()
    red, slopes, orders, classes, pairs = pickle.loads((FOLDER / 'rows.pkl').read_bytes())
    plan = pickle.loads((FOLDER / 'plan.pkl').read_bytes())
    poles, basic = [d['pole'][m] for m in d['columns']], ['QED.FourLoop.SetThree.Num.FiniteStepPacked']
    nu = lambda a: pickle.loads((FOLDER / 'nu' / f'{a}.pkl').read_bytes())

    t = start(basic, 'The masters of the closed system by 87 independent integrals', '''\
Generated file. `cols` are the labels of 87 integrals, `ords` the orders of their poles. `red b` is the
reduction of the master `b` of the closed system to these integrals: the coefficients are polynomials
in `t = d - 4` and `T`, up to the order `prec b` in `t`, with a common denominator. The numerators are
packed numbers (`polyOfNat`).''')
    t += '/-- The labels of the independent integrals. -/\n' + define('cols', 'List ℕ', numbers(d['label'].values()))
    t += '\n/-- The orders of their poles. -/\n' + define('ords', 'List ℕ', numbers(poles))
    single = [r[0][2][0] == 'row' for r in d['masters']]
    t += '\n/-- The orders of the remainders. -/\n' + define('prec', 'List ℕ', numbers(plan['need'][b] if single[b] else 9 for b in range(91)))
    for b, r in enumerate(red):
        t += f'\n/-- The reduction of the master {b}. -/\n' + define(f'red{b}', 'PRow', row_text(r))
    t += '\n/-- **The reductions of the masters.** -/\n' + define('red', 'List PRow', numbers(f'red{b}' for b in range(91)))
    write('Red', t + '\n' + END)

    t = start(basic, 'The derivatives of the masters by 87 independent integrals', '''\
Generated file. `slope a` is the reduction of the derivative of the master `a` to the integrals `cols`,
in the same form as the reductions `red`, up to the order `depth a + 1` in `d - 4`.''')
    for a, r in enumerate(slopes):
        t += f'/-- The derivative of the master {a}. -/\n' + define(f'slope{a}', 'PRow', row_text(r)) + '\n'
    t += '/-- **The derivatives of the masters.** -/\n' + define('slope', 'List PRow', numbers(f'slope{b}' for b in range(91)))
    write('Slopes', t + '\n' + END)

    lev = label_table(d, orders)
    t = start(basic, 'The masters of the certificates by 87 independent integrals', '''\
Generated file. `lev` contains, for each label that occurs as a master in a certificate of a row or of a
pair, the label, an order `w` and its reduction to the integrals `cols`, up to the order `w` in `d - 4`.''')
    for m in sorted({m for _, m in lev.values()}):
        kind = 'one of the integrals' if m in d['columns'] else 'a product of integrals' if m in d['products'] else 'reduced by a row'
        t += f'/-- The reduction of the class {m} of labels ({kind}). -/\n' + define(f'cls{m}', 'PRow', row_text(classes[m])) + '\n'
    t += '/-- **The labels, the orders and the reductions.** -/\n'
    t += define('lev', 'List (ℕ × ℕ × PRow)', numbers(f'({x}, {w}, cls{m})' for x, (w, m) in sorted(lev.items())))
    write('Lev', t + '\n' + END)

    t = start(basic, 'The bare densities and the counterterms by 87 independent integrals', '''\
Generated file. `pairA0`, ... are the reductions of the bare densities of the 19 pairs to the integrals
`cols` up to the order 1 in `d - 4`; `ctRow` is the reduction of the counterterms.''')
    for u, r in pairs.items():
        t += '/-- The counterterms. -/\n' if u == 'ct' else f'/-- The bare density `{u}`. -/\n'
        t += define('ctRow' if u == 'ct' else 'pair' + u.upper(), 'PRow', row_text(r)) + '\n'
    write('Pairs', t + END)

    def check(name, head, k, entries, last):
        W, D, J, K, E = bounds([(x, red[b]) for l in entries for b, x in enumerate(l) if x] + last, k, poles)
        return wrap(f'theorem {name} : {head[0]} {W} {D} {J} {K} {numbers(E)} {head[1]} = true := by', '    ') + '\n  decide +kernel\n\n'

    for i in range(19):
        part = range(5 * i, min(5 * i + 5, 91))
        t = start([MODULE + '.Basic'], f'The finite checks for the derivatives of the masters {part[0]} to {part[-1]}', '''\
Generated file. `high a`: the higher orders of the multipliers of the masters in the derivative of the
master `a`, from the order `depth a + 1` in `d - 4` on. `check a`: the finite check for the reductions
`red` and `slope a`.''')
        for a in part:
            k, high = d['depth'][a] + 1, nu(a)
            t += f'/-- The higher orders of the multipliers for the master {a}. -/\n'
            t += define(f'high{a}', 'List PEnt', numbers(map(entry_text, high))) + f'\n/-- **The finite check for the master {a}.** -/\n'
            t += check(f'check{a}', ('stepOk', f'{k} slope{a} (System.dNat.getD {a} []) high{a}'), k,
                       [d['matrix'][a], high], [((1, [], [[-1]]), slopes[a])])
        write(f'Check{i}', t + END)

    t = start([MODULE + '.Vertex'], 'The finite check of the vertex', '''\
Generated file. `highV`: the higher orders of the multipliers of the masters. `checkV`: the finite
check for the reductions `red`, `pairRed` and `ctRow`.''')
    t += '/-- The higher orders of the multipliers for the vertex. -/\n' + define('highV', 'List PEnt', numbers(map(entry_text, nu('V'))))
    t += '\n/-- **The finite check for the vertex.** -/\n'
    t += check('checkV', ('sumOk', '1 vertexRows vertexEnts highV'), 1, [d['vertex'], nu('V')],
               [((1, [], [[-MULTIPLICITY[u]]]), pairs[u]) for u in d['pairs']] + [((1, [], [[-1]]), pairs['ct'])])
    write('CheckV', t + END)


if __name__ == '__main__':
    main()
