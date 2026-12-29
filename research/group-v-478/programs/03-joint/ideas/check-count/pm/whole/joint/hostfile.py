#!/usr/bin/env python3
"""hostfile.py : the Lean files of one host of the joint sum: small tables, tables of the groups, notes of the sources, program, rows of the target,
last theorem. The kernel tests everything that is written here; the asserts only give an earlier and clearer message.
write(h, H, runs, cfg) -> report.  h: host, H: words, groups and small factors as from blocks.hosts(); runs: names and registers of the runs;
cfg: out (folder), ns (namespace), C (name of the list of terms), mod (function short name -> module name), imports, m, lim, rows (stored rows or None)."""
import sys, re, math, collections, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
J = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/joint/'); A3 = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/link/p2/pm/host/')
sys.path[:0] = [J, A3 + 'joint', A3 + 'h0']
import hostgen as hg
import hostgen2
import readrun as rr
from blocks import ftext, word as wtext, val
POS = hg.pos; ONE6 = 0x66666666666666; MOD = 1 << 217
field = lambda k: [k >> p & 31 for p in POS]
key = lambda f: sum(x << p for x, p in zip(f, POS))
digits = lambda y: [y >> 4 * i & 15 for i in range(14)]
label = lambda d: sum(x << 4 * i for i, x in enumerate(d))
def strip(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
# ---------------------------------------------------------------- polynomials in d - 4 and lists of labels
def pmul(a, b):
    o = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, x in enumerate(a):
        for j, y in enumerate(b): o[i + j] += x * y
    return o
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def norm(L):
    D = {}
    for y, p in L: D[y] = padd(D[y], p) if y in D else list(p)
    return [(y, D[y]) for y in sorted(D) if any(D[y])]
def mul(A, B):
    o = []
    for a, p in A:
        for b, q in B:
            assert all(0 <= x + y - 6 < 16 for x, y in zip(digits(a), digits(b))); o.append((a + b - ONE6, pmul(p, q)))
    return o
def prod(Ls):
    return [(ONE6, [1])] if not Ls else mul(Ls[0], prod(Ls[1:]))
# ---------------------------------------------------------------- runs
class Reader:
    """registers of the runs in a file, by the name of the run"""
    def __init__(s): s.text = {}; s.found = {}
    def file(s, fn):
        if fn not in s.text: s.text[fn] = open(fn).read()
        return s.text[fn]
    def last(s, fn, run):
        """(name of the last register, b, D, lanes)"""
        if (fn, run) not in s.found:
            t = s.file(fn); i = t.index('trace_text %s r"' % run); e = t.index('"', t.index('r"', t.index('"', i + len('trace_text %s r"' % run)) + 1) + 2) + 1
            tmp = t[i:e]; R = registers(tmp); b, D, bl, L = R[-1]; assert bl == [(0, len(L))], (run, bl)
            s.found[fn, run] = (len(R) - 1, b, D, L)
        return s.found[fn, run]
    def ls(s, fn, run):
        t = s.file(fn); m = re.search(r'def %s\.par_0 : Par where.*?ls := \[([\d, ]*)\]' % re.escape(run), t, re.S); return [int(x) for x in m[1].split(',') if x.strip()]
def registers(text):
    """readrun.registers for a text instead of a file"""
    import tempfile, os
    with tempfile.NamedTemporaryFile('w', suffix='.lean', dir=(__import__('os').getenv('QED_WORK') or __import__('os').getcwd()), delete=False) as f: f.write(text)
    try: return rr.registers(f.name)
    finally: os.unlink(f.name)
PH = '0123'
def lineword(w):
    """a word of factors.txt as a term: 0*1o -> [.photon 0, .external, .photon 1, .unit]"""
    return [('.photon ' + c) if c in PH else {'*': '.external', 'o': '.unit'}[c] for c in w]
def linenos(w, num):
    op = set(); o = []
    for c in w[:-1]:
        if c in PH: op ^= {int(c)}
        o.append(num[tuple(sorted(op))])
    return o
def numtable(k, src=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/packed-runs/QED/FourLoop/GroupV/TraceLabels/HostData.lean')):
    t = open(src).read(); t = t[t.index('namespace Host%d\n' % k):t.index('end Host%d\n' % k)]; t = t[t.index('def num'):]; T = {}
    for m in re.finditer(r'\(\[((?:\(\d+, -?\d+\)(?:, )?)+)\], (\d+)\)', t[:t.index('.lookup')]):
        v = [tuple(map(int, x)) for x in re.findall(r'\((\d+), (-?\d+)\)', m[1])]; assert v[0] == (0, 1) and all(s == 1 for _, s in v); T[tuple(i - 1 for i, _ in v[1:])] = int(m[2])
    return T
def exponents(w, num, ls):
    b = [0] * 14
    for c in {int(c) for c in w if c in PH}: b[c] += 1
    for x in linenos(w, num) + ls: b[x] += 1
    return b
def as_list(L, M):
    """the list of labels of a register with the exponents M, in the order of the lanes"""
    return [(label([m + 6 - f for m, f in zip(M, field(k))]), strip(hg.digits(v))) for k, v in L]
# ---------------------------------------------------------------- a register divided by a number
def emit(F, n0):
    """the text of the file F, whose registers from n0 on stand in the text (the end of hostgen.write)"""
    o = []; ds = []
    def nx(*a):
        for x in a:
            while x > 31: o.append((x & 31) + 32); x >>= 5
            o.append(x)
    ms = lambda l: (nx(len(l)), [nx(*z) for z in l]); cs = F.pack() if F.items else []; ds = [hg.tg.six(c[2]) for c in cs]; nx(len(cs), *[z for c in cs for z in c[:2]]); own = F.regs[n0:]; nx(len(own))
    for rec, b, D, hd in own:
        (n, w0, p, vs, ks, of), x = F.dense(rec); nx(b, D, n, w0, p); ms(vs); ms(ks); nx(of); nx(0, 0, n); ds.append(hg.tg.six(x))
    nx(len(F.parts))
    for st, ops, en in F.parts:
        mm = max([x[6] for x in ops] + [len(F.regs[i][0]) for i in st]); nx(1 << max(1, (mm - 1).bit_length())); nx(len(st), *st); nx(len(ops))
        for _, g, b, d, R1, terms, _, it, R in ops:
            nx(1, g, b, d, R1, len(terms))
            for p, q, ins, i in terms: nx(p, q, i, 4, *ins[1:5])
            assert not it and len(R) == 1 and R[0][0] < 1 << 40; nx(1); nx(0); c, mu, sz = R[0]; nx(0, c, mu, sz[0]); nx(len(sz) - 1, *sz[1:])
        nx(len(en)); [nx(*z) for z in en]
    return ''.join(chr(x + 48) for x in o), ' '.join(ds)
def divisor(L):
    """the largest power of two in all numbers of the register"""
    g = math.gcd(*[z for _, v in L for z in hg.digits(v)]); return g & -g
def divide(b, D, L, c):
    """(program text, long numbers, claim and lanes of the register divided by c): the stored register times c is the register"""
    L1 = [(k, hg.ev([z // c for z in hg.digits(v)]) % MOD) for k, v in L]; b1, _ = hg.claim(L1); assert all((z[1] * c - y[1]) % MOD == 0 for z, y in zip(L1, L)) and c << b1 <= 1 << b, (c, b1, b)
    F = hg.tg.File(); n = len(L); F.regs = [(L, b, D, None), (L1, b1, D, [(0, n)])]
    F.parts = [([1], [F.step(0, b, D, [(c, 0, ('mon', 0, 0, 0, 0), 0)], n, None, 0, [(0, 0, [n])])], [(0, 0)])]
    p, l = emit(F, 1); return p, l, (b1, D, L1)
# ---------------------------------------------------------------- text
HEAD = '''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
OPEN = '''open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point
'''
def wrap(items, ind='  ', width=98):
    o = []; l = ''
    for i, x in enumerate(items):
        x += ', ' if i < len(items) - 1 else ''
        if l and len(ind) + len(l) + len(x.rstrip()) > width: o.append(ind + l.rstrip()); l = ''
        l += x
    return '\n'.join(o + ([ind + l] if l else []))
def deflist(name, A):
    """the command for a list of labels; the reader is ListText.lean"""
    o = []; l = ''
    for y, p in A:
        w = '%d:%s' % (y, ','.join(map(str, p))); assert p
        if l and len(l) + len(w) + 1 > 98: o.append(l); l = ''
        l += (' ' if l else '') + w
    return 'label_list %s "\n%s"\n' % (name, '\n'.join(o + [l]))
NUMS = lambda l: '[' + ', '.join(map(str, l)) + ']'
def narrow(s, width=100):
    """break code lines at spaces, not inside of r"..." or label_list "..."; some words stay together"""
    o = []; text = False
    for l in s.split('\n'):
        n = l.count('"')
        if text or n or len(l) <= width:
            o.append(l); text ^= n % 2 == 1; continue
        k = len(l) - len(l.lstrip()); ws = re.sub(r'\((\d+) : ([ℕℤ])\)', '(\\1\0:\0\\2)', l.strip().replace('decide +kernel', 'decide\0+kernel').replace(' := ', '\0:= ')).split(' '); cur = ' ' * k + ws[0]
        for w in ws[1:]:
            if len(cur) + 1 + len(w) > width: o.append(cur); cur = ' ' * (k + 4) + w
            else: cur += ' ' + w
        o.append(cur)
    return '\n'.join(x.replace('\0', ' ') for x in o)
def write(h, H, runs, cfg):
    m = cfg['m']; r = 16 * m; t0 = time.time(); num = numtable(h); mask = f'(hostPhotons {h}) (hostDots {h})'; mod = cfg['mod']; out = cfg['out']; rep = {}
    ns = cfg['ns']; end = f'\nend {ns}\n'
    compact = cfg.get('compact') and not H['groups']; bodies = []
    def save(short, imports, doc, body, noncomp=True, opens=OPEN, pre='', keep=True):
        nonlocal compact
        if compact and keep: bodies.append((imports, body)); return 0
        s = HEAD + ''.join('public import %s\n' % x for x in dict.fromkeys(imports)) + pre + f'\n/-!\n{doc}\n-/\n\n@[expose] public section\n\n' + ('set_option linter.style.longLine false\n\n' if 'r"' in body else '') + f'{opens}\nnamespace {ns}\n' + ('noncomputable section\n' if noncomp else '') + body + ('end\n' if noncomp else '') + end
        s = narrow(s); open(out + cfg['file'](short), 'w').write(s); return len(s)
    # the small factors
    small = []; text = ''; used = set()
    for y, x in H['sm']:
        fn, names, ws, mods = runs.factor(h, y, x); used |= set(mods); q = val(x); As = []; lines = []
        for i, w in enumerate(ws):
            j, b, D, L = runs.reader.last(fn, names[i]); M = exponents(w, num, runs.reader.ls(fn, names[i])); A = as_list(L, M); As.append(A)
            assert A == [(a, p) for a, p in A if any(p)]
            nm = f'small{y}_{i}'
            text += f'\n/-- The line `{w}` of `{ftext(x)}` as a list. -/\n{deflist(nm, A)}'
            lines.append(f'(table_of_register (n := {len(L)}) ({runs.value(h, y, i)} d) (M := {NUMS(M)}) (A := {nm})\n    (by decide +kernel) (B := {b}) (D := {D}) (by decide) (by decide) (by decide +kernel))')
        S = norm([e for A in As for e in A])
        text += f'\n/-- The factor `{ftext(x)}` as a list with rising labels. -/\n{deflist('small%d' % y, S)}'; al = '[' + ', '.join(f'small{y}_{i}' for i in range(len(ws))) + ']'
        text += f'''/-- **The value of the list** of `{ftext(x)}`. -/
theorem small{y}_value (d : ℝ) : HasValue d small{y} {q} (factorLabels {mask} d ({ftext(x)})) :=
  small_of_lines (vs := {'[' + ', '.join(runs.line(h, y, i) for i in range(len(ws))) + ']'}) (by decide +kernel) (As := {al})
    (.cons {(' <| .cons' + chr(10) + '    ').join(lines)} .nil) (by decide +kernel)
'''
        small.append((x, q, S))
    if small:
        text += '\n/-- The small factors of the host with their lists. -/\nnoncomputable def small : List SmallFactor := [\n  ' + ',\n  '.join(f'⟨{ftext(x)}, {val(x)}, small{y}⟩' for y, x in H['sm']) + ']\n'
        text += f'/-- The lists have their values. -/\ntheorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds {mask} d :=\n  ' + ' <|\n  '.join(f'holds_cons (small{y}_value d)' for y, _ in H['sm']) + ' <|\n  holds_nil\n'
    else: text += f'\n/-- The host has words only, no product. -/\nnoncomputable def small : List SmallFactor := []\ntheorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds {mask} d := holds_nil\n'
    rep['Small'] = save('Small', sorted(used) + [cfg['theory'], cfg['text']], f'# The small factors on the host {h}\n\nThe last registers of their runs as lists of labels, with the values of the lists. Written by a program.', text, pre='public meta import %s\n' % cfg['text'])
    # the sources
    regs = []; srcs = []; names = []; at = {}; notes = ''; chain = []; srctext = []; used = set(); okc = []; longs = ''; divs = []
    cut = lambda x: '\n'.join(x[i:i + 4000] for i in range(0, len(x), 4000)); phs = lambda w: NUMS(sorted({int(c) for c in w if c in PH}))
    def reg(name, b, D, L):
        if name not in at: at[name] = len(regs); regs.append((L, b, D)); names.append(name)
        return at[name]
    for c0, x, idx in H['words']:
        w = runs.word(h, c0, x); used |= set(w['mods']); fn = w['file']; j, b, D, L = runs.reader.last(fn, w['run']); M = exponents(w['line'], num, runs.reader.ls(fn, w['run']))
        s = key([9 - e for e in M]); assert min(9 - e for e in M) >= 0; f = Fr(r) / w['q']; n = w['run'][3:]; ln = f"{w['full']}.r_{j}"; lv = w['term']
        if f.denominator > 1:                                   # divide the register, as for a line below
            c = f.denominator; pt, lt, (b1, D, L1) = divide(b, D, L, c); qv = w['q'] / c; f = f * c; nn = f'word{n}'; divs.append(len(L))
            longs += f'''
/-! ### The word with the run `{w['run']}` -/
host_run {nn} ({b} {D} {ln})
  r"{cut(pt)}"
  r"{cut(lt)}"
/-- The value of the register of this word, divided by {c}. -/
theorem {nn}.value (d : ℝ) : (monomial (baseExponents {phs(w['line'])} (lineNos Host{h}.num {w['lname']} ++ {w['full']}.par_0.ls)) :
    HostLabels) * labelValue d {nn}.r_1 = (({qv} : ℚ) : ℝ) • termLabels {mask} d ({wtext(c0, x)}) :=
  scaled_value (T := {nn}.table) (i := 0) (j := 1) (N := {1 << len(L).bit_length()}) (c := {c}) ({lv} d) (by decide +kernel) {nn}.tested
    (by decide +kernel) (by decide) (by norm_num)
'''
            b, L, ln, lv = b1, L1, f'{nn}.r_1', f'{nn}.value'
        assert f.denominator == 1, (w['run'], f); k = reg(ln, b, D, L)
        notes += f'''
/-- The shift and the factor of the word with the run `{w['run']}`. -/
def note{n} : List (ℕ × List ℤ) := [({s}, [{f}])]
/-- What this source stands for. -/
theorem source{n} (d : ℝ) : factorOf d note{n} * labelValue d {ln} = ((16 * ({m} : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels {mask} d ({wtext(c0, x)})) :=
  word_source ({lv} d) (by decide +kernel) (c := {f}) (by norm_num)
'''
        srcs.append((k, [(s, [int(f)])])); srctext.append(f'({k}, note{n}) ::'); chain.append(f'says_word (source{n} d)'); okc.append('ok_word')
    prods = 0
    for g in H['groups']:
        y, x, q = g['row'], g['x'], g['q']; fn, rn, ws, mods = runs.factor(h, y, x); used |= set(mods); T = []
        for _, _, o, js, _ in g['ts']:
            P = prod([small[j][2] for j in js]); prods += len(P); T += [(a, [o * z for z in p]) for a, p in P]
        T = norm(T)                                            # the test of the kernel ignores zeros at the end of a polynomial
        notes += f'''
/-- The small products of the group with the long factor `{ftext(x)}`. -/
{deflist('table%d' % y, T)}/-- The test of the group. -/
theorem group{y}_ok : group{y}.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table{y}_value (d : ℝ) : HasValue d table{y} group{y}.q (group{y}.rest {mask} d small) :=
  Group.merged_value (small_holds d) group{y}_ok (by decide +kernel)
'''
        ct = math.gcd(*[z for _, p in T for z in p]); raw = Fr(r) / (Fr(q) * val(x))
        ls = []
        for i, w in enumerate(ws):
            j, b, D, L = runs.reader.last(fn, rn[i]); M = exponents(w, num, runs.reader.ls(fn, rn[i])); N = []; full = runs.full(h, y, i); ln = f'{full}.r_{j}'; lv = runs.value(h, y, i); ratio = raw
            if (raw * ct).denominator > 1:                      # the note would not be integral: divide the register
                c = divisor(L); assert (raw * ct * c).denominator == 1, f'group {y}: m = {m} is too small'
                pt, lt, (b1, D, L1) = divide(b, D, L, c); qv = Fr(val(x), c); ratio = raw * c; nn = f'long{y}_{i}'; divs.append(len(L))
                longs += f'''
/-! ### The line `{w}` of `{ftext(x)}` -/
host_run {nn} ({b} {D} {ln})
  r"{cut(pt)}"
  r"{cut(lt)}"
/-- The value of the register of this line, divided by {c}. -/
theorem {nn}.value (d : ℝ) : (monomial (baseExponents {phs(w)} ({runs.nos(h, y, i)})) : HostLabels) *
    labelValue d {nn}.r_1 = (({qv} : ℚ) : ℝ) • lineLabels {mask} d ({ftext(x)}) {runs.line(h, y, i)} :=
  scaled_value (T := {nn}.table) (i := 0) (j := 1) (N := {1 << len(L).bit_length()}) (c := {c}) ({lv} d) (by decide +kernel) {nn}.tested
    (by decide +kernel) (by decide) (by norm_num)
'''
                b, L, ln, lv = b1, L1, f'{nn}.r_1', f'{nn}.value'
            o, a = ratio.numerator, ratio.denominator          # note = ratio * table;  a * r = o * q * q'
            for e, p in T:
                p = [Fr(z) * ratio for z in strip(p)]
                if any(z.denominator != 1 for z in p): raise AssertionError(f'group {y}: the note is not integral, m = {m} is too small')
                f = [15 - u - v for u, v in zip(digits(e), M)]; assert min(f) >= 0, (y, i, f); N.append((key(f), [int(z) for z in p]))
            k = reg(ln, b, D, L); srcs.append((k, N)); ls.append((k, f'note{y}_{i}'))
            notes += f'''
/-- The shifts and factors of the line `{w}`. -/
{deflist('note%d_%d' % (y, i), N)}/-- What this source stands for. -/
theorem source{y}_{i} (d : ℝ) : factorOf d note{y}_{i} * labelValue d {ln} = ((16 * ({m} : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group{y}.rest {mask} d small *
      lineLabels {mask} d group{y}.x {runs.line(h, y, i)})) :=
  line_source_list (table{y}_value d) ({lv} d) (M := {NUMS(M)}) (by decide +kernel)
    (o := {o}) (a := {a}) (by decide) (by decide +kernel) (by norm_num [group{y}])
'''
        srctext.append('([' + ', '.join(f'({k}, {n})' for k, n in ls) + '] ++'); okc.append(f'ok_group group{y}_ok')
        chain.append(f'says_group (gs\' := [{", ".join(f"({k}, {n})" for k, n in ls)}]) (vs := [{", ".join(runs.line(h, y, i) for i in range(len(ws)))}])\n    (by decide +kernel) (' + ' <| '.join(f'.cons (source{y}_{i} d)' for i in range(len(ws))) + ' <| .nil)')
    if divs:
        rep['Long'] = save('Long', sorted(set(runs.mods_of) | used) + [cfg['theory'], cfg['reader']], f'# Lines of long factors on the host {h}, divided by a common divisor\n\n`long..`: the register of a line divided by the common divisor of its numbers, with one step that multiplies\nit again; `long...value`: what the divided register stands for. Written by a program.', longs, noncomp=False, opens=OPEN + 'open QED.FourLoop.LineTrace (lineNos)\n', pre='public meta import %s\n' % cfg['reader'])
        used.add(mod('Long')); rep['divided'] = [len(divs), sum(divs)]
    rep['Notes'] = save('Notes', sorted(used) + [mod('Small'), mod('Blocks')], f'# The sources of the host {h}\n\n`note..`: the shifts and factors of each source; `source..`: what the source stands for; `table..`: the small\nproducts of the terms with the same long factor. Written by a program.', notes, opens=OPEN, pre='public meta import %s\n' % cfg['text'])
    # the sum of the sources, exactly, and the rows
    S = collections.defaultdict(lambda: [0] * 8)
    for k, N in srcs:
        for key_, v in regs[k][0]:
            p = hg.digits(v)
            for s, c in N:
                t = S[key_ + s]
                for i, z in enumerate(c):
                    if z:
                        for j, u in enumerate(p):
                            if u: t[i + j] += z * u
    tot = {k: p for k, p in S.items() if any(p)}; rows = []
    for k, p in tot.items():
        assert not any(z % m for z in p) and p[7] == 0, (k, p); f = field(k); assert max(f) <= 15; c = [z // m for z in p[:7]]; assert max(map(abs, c)) < 1 << 23, 'coefficient too large for a row'
        rows.append((label([15 - z for z in f]) + (h << 56), c))
    rows.sort(); Z = zeros(h)
    seq = [packrow(y, c, mark(y, Z)) for y, c in rows]
    if cfg.get('rows') is not None: assert cfg['rows'] == seq, 'the stored rows are not the sum of the registers'
    rep.update(sources=len(srcs), registers=len(regs), rows=len(seq), marked=sum(1 for x in seq if x >> 64 & 255), products=prods, coefficient=max(max(map(abs, c)) for _, c in rows).bit_length())
    if cfg.get('target', True): rep['Target'] = target(out + cfg['file']('Target'), h, seq, cfg)
    # the program
    p, l, rp = hg.write(regs, srcs, seq, m, cfg['lim']); rep.update(rp); nt = len(seq); ch = (nt + 31) // 32; u = max(1, (nt - 1).bit_length())
    while 32 * ch > 1 << u: u += 1
    es = '.nil'
    for i in range(u): es = '.cons %d (%s)' % (i, es) if es != '.nil' else '.cons %d .nil' % i
    cl = ' '.join('(%d %d %s)' % (b, D, n) for n, (_, b, D) in zip(names, regs))
    used = sorted({z for z in runs.mods_of})
    rep['Program'] = save('Program', used + ([mod('Long')] if divs else []) + [cfg['reader'], mod('Target')], f'# The sum over the host {h}: the program\n\nA program for `PackedReader`: it adds the sources and subtracts the stored target. Written by a program.', f'''/-- The places of the rows. -/
abbrev places : NL := {es}
/-- The stored target of the host as a register. -/
noncomputable abbrev target : Blk := rowBlk {u} {nt} places targetChunks{h}
/-- The register at the end is empty. -/
abbrev nothing : Blk := .nil

host_run sum {cl} (23 6 target) (0 0 nothing)
  r"{cut(p)}"
  r"{cut(l)}"
''', noncomp=False, keep=False, opens='open QED.FourLoop.GroupV QED.FourLoop.LineTrace.PackedTest QED.FourLoop.LineTrace.PackedTest.Text\n', pre='public meta import %s\n' % cfg['reader'])
    n = len(regs); par = sum(1 for x in srctext if x.startswith('('+'['))
    sumdoc = f'# The sum over the host {h}\n\n`sum_termLabels`: **the terms on the host {h} add up to the stored target**. Written by a program.'; sumbody = f'''
/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  {(chr(10)+"  ").join(srctext)} []{')' * par}
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range {n}).all fun j => okReg {1 << max(len(L) for L, _, _ in regs).bit_length()} (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows {u} {nt} places targetChunks{h} = true := by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost ({n} :: List.range {n}) sum.parts {n + 1}
    (sources ++ [({n}, [(0, [-(({m} : ℕ) : ℤ)])])]) = true := by decide +kernel
/-- The blocks pass their tests. -/
theorem blocks_ok : blocks.all (Block.ok small) = true :=
  {(' <|' + chr(10) + '  ').join(okc)} <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * ({m} : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values {mask} d small)) :=
  {(' <|' + chr(10) + '  ').join(chain)} <| says_nil
/-- **The terms on the host {h} add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    (({cfg['C']}.filter fun κ => κ.1 = {h}).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels {cfg['B']}.coefficientsOf (fun _ => [1]) {h} d :=
  host_sum_blocks (B := {cfg['B']}) registers_ok (by norm_num) (t := {n}) rfl rows_ok (e := {n + 1}) rfl
    sum.tested (m := {m}) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
'''
    if compact:
        skip = {mod(x) for x in ('Small', 'Blocks', 'Notes', 'Long')} | {cfg['text']}; imps = [x for im, _ in bodies for x in im if x not in skip] + [mod('Program')] + cfg['blockimports'] + [cfg['targetmod']]; compact = False
        rep['Sum'] = save('Sum', imps, sumdoc.replace('`sum_termLabels`', '`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;\n`sum_termLabels`'), cfg['blocks'] + ''.join(b for _, b in bodies) + sumbody)
    else: rep['Sum'] = save('Sum', [mod('Program'), mod('Notes'), cfg['targetmod']], sumdoc, sumbody)
    rep['s'] = round(time.time() - t0, 1); return rep
# ---------------------------------------------------------------- rows of the target
def zeros(k, src=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/packed-test/QED/FourLoop/GroupV/Hosts.lean')):
    t = open(src).read(); m = re.search(r'def zeros%d : List \(ℕ × ℕ\) := \[(.*?)\]' % k, t, re.S); return [tuple(map(int, x)) for x in re.findall(r'\((\d+), (\d+)\)', m[1])]
def mark(y, Z):
    """1 plus the place of the first zero sector that holds all lines with a positive exponent, or 0"""
    s = sum(1 << i for i in range(11) if (y >> 4 * i & 15) > 6)
    return next((i + 1 for i, (z, _) in enumerate(Z) if s & ~z == 0), 0)
def packrow(y, c, z):
    c = list(c) + [0] * (7 - len(c)); assert len(c) == 7 and max(map(abs, c)) < 1 << 23
    return y | z << 64 | sum((x + (1 << 23)) << (72 + 24 * i) for i, x in enumerate(c))
def six(x):
    o = []
    while x: o.append(chr((x & 63) + 48)); x >>= 6
    return ''.join(o)
def target(fn, h, seq, cfg):
    ch = [sum(x << 256 * i for i, x in enumerate(seq[j:j + 32])) for j in range(0, len(seq), 32)]
    s = HEAD + f'''public import QED.FourLoop.GroupV.TargetRows
public import QED.FourLoop.GroupV.TargetText
public meta import QED.FourLoop.GroupV.TargetText

/-!
# The target of {cfg['what']} on the host {h}

The numbers of {len(seq)} labels with their coefficients. The numbers of the text are written in base 64,
the lowest digit first (`QED.FourLoop.GroupV.TargetText`). Each contains 32 rows; `TargetRows`
explains the parts of a row. The coefficients are sixteen times those in the sum of the terms. The
kernel tests that the labels increase, that they belong to the host, and that each marked label
belongs to a zero sector.
-/

@[expose] public section

set_option linter.style.longLine false

open QED.FourLoop.GroupV

namespace {cfg['tns']}

target_rows targetChunks{h} r"
{chr(10).join(map(six, ch))}"

/-- **The rows are a block of the host {h}.** -/
theorem targetBlock{h} : TargetRows.Block {h} targetChunks{h} where
  sorted := by decide +kernel
  ok := by decide +kernel

end {cfg['tns']}
'''
    open(fn, 'w').write(s); return len(s)
