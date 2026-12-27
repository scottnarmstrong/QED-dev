#!/usr/bin/env python3
"""Writes QED/FourLoop/SetOneD/Electron{Table,MassTable}<word>Check.lean (8 + 12 files).

Input: the table `data` of QED/FourLoop/SetOneD/Electron{Table,MassTable}<word>.lean. The parameters are
sorted on a fan of rays, one ray for each proper nonempty subset of the parameters together with 1 and
1/s. For every ray on which a term of the table is not yet of positive order, the script lists the
orders of the polynomials and atoms and the classes of the terms with the same leading part. The Lean
files state these lists and test them in the kernel. Standard library only.

usage: table_checks.py REPOSITORY OUTPUT_DIRECTORY"""
import ast, re, sys, textwrap, pathlib

TWO = ('001122', '001212', '001221', '010122', '010212', '011022', '012012', '012021')
ONE = ('00113', '00131', '00311', '01013', '01031', '01103', '01130', '01301', '01310', '03011', '03101',
       '03110')
W = lambda s: '\n'.join(textwrap.wrap(s, 98, initial_indent='  ', subsequent_indent='  ',
                                      break_long_words=False, break_on_hyphens=False))


def read_table(path):
    """the polynomials, atoms, weights nu and terms of the definition `data` of a table file"""
    text = re.sub(r'/-.*?-/', '', path.read_text(encoding='utf-8'), flags=re.S)
    defs = {m[1]: ' '.join(m[2].split()) for m in re.finditer(
        r'^def (\w+)\s*:.*?:=(.*?)(?=^def |^end |^theorem |\Z)', text, re.S | re.M)}

    def value(name):
        s = defs[name]
        if '++' in s or re.fullmatch(r'(polys|ats|num\d+)_\d+', s):
            return [x for part in s.split('++') for x in value(part.strip())]
        s = s.replace('⟨', '(').replace('⟩', ')')
        return ast.literal_eval(re.sub(r'\b(num\d+|polys|ats)\b', r'"\1"', s))

    polys, atoms, nu, terms = value('data')
    return value(polys), value(atoms), nu, [(u, ex, value(num)) for u, ex, num in terms]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def padd(a, b):
    r = dict(a)
    for k, c in b.items():
        c += r.get(k, 0)
        if c:
            r[k] = c
        else:
            r.pop(k, None)
    return r


def pmul(a, b):
    r = {}
    for k, c in a.items():
        for l, e in b.items():
            q = tuple(x + y for x, y in zip(k, l))
            r[q] = r.get(q, 0) + c * e
    return {k: c for k, c in r.items() if c}


def rays(table):
    """the rays that need a cancellation: (sets with their classes, ray records)"""
    polys, atoms, nu, terms = table
    n = len(nu)
    crit, rows = [], []
    for b in range(1, 2 ** (n + 1) - 1):
        one = b >> n & 1
        v = [2 * ((b >> i & 1) - one) for i in range(n - 1)] + [-((b >> (n - 1) & 1) - one)]
        ordp = [[dot(m, v) for m, _ in p] for p in polys]
        orda = [[dot(m, v) for m, _ in a] for a, _ in atoms]
        oP = [min(x) for x in ordp]
        oN = [min(x) for x in orda]
        excess = [x - oP[atoms[a][1]] for a, x in enumerate(oN)]
        flat = [any(oP[x] < oP[y] for x, y in ex) for _, ex, _ in terms]
        low = [dot(nu, v) - 2 * oP[u] + sum(k * excess[a] for a, k in m)
               for (u, _, num), f in zip(terms, flat) if not f for _, m in num]
        if min(low or [9]) > 0:
            continue
        lead = lambda poly, orders, z: {tuple(m) + (0,): c for (m, c), x in zip(poly, orders) if x == z}
        LP = [lead(p, o, z) for p, o, z in zip(polys, ordp, oP)]
        unit = {(0,) * (n + 1): 1}
        classes = []
        for i, (u, ex, _) in enumerate(terms):
            if flat[i]:
                continue
            U = pmul(unit, LP[u])
            num, den = {}, unit
            for x, y in ex:
                if oP[x] == oP[y]:
                    num = padd(pmul(num, LP[y]), pmul(LP[x], den))
                    den = pmul(den, LP[y])
            h = next((c for c in classes if c[0] == U and pmul(c[1], den) == pmul(num, c[2])), None)
            if h is None:
                h = (U, num, den, [])
                classes.append(h)
            h[3].append(i)
        # the leading parts of the atoms: 0 = equal to the denominator, j + 1 = equal to the quotient of atom j
        LN = [{tuple(m): c for m, c in a if dot(m, v) == z} for (a, _), z in zip(atoms, oN)]
        LQ = [{tuple(m): c for m, c in p if dot(m, v) == z} for p, z in zip(polys, oP)]
        masks = [sum(1 << i for i, x in enumerate(o) if x == z) for o, z in zip(ordp, oP)]
        rep = []
        for i, (_, bi) in enumerate(atoms):
            if LN[i] == LQ[bi]:
                rep.append(0)
                continue
            j = next((j for j in range(i) if rep[j] == j + 1 and oN[i] - oP[bi] == oN[j] - oP[atoms[j][1]]
                      and pmul(LN[i], LQ[atoms[j][1]]) == pmul(LN[j], LQ[bi])), i)
            rep.append(j + 1)
        cl = [c[3] for c in classes]
        crit.append((b, cl))
        rows.append((v, oP, masks, oN, rep, cl))
    return crit, rows


def two_photon_checks(w, C, Ry, P, ex):
    f=lambda x:'['+', '.join(map(f,x))+']' if isinstance(x,list) else '('+', '.join(map(f,x))+')' if isinstance(x,tuple) else str(x)
    an=lambda x:'⟨'+', '.join(map(f,x))+'⟩'
    HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
'''
    NS=f'QED.FourLoop.QuenchedLoop.Electron.W{w}'
    defs=['/-- The sets whose rays need a cancellation, with the classes of the terms. -/\ndef crit : List (ℕ × List (List ℕ)) :=\n'+W(f(C))+'\n']
    for i,r in enumerate(Ry): defs.append(f'/-- The ray of the set {C[i][0]}. -/\ndef r{i} : Ray :=\n'+W(an(r))+'\n')
    defs.append('/-- The rays of the sets in `crit`. -/\ndef rays : List Ray := ['+', '.join(f'r{i}' for i in range(len(Ry)))+']\n')
    K=' := by\n  decide +kernel\n'
    o=[HEAD,f'public import QED.FourLoop.SetOneD.ElectronTable{w}\npublic import QED.FourLoop.SetOneD.ElectronCheck\nimport Mathlib.Tactic.IntervalCases\n',f'''/-!
# The checks of the table of the word {w}

`crit` is the list of the sets of items whose rays need a cancellation between the terms of the
table `data`, with the classes of the terms on these rays. `rays` contains the tables of these rays:
the orders of the polynomials, the masks of the monomials of least order, the orders of the atoms,
and the representatives of the atoms. The kernel evaluates the checks of `ElectronCheck`, and
`braidOK` says that the conditions on the table hold on the rays of all sets.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Check

namespace {NS}
''',*defs,'theorem wf : data.wfOK 9 = true'+K,'theorem exch_used : ((used data).dedup.all fun k => exch (data.p k)) = true'+K,'theorem side_ok : side data rays crit = true'+K]
    for i in range(len(Ry)): o.append(f'theorem ray{i} :\n    (data.rayF r{i} && rayVF data r{i} && data.margOK 1 6 1 34 r{i}) = true'+K)
    for i in range(16): o.append(f'theorem free{i} : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * {i} + k) ||\n    64 * {i} + k == 0 || 64 * {i} + k == 1023 || triv data (64 * {i} + k)) = true'+K)
    for i,c in enumerate(C): t=(f'theorem group{i} : ((List.range 1023).all (grp data {c[0]} {f(c[1])})) = true'); o.append((t if len(t)<=94 else t.replace(f' {f(c[1])}','\n    '+f(c[1])))+K)
    # the masks of the signs of the exponent pieces, as in `sgn` of the Lean file
    bit=lambda b,i:b>>i&1
    def sgn(b):
        if b in (0,1023): return (0,0)
        v=[2*(bit(b,i)-bit(b,9)) for i in range(8)]+[bit(b,9)-bit(b,8)]; mn=[min(sum(x*y for x,y in zip(m,v)) for m,_ in p) for p in P]
        d=[mn[i]-mn[j] for i,j in ex]; return (sum(1<<i for i,x in enumerate(d) if x>0),sum(1<<i for i,x in enumerate(d) if x<0))
    for i in range(16):
        o.append(f'/-- The masks of the signs on the rays of the sets {64*i} to {64*i+63}. -/\ndef s{i} : List (ℕ × ℕ) :=\n'+W(f([sgn(64*i+k) for k in range(64)]))+'\n')
        o.append(f'theorem sign{i} : ((List.range 64).map fun k => sgnT data (64 * {i} + k)) = s{i}'+K)
    o.append('/-- The masks of the signs for all sets. -/\ndef signs : List (List (ℕ × ℕ)) :=\n'+W('['+', '.join(f's{i}' for i in range(16))+']')+'\n')
    PR=[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,2),(2,3),(3,3)]
    for x,y in PR: o.append(f'theorem nest{x}{y} : nest (Tab.of signs.flatten) 8 {x} {y} = true'+K)
    o.append("""theorem sign : (let T := Tab.of ((List.range 1024).map fun b =>
    if b == 0 || b == 1023 then (0, 0) else sgn data (exs data) b); nest T 10 0 0) = true := by
  refine sign_of_rows signs rfl (fun i hi => ?_) ?_
  · interval_cases i
    exacts [sign0, sign1, sign2, sign3, sign4, sign5, sign6, sign7, sign8, sign9, sign10, sign11,
      sign12, sign13, sign14, sign15]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨nest00, nest01, nest02, nest03, nest11, nest13, nest22, nest23, nest33⟩
""")
    rr=', '.join(f'ray{i}' for i in range(len(Ry))); gg=', '.join(f'group{i}' for i in range(len(C)))
    o.append(f'''/-- **The conditions on the table of the word {w} hold on all rays.** -/
theorem braidOK : BraidOK data (rayOf data rays crit) := by
  refine braidOK_of_checks wf exch_used side_ok ?_ (fun i hi => ?_) ?_ sign
  · simp only [rays, List.all_cons, List.all_nil, Bool.and_true,
      {rr}]
  · interval_cases i
    exacts [free0, free1, free2, free3, free4, free5, free6, free7, free8, free9, free10, free11,
      free12, free13, free14, free15]
  · simp only [crit, List.all_cons, List.all_nil, Bool.and_true,
      {gg}]
''')
    o.append(f'end {NS}')
    return '\n'.join(o)+'\n'


def mass_checks(w, C, Ry, P, ex):
    f=lambda x:'['+', '.join(map(f,x))+']' if isinstance(x,list) else '('+', '.join(map(f,x))+')' if isinstance(x,tuple) else str(x)
    an=lambda x:'⟨'+', '.join(map(f,x))+'⟩'
    HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
'''
    NS=f'QED.FourLoop.QuenchedLoop.Electron.M{w}'
    defs=['/-- The sets whose rays need a cancellation, with the classes of the terms. -/\ndef crit : List (ℕ × List (List ℕ)) :=\n'+W(f(C))+'\n']
    for i,r in enumerate(Ry): defs.append(f'/-- The ray of the set {C[i][0]}. -/\ndef r{i} : Ray :=\n'+W(an(r))+'\n')
    defs.append('/-- The rays of the sets in `crit`. -/\ndef rays : List Ray := ['+', '.join(f'r{i}' for i in range(len(Ry)))+']\n')
    K=' := by\n  decide +kernel\n'
    o=[HEAD,f'public import QED.FourLoop.SetOneD.ElectronMassTable{w}\npublic import QED.FourLoop.SetOneD.ElectronCheckSets\nimport Mathlib.Tactic.IntervalCases\n',f'''/-!
# The checks of the table of the word {w}

`crit` is the list of the sets of items whose rays need a cancellation between the terms of the
table `data`, with the classes of the terms on these rays. `rays` contains the tables of these rays:
the orders of the polynomials, the masks of the monomials of least order, the orders of the atoms,
and the representatives of the atoms. The kernel evaluates the checks of `ElectronCheckSets`, and
`setsOK` says that the conditions on the table hold on the rays of all sets.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Fan QED.FourLoop.QuenchedLoop.Electron.Fan.Check
open QED.FourLoop.QuenchedLoop.Electron.Check (used nest)

namespace {NS}
''',*defs,'theorem wf : data.wfOK 7 = true'+K,'theorem exch_used : ((used data).dedup.all fun k => Fan.exch 6 (data.p k)) = true'+K,'theorem side_ok : side 6 data rays crit = true'+K]
    for i in range(len(Ry)): o.append(f'theorem ray{i} :\n    (data.rayF r{i} && rayVF data r{i} && data.margOK 1 6 1 34 r{i}) = true'+K)
    for i in range(4): o.append(f'theorem free{i} : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * {i} + k) ||\n    64 * {i} + k == 0 || 64 * {i} + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * {i} + k)) = true'+K)
    for i,c in enumerate(C): t=(f'theorem group{i} : ((List.range (2 ^ 8)).all (grp 6 data {c[0]} {f(c[1])})) = true'); o.append((t if len(t)<=94 else t.replace(f' {f(c[1])}','\n    '+f(c[1])))+K)
    # the masks of the signs of the exponent pieces, as in `sgn` of the Lean file
    bit=lambda b,i:b>>i&1
    def sgn(b):
        if b in (0,255): return (0,0)
        v=[2*(bit(b,i)-bit(b,7)) for i in range(6)]+[bit(b,7)-bit(b,6)]; mn=[min(sum(x*y for x,y in zip(m,v)) for m,_ in p) for p in P]
        d=[mn[i]-mn[j] for i,j in ex]; return (sum(1<<i for i,x in enumerate(d) if x>0),sum(1<<i for i,x in enumerate(d) if x<0))
    for i in range(4):
        o.append(f'/-- The masks of the signs on the rays of the sets {64*i} to {64*i+63}. -/\ndef s{i} : List (ℕ × ℕ) :=\n'+W(f([sgn(64*i+k) for k in range(64)]))+'\n')
        o.append(f'theorem sign{i} : ((List.range 64).map fun k => sgnT 6 data (64 * {i} + k)) = s{i}'+K)
    o.append('/-- The masks of the signs for all sets. -/\ndef signs : List (List (ℕ × ℕ)) :=\n'+W('['+', '.join(f's{i}' for i in range(4))+']')+'\n')
    o.append('theorem nest_signs : nest (Tab.of signs.flatten) 8 0 0 = true'+K)
    rr=', '.join(f'ray{i}' for i in range(len(Ry))); gg=', '.join(f'group{i}' for i in range(len(C)))
    o.append(f'''/-- **The conditions on the table of the word {w} hold on all rays.** -/
theorem setsOK : SetsOK 6 1 6 1 34 data (rayOf 6 data rays crit) := by
  refine setsOK_of_checks 64 4 rfl wf exch_used side_ok ?_ (fun i hi => ?_) ?_
    (sign_of_rows (w := 64) (n := 4) rfl signs rfl (fun i hi => ?_) nest_signs)
  · simp only [rays, List.all_cons, List.all_nil, Bool.and_true, {rr}]
  · interval_cases i
    exacts [free0, free1, free2, free3]
  · simp only [crit, List.all_cons, List.all_nil, Bool.and_true]
    exact group0
  · interval_cases i
    exacts [sign0, sign1, sign2, sign3]
''')
    o.append(f'end {NS}')
    return '\n'.join(o)+'\n'


def main(repo, out):
    base = pathlib.Path(repo) / 'QED/FourLoop/SetOneD'
    for prefix, words, write in (('ElectronTable', TWO, two_photon_checks),
                                 ('ElectronMassTable', ONE, mass_checks)):
        for w in words:
            table = read_table(base / f'{prefix}{w}.lean')
            crit, rows = rays(table)
            polys, _, _, terms = table
            ex = []
            for t in terms:
                ex += t[1]
            ex = [e for i, e in enumerate(ex) if e not in ex[i + 1:]]  # List.dedup keeps the last occurrence
            text = write(w, crit, rows, polys, ex)
            (pathlib.Path(out) / f'{prefix}{w}Check.lean').write_text(text, encoding='utf-8')


if __name__ == '__main__':
    main(*sys.argv[1:3])
