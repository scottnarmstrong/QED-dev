#!/usr/bin/env python3
"""blocks.py : for each host the blocks (words, then groups of products with the same long factor) and the theorem that they are the terms of otherFiveTerms
Records of a line: from the logs (facnum.out, text/fac/*.log); long factor = most records over all lines, at a tie the later row of factors.txt.
q of a small factor: 16 for a mass or a charge reading, 64 for a Pauli vertex (line theorems, weight 1)."""
import re, sys, os, glob, collections, math, json
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
J = ((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/ideas/check-count/pm/whole/joint/'); sys.path[:0] = [J]
from terms import terms, rows, letters
PM = ((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/traces/pm/')
def records():
    """row of factors.txt -> records of each line"""
    if os.path.exists(J + 'records.json'): return {int(k): tuple(v) for k, v in json.load(open(J + 'records.json')).items()}
    N = {}
    for f in [PM + 'facnum.out'] + sorted(glob.glob(PM + 'text/fac/*.log')):
        for m in re.finditer(r'^(\d+) (?:mass|charge|pauli) \d+ \[(.*?)\] .*? records \[([\d, ]+)\]', open(f).read(), re.M):
            v = ([x.strip(" '") for x in m[2].split(',')], [int(x) for x in m[3].split(',')])
            assert N.setdefault(int(m[1]), v) == v, m[1]
    return N
FAC = re.compile(r'.')
def ftext(x): return '.%s [%s]%s' % x
unit = lambda x: Fr(1) if x[0] == 'vertex true' else Fr(1, 4)
val = lambda x: 64 if x[0] == 'vertex true' else 16
def hosts(T=None):
    """host -> dict(words=[(coefficient, factor, index)], groups=[dict(x, row, q, ts=[(coefficient, factors, o, js, index)])], sm=[rows of the small factors])"""
    R, N = rows(), records(); T = terms() if T is None else T; out = {}; missing = set()
    for h in range(17):
        t = [(i, c, fs) for i, (_, g, c, fs) in enumerate(T) if g == h]; W = [(c, fs[0], i) for i, c, fs in t if len(fs) == 1]; G = {}; small = set()
        for i, c, fs in t:
            if len(fs) == 1: continue
            r = [R[h, x][0] for x in fs]; missing |= {y for y in r if y not in N}
            size = lambda y: (sum(N[y][1]) if y in N else 10 ** 9 + y, y)
            k = max(range(len(fs)), key=lambda j: size(r[j])); G.setdefault(r[k], []).append((i, c, fs, [r[j] for j in range(len(fs)) if j != k])); small |= {r[j] for j in range(len(fs)) if j != k}
        sm = sorted(small); inv = {v[0]: k[1] for k, v in R.items() if k[0] == h}; gs = []
        for y in sorted(G):
            rho = [Fr(c) * math.prod(map(unit, fs)) / math.prod(val(inv[z]) for z in js) for _, c, fs, js in G[y]]
            q = Fr(math.lcm(*[z.denominator for z in rho]), math.gcd(*[z.numerator for z in rho])); os = [z * q for z in rho]; assert all(z.denominator == 1 for z in os)
            gs.append(dict(x=inv[y], row=y, lines=[k for k in R[h, inv[y]][1]], q=q, ts=[(c, fs, int(o), [sm.index(z) for z in js], i) for (i, c, fs, js), o in zip(G[y], os)]))
        out[h] = dict(words=W, groups=gs, sm=[(y, inv[y]) for y in sm])
    return out, N, missing
def word(c, x): return 'bare %s [%s]%s' % (c, x[1], re.fullmatch(r'( \d+) 0 0', x[2])[1])
def term(c, fs): return '(%s, [%s])' % (c, ', '.join(map(ftext, fs)))
LIC = '''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
def lean(h, H, imp, ns='QED.FourLoop.GroupV.OtherFive', C='otherFiveTerms', what='the sets 1, 2, 4, 5 and 6'):
    b = ['.word (%s)' % word(c, x) for c, x, _ in H['words']] + ['.group group%d' % g['row'] for g in H['groups']]
    gs = ''.join(f'''/-- The products with the long factor `{ftext(g['x'])}`. -/
noncomputable def group{g['row']} : Group := ⟨{ftext(g['x'])}, {g['q']}, [
  {(","+chr(10)+"  ").join('⟨%s, %d, %s⟩' % (term(c, fs), o, js) for c, fs, o, js, _ in g['ts'])}]⟩
''' for g in H['groups'])
    return LIC + f'''{imp}
/-!
# The terms of {what} on the host {h}: {len(H['words'])} words and {sum(len(g['ts']) for g in H['groups'])} products in {len(H['groups'])} groups

Written by a program.
-/

@[expose] public section

open QED.FourLoop.GroupV QED.FourLoop.GroupV.Word QED.FourLoop.GroupV.TraceLabels QED.FourLoop.LineTrace.PackedSound.Groups

namespace {ns}.Host{h}
noncomputable section

{gs}/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  {(","+chr(10)+"  ").join(b)}]

/-- **These are the terms of {what} on the host {h}.** -/
theorem blocks_perm : (({C}.filter fun κ => κ.1 = {h}).map Prod.snd).Perm (blocks.flatMap Block.terms) := by
  decide +kernel
end
end {ns}.Host{h}
'''
if __name__ == '__main__':
    X, N, missing = hosts(); print('rows with known records', len(N), 'unknown among the products', len(missing))
    for h, H in X.items():
        open(J + 'Blocks%d.lean' % h, 'w').write(lean(h, H, 'public import OtherFive\npublic import QED.FourLoop.GroupV.TraceLabels.HostGroups\npublic import QED.FourLoop.GroupV.TraceLabels.Places\n'))
        if H['groups']:
            print('host', h, 'words', len(H['words']), 'products', sum(len(g['ts']) for g in H['groups']), 'groups', len(H['groups']), 'lines', sum(len(g['lines']) for g in H['groups']), 'small factors', len(H['sm']), 'q', dict(collections.Counter(str(g['q']) for g in H['groups'])), 'largest o', max(abs(t[2]) for g in H['groups'] for t in g['ts']))
    # the same count from the source table
    A = [l.rstrip('\n').split('\t') for l in open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/link/p2/pm/host/joint/sources478.tsv')) if l[0] != '#']
    B = [(h, c, ', '.join(map(ftext, fs))) for _, h, c, fs in terms()]
    by = lambda L: {h: [x[1:] for x in L if x[0] == h] for h in range(17)}
    print('sources', len(A), 'mine', len(B), 'equal host by host, in the same order', by([(int(a[0]), a[4], a[6]) for a in A]) == by(B))
