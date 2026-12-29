#!/usr/bin/env python3
"""terms.py : the terms of otherFiveTerms in their order, split into words and products; read(host) for the generator, main prints the counts
A term is (coefficient as text, [factors as text]); factor (kind, w, args). Order: setOne ++ setTwo ++ setFour ++ setFive ++ setSix."""
import re, collections
from fractions import Fraction as Fr
B = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/fl-v3-joined/QED/FourLoop/GroupV/')
FAC = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/read2/factors/factors.txt')
ONE = r'\.(mass|vertex (?:true|false)) \[([\d, ]*)\]((?: \d+)+)'
def letters(x): return x[1].count(',') + 1 if x[1].strip() else 0
def terms():
    out = []
    for n in ['One', 'Two', 'Four', 'Five', 'Six']:
        s = re.sub(r'\s+', ' ', open(B + 'Set%sTerms.lean' % n).read())
        l = []
        for m in re.finditer(r'def set%sTerms[₀-₉]+ : [^:]*:= \[(.*?)\] (?=/--|def|end|theorem|@)' % n, s):
            l += re.findall(r'\((\d+), \(?(-?\d+(?: ?/ ?\d+)?)\)?, \[((?:[^\[\]]|\[[^\[\]]*\])*)\]\)', m[1])
        whole = len(re.findall(r'\((\d+), \(?-?\d+(?: ?/ ?\d+)?\)?, \[\.', s[s.index('def set'):]))
        assert whole == len(l), (n, whole, len(l))
        for h, c, f in l:
            fs = [tuple(x) for x in re.findall(ONE, f)]
            assert ', '.join('.%s [%s]%s' % x for x in fs) == f, f
            out.append((n, int(h), c.replace(' ', ''), fs))
    return out
def rows():
    """factor -> (row in factors.txt, words of its lines) for each host"""
    R = {}
    for l in open(FAC):
        if l[0] == '#': continue
        n, k, h, s, x, v = [y.strip() for y in l.split('|')]
        m = re.fullmatch(r'mass \[(.*)\] j (\d+)', x) or re.fullmatch(r'(pauli|charge) \[(.*)\] place (\d+) j (\d+) k (\d+)', x)
        g = m.groups(); f = ('mass', g[0], ' ' + g[1]) if len(g) == 2 else ('vertex ' + ('true' if g[0] == 'pauli' else 'false'), g[1], ' %s %s %s' % g[2:])
        R[int(h), f] = (int(n), [y.split(' = ')[0] for y in v.split('; ')])
    return R
if __name__ == '__main__':
    T = terms(); R = rows(); print('terms', len(T), collections.Counter(t[0] for t in T))
    for h in range(17):
        t = [x for x in T if x[1] == h]; w = [x for x in t if len(x[3]) == 1]; p = [x for x in t if len(x[3]) > 1]
        odd = [x for x in w if letters(x[3][0]) != 8]
        for x in p:
            for f in x[3]: assert (h, f) in R, (h, f)
            assert sum(map(letters, x[3])) == 8 or True
        ks = collections.Counter(f[0] for x in w for f in x[3])
        print('host', h, 'terms', len(t), 'words', len(w), dict(ks), 'products', len(p), 'numbers of factors', dict(collections.Counter(len(x[3]) for x in p)), 'different products', len({tuple(sorted(x[3])) for x in p}), 'coefficients', dict(collections.Counter(x[2] for x in t)), 'odd words', len(odd))
