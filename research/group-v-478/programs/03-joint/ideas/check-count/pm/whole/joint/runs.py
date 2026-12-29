"""runs.py : where the runs are and how they are called.
factor(h, row, x) -> (file of the runs, names of the runs, words of the lines, modules); word(index, c, x) -> dict(file, run, full, term, q, line, mods)"""
import re, sys, glob, os
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
from hostfile import Reader
from blocks import word as wtext
from terms import rows
W = ((os.getenv('QED_WORK') or os.getcwd()) + '/wt/packed-runs/QED/FourLoop/GroupV/')
SETS = {'One': 1, 'Two': 2, 'Four': 4, 'Five': 5, 'Six': 6}
class Runs:
    """modmap: module name in the tree -> module name for the import"""
    def __init__(s, sources, modmap=lambda x: x):
        s.reader = Reader(); s.map = modmap; s.mods_of = set(); s.R = rows()
        s.part = {int(y): l.split()[0] for l in open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/traces/pm/facparts.lst')) for y in l.split()[1:]}
        s.D = {}
        for l in open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/link/p2/pm/host/joint/sources478.tsv')):
            v = l.rstrip('\n').split('\t')
            if l[0] != '#' and v[3] == 'word': s.D[int(v[0]), v[4], v[6]] = v[5]
        s.terms = {}
        for f in sorted(glob.glob(W + 'Set*/Runs/Terms*.lean')):
            t = open(f).read()
            for m in re.finditer(r'theorem term(\d+) \(d : ℝ\) :(.*?):=', t, re.S): s.terms[m[1]] = (f, re.sub(r'\s+', ' ', m[2]), t)
    def factor(s, h, y, x):
        n, ws = s.R[h, x]; assert n == y; p = s.part[y]; mod = s.map('QED.FourLoop.GroupV.FactorRuns.Lines' + p); s.mods_of.add(s.map('QED.FourLoop.GroupV.FactorRuns.Runs' + p))
        return W + 'FactorRuns/Runs%s.lean' % p, ['run%d_%d' % (y, i) for i in range(len(ws))], ws, [mod]
    def full(s, h, y, i): return 'FactorRuns.run%d_%d' % (y, i)
    def value(s, h, y, i): return 'FactorRuns.value%d_%d' % (y, i)
    def nos(s, h, y, i): return 'lineNos Host%d.num (FactorRuns.line%d_%d.map toLinePoint) ++ FactorRuns.run%d_%d.par_0.ls' % (h, y, i, y, i)
    def line(s, h, y, i): return 'FactorRuns.line%d_%d' % (y, i)
    def word(s, h, c, x):
        n = s.D[h, c, '.%s [%s]%s' % x][1:]; f, st, t = s.terms[n]; S = re.search(r'/Set(\w+)/', f)[1]; assert '(%s)' % wtext(c, x) in st, (n, st)
        q = re.search(r'\(\((\d+) / \((\d+) : ℤ\) : ℚ\) : ℝ\)', st); v = re.search(r'def line%s : List Point := \[([^\]]*)\]' % n, t)[1]
        line = ''.join('*' if 'probe' in z else 'o' if 'unit' in z else z.split()[-1] for z in re.split(r',\s*', v)); sp = 'Set%s.Runs.' % S
        s.mods_of.add(s.map('QED.FourLoop.GroupV.%sRun%s' % (sp, n)))
        return dict(file=W + 'Set%s/Runs/Run%s.lean' % (S, n), run='run' + n, full=sp + 'run' + n, term=sp + 'term' + n, lname=sp + 'line' + n, q=Fr(int(q[1]), int(q[2])), line=line, mods=[s.map('QED.FourLoop.GroupV.%s%s' % (sp, os.path.basename(f)[:-5]))])
