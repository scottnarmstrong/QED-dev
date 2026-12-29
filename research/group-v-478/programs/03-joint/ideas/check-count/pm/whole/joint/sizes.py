"""sizes.py : records.json, the number of records of the last register of each line of each factor, read from the runs in wt/packed-runs"""
import sys, json, re
sys.dont_write_bytecode = True; J = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/joint/'); sys.path[:0] = [J]
import runs, terms
R = runs.Runs(0); N = {}; need = {}
for s, h, c, fs in terms.terms():
    if len(fs) > 1:
        for x in fs: need[R.R[h, x][0]] = (h, x)
for y, (h, x) in sorted(need.items()):
    fn, rn, ws, _ = R.factor(h, y, x); N[y] = (ws, [len(R.reader.last(fn, n)[3]) for n in rn])
json.dump(N, open(J + 'records.json', 'w')); print('factors', len(N), 'lines', sum(len(v[0]) for v in N.values()), 'records', sum(sum(v[1]) for v in N.values()))
