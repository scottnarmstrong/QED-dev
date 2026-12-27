"""The reductions and the multipliers at many values of T, modulo primes.

usage: finstep_values.py plan                writes QED_WORK/finstep/plan.pkl
       finstep_values.py PRIME FIRST LAST    PRIME = 0, ..., 5; points FIRST <= i < LAST

The plan contains the order of the pivots and the orders in e to which each reduction is needed.
Needed are the points 0, ..., 139 for each of the six primes. A point which has been computed is
not computed again.
Three files for a point i, in QED_WORK/finstep/PRIME:
  n<i>.pkl  the multipliers    c<i>.pkl  the masters and their derivatives (primes 0, 1, 2)
  v<i>.pkl  the classes of labels in the certificates, and the pairs (points 0, ..., 99)
"""
import pickle, sys
from finstep_data import FOLDER
from finstep_series import PRIMES, System, load, point

ALL = ['V', *range(91)]


def plan(d):
    """The pivots are chosen at T = 3; the orders of the pivots at the first point are the same."""
    X = System(d, 3, PRIMES[0])
    order = X.eliminate()
    Y = System(d, point(0), PRIMES[0])
    Y.eliminate(order)
    assert [x[3] for x in X.steps] == [x[3] for x in Y.steps]
    # nu_b matters below e^(k + top[b])
    top = [max(d['pole'][m] - x.v for m, x in r.items() if x.n) for r in Y.master]
    # the order below which the reduction of the master b is needed: k minus the order of its factor
    need = {}
    for a in ALL:
        r, k = Y.difference(a)
        for b, x in enumerate(d['vertex'] if a == 'V' else d['matrix'][a]):
            if x:
                need[b] = max(need.get(b, 0), k + x[1][0] - next(j for j, l in enumerate(x[2]) if any(l)))
        for b in Y.solve(r, k):
            need.setdefault(b, 0)
    # the same for the rows of single labels and then for the classes of labels in them
    rows = {}
    single = lambda ref: ref[0] == 'row' and ref[1] not in d['exact']
    for b, r in enumerate(d['masters']):
        if single(r[0][2]):
            rows[r[0][2][1]] = max(rows.get(r[0][2][1], 0), need[b])
    for a, r in enumerate(d['slopes']):
        for *_, x in r:
            if single(x):
                rows[x[1]] = max(rows.get(x[1], 0), d['depth'][a] + 1)
    for x in d['links'].values():
        rows.setdefault(x, 0)
    low = lambda p: min(b for _, b, c in p if c)
    classes = {}
    for (q, M), k in [(d['rows'][x], k) for x, k in rows.items()] + [(x, 1) for x in d['pairs'].values()]:
        for m, y in M.items():
            if any(c for *_, c in y):
                classes[m] = max(classes.get(m, -9), k - low(y) + low(q))
    return dict(order=order, top=top, need=need, classes=classes)


def main():
    d = load()
    if sys.argv[1] == 'plan':
        p = plan(d)
        (FOLDER / 'plan.pkl').write_bytes(pickle.dumps(p))
        print('pivots', len(p['order']), 'classes of labels', len(p['classes']))
        return
    prime, first, last = map(int, sys.argv[1:])
    p, out = pickle.loads((FOLDER / 'plan.pkl').read_bytes()), FOLDER / str(prime)
    out.mkdir(exist_ok=True)
    cut = lambda r, k: {m: x.cut(k) for m, x in r.items() if x.n}
    for i in range(first, last):
        names = ['n'] + ['c'] * (prime < 3) + ['v'] * (i < 100)
        if all((out / f'{x}{i}.pkl').exists() for x in names):
            continue
        X = System(d, point(i), PRIMES[prime])
        o = {}
        X.eliminate(p['order'])
        diff = {a: X.difference(a) for a in ALL}
        o['n'] = {a: cut(X.solve(r, k), k + 5) for a, (r, k) in diff.items()}
        if 'c' in names:
            o['c'] = [cut(r, 9) for r in X.master], [cut(X.slope(a), 9) for a in range(91)]
        if 'v' in names:
            pairs = {**{t: X.pair(t) for t in d['pairs']}, 'ct': X.counterterms()}
            o['v'] = {m: cut(X.reduce({m: X.one}), 12) for m in p['classes']}, {t: cut(r, 12) for t, r in pairs.items()}
        for x in names:
            f = out / f'{x}{i}.tmp'
            f.write_bytes(pickle.dumps((X.T, o[x])))
            f.rename(f.with_suffix('.pkl'))


main()
