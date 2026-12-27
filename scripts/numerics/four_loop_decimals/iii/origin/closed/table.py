# table.pkl: 'functions' = C (the n functions by the 91 masters, coefficient of e^-k); 'symbols' = the masters that are no single
# integral, by plain ones; 'old' = each of the 87 integrals by the masters: itself, or {master: {power of e: x}} with a precision.
from verify import *
import hashlib, json
from final import STEPS
sym = {'w.%s' % X: {'omega*%s' % X: {-2: '1'}, X: {-2: '-1'}} for X in ('1', 'Lg', 'Bt')}
sym.update({'s.%s' % X: {'S3*%s' % X: {-1: '1'}, 'omega*%s' % X: {-3: '1/2'}, X: {-3: '-1/2'}} for X in ('1', 'Lg', 'Bt')})
sym['Lg'] = {'J(3,0)': {-1: '-T/2'}, '1': {-1: '-1/4'}}; sym['Bt'] = {'J(1,2)': {0: '-1/2'}}; sym['S212'] = {'b9': {0: '-2'}}
old = {'b%d' % i: ('master' if 'b%d' % i in ND else {'relation': EL['b%d' % i][1], 'known below the power': EL['b%d' % i][0]}) for i in range(1, 87)}
old['b0'] = '-1/(2+e)'
lab = {}  # master = sign * (integral with positive denominators and these powers): (family, powers, sign)
bs = pickle.load(open(HERE + '../masters/basis.pkl', 'rb')); nm = []  # (family, powers, power of e in front, number of derivatives d/dT)
for i, (fam, n, z, k) in enumerate(bs):
    p = int(fam[1]); assert (z == 0 or 'b%d' % i not in ND) and (k == 0 or n[p] == 1 == k); nm.append((fam, tuple(v + k * (j == p) for j, v in enumerate(n))))
for i, (fam, n) in enumerate(nm): lab['b%d' % i] = (fam, n, (-1) ** sum(n))
for f, x, g, t in STEPS:
    fam, n = nm[int(f[1:])]; h = 'abcdefghij'.index(fam[0]); p = int(fam[1]); m = tuple(v + (j == p) for j, v in enumerate(n)); assert n[p] == 1; lab[g] = (fam, m, -(-1) ** sum(m)); assert ''.join(map(str, m)) == t.split()[1], (m, t)
lab = {m: v for m, v in lab.items() if m in ND}
assert all(j >= 0 for r in D.values() for y in r.values() for j in y); print('no negative power of e in the derivatives of the masters')
pickle.dump({'labels': lab, 'names': NM, 'functions': S['C'], 'symbols': sym, 'old': old}, open(HERE + 'table%s.pkl' % TAG, 'wb'))
canon = lambda o: json.dumps(o, sort_keys=True, separators=(',', ':'))
key = lambda d: sorted([list(map(str, k)), v] for k, v in d.items())
print('sha256 of the content', TAG, hashlib.sha256(canon([NM, key(S['A']), [key(S['B'][a]) for a in (1, 2)], key(S['C']), sorted([m, b, j, x] for m, r in ND.items() for b, y in r.items() for j, x in y.items()), sorted([m, list(map(str, v))] for m, v in lab.items())]).encode()).hexdigest())
print('integrals that are no masters:', [k for k, x in old.items() if x != 'master']); print('masters that occur:', sorted({m for r in C for m, _ in r}, key=lambda m: (m[0] != 'b', len(m), m))); 
mo = max(dict.fromkeys(m for r in C for m, _ in r), key=lambda m: sum(1 for r in C for a, _ in r if a == m)); print('degree of the numerators in C', max(x.n.degree() for r in C for x in r.values()))
if len(sys.argv) > 1: # numbers: constants, not proved
    import numval; from mpmath import mp, pslq, zeta, pi, log, mpf
    T, v, g = numval.load(HERE + 'values.pkl')[3]
    for i in range(1, 12):
        x = numval.val(C[i], T, v); mp.dps = 24; b = [mpf(1), pi**2, zeta(3), pi**2 * log(2)]; y = x / max(abs(x), mpf(10)**-30); r = pslq([x * 10**4] + b, maxcoeff=10**7, maxsteps=10**5); mp.dps = 40; print(NM[i], '%.12f' % float(x), '10^4 K*%s + (1, pi^2, zeta3, pi^2 ln2).%s = 0' % (r[0], r[1:]) if r else None)
