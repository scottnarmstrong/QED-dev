# tables of the massless two-loop reductions, read from the Lean files (run once)
import pickle, sys
src = open(sys.argv[1]).read().split("T={}")[0]; ns = {}; exec(src, ns); lst = ns['lst']; o = {}
for f in 'ab':
    for n in ('S0', 'V0t', 'V0p', 'V1p'):
        g = 'f2' + f + n; o[f + n] = (lst('SetECertF2' + f + n, g + 'Masters'), lst('SetECertF2' + f + n, g + 'Den'))
pickle.dump(o, open('massless2.pkl', 'wb')); print({k: (len(v[0]), v[1]) for k, v in o.items()})
