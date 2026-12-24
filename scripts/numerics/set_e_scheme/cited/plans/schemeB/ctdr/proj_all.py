"""integrand projections, symbolic in d; writes proj_all.out (repr of dict name -> {index: coeff list})"""
import time, sys
from diagrams import *
t0 = time.time()
V1 = ex(ONELOOP_V); V2 = ex(TWOLOOP_V); S1 = ex(ONELOOP_S); S2 = ex(TWOLOOP_S)
jobs = {
 'X1': (lambda: Xproj(V1), 1), 'X1p': (lambda: Xproj(ins_unit(V1)), 1), 'X1pp': (lambda: Xproj(ins_unit(ins_unit(V1))), 1),
 'S1': (lambda: Sproj(S1), 1), 'S1d': (lambda: Sproj(delta_p(S1)), 1), 'S1m': (lambda: Sproj(ins_unit(S1)), 1),
 'S1dm': (lambda: Sproj(ins_unit(delta_p(S1))), 1),
 'S2': (lambda: Sproj(S2), 2), 'S2d': (lambda: Sproj(delta_p(S2)), 2),
 'X2': (lambda: Xproj(V2), 2), 'X2p': (lambda: Xproj(ins_unit(V2)), 2),
}
res = {}
for name, (f, nl) in jobs.items():
    r = to_integrals(f(), nl)
    res[name] = {k: [str(c) for c in v.coeffs()] for k, v in r.items()}
    print(name, len(r), round(time.time() - t0, 1), flush=True)
open('proj_all.out', 'w').write(repr(res))
