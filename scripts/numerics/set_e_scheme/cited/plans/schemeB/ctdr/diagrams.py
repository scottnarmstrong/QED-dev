"""Diagrams of the one- and two-loop quenched vertex and self-energy, insertions, and their projections
to integrals of the family A1=k1^2, A2=k2^2, A3=(P-k1)^2-1, A4=(P-k2)^2-1, A5=(P-k1-k2)^2-1 (P^2=1)."""
from alg import *
from proj import *
K1 = (0, 1, 0); K2 = (0, 0, 1)
DEN = {(1, -1, 0): 2, (1, 0, -1): 3, (1, -1, -1): 4, K1: 0, K2: 1}   # mom -> index of A (0-based)

def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))

def vertex_line(npts, ext, photons):
    """npts vertices v1..vn (v1 incoming end), external photon at ext, photons: list of (a,b) pairs with momenta k1,k2"""
    ks = [K1, K2]
    vtx = {ext: gMU}
    for t, (a, b) in enumerate(photons):
        vtx[a] = ('g', ('i', 'a%d' % t)); vtx[b] = ('g', ('i', 'a%d' % t))
    segs = []
    for j in range(1, npts):
        m = P
        for t, (a, b) in enumerate(photons):
            if a <= j < b:
                m = sub(m, ks[t])
        segs.append(('S', m))
    line = []
    for j in range(npts, 0, -1):
        line.append(vtx[j])
        if j > 1:
            line.append(segs[j - 2])
    return line

ONELOOP_V = [vertex_line(3, 2, [(1, 3)])]
TWOLOOP_V = [vertex_line(5, e, prs) for e, prs in
             [(2, [(1, 4), (3, 5)]), (2, [(1, 5), (3, 4)]), (3, [(1, 4), (2, 5)]), (3, [(1, 5), (2, 4)]),
              (4, [(1, 3), (2, 5)]), (4, [(1, 5), (2, 3)])]]

def se_line(npts, photons):
    ks = [K1, K2]
    vtx = {}
    for t, (a, b) in enumerate(photons):
        vtx[a] = ('g', ('i', 'a%d' % t)); vtx[b] = ('g', ('i', 'a%d' % t))
    line = []
    for j in range(npts, 0, -1):
        line.append(vtx[j])
        if j > 1:
            m = P
            for t, (a, b) in enumerate(photons):
                if a <= j - 1 < b:
                    m = sub(m, ks[t])
            line.append(('S', m))
    return line

ONELOOP_S = [se_line(2, [(1, 2)])]
TWOLOOP_S = [se_line(4, [(1, 4), (2, 3)]), se_line(4, [(1, 3), (2, 4)])]

def photon_dens(nloop):
    return [K1, K2][:nloop]

def to_integrals(dens_poly, nloop):
    """dict (moms tuple) -> scalar poly  ->  dict index-tuple(5) -> fmpq_poly"""
    # scalar -> linear combination of A's (index 0..4) and constant: list of (idx or None, coef)
    SPA = [{0: fmpq(1, 2), 2: fmpq(-1, 2)}, {1: fmpq(1, 2), 3: fmpq(-1, 2)}, {0: fmpq(1)}, {4: fmpq(1, 2), 2: fmpq(-1, 2), 3: fmpq(-1, 2)}, {1: fmpq(1)}]
    out = {}
    pd = photon_dens(nloop)
    for moms, poly in dens_poly.items():
        base = [0] * 5
        for m in list(moms) + pd:
            base[DEN[m]] += 1
        for mono, c in poly.items():
            terms = {tuple(base): fmpq(1)}
            for v, e in enumerate(mono):
                for _ in range(e):
                    new = {}
                    for idx, cc in terms.items():
                        for a, ca in SPA[v].items():
                            l = list(idx); l[a] -= 1; l = tuple(l)
                            new[l] = new.get(l, 0) + cc * ca
                    terms = {k: v2 for k, v2 in new.items() if v2}
            for idx, cc in terms.items():
                w = out.get(idx, fmpq_poly([0])) + c * cc
                if w == 0:
                    out.pop(idx, None)
                else:
                    out[idx] = w
    return out

def Xproj(expr):
    """X(Gamma) = Phi_a - (d-1)^2 Psi ; returns dens->poly"""
    t = trace_terms(phi('a', expr))
    # Psi = tr[(P+1) gamma_mu (P+1) Gamma^mu] at q = 0
    ps = []
    for c, l in expr:
        for cu, u in UNITP:
            for cu2, u2 in UNITP:
                for c2, a, dn in expand_numerators(u + [('g', ('i', 'mu'))] + u2 + l):
                    ps.append((c * cu * cu2 * c2, a, dn))
    s = trace_terms(ps)
    w = (DP - 1) * (DP - 1)
    for k, v in s.items():
        padd(t.setdefault(k, {}), v, -w)
    return {k: v for k, v in t.items() if v}

def Sproj(expr):
    """tr[(P+1) Sigma]/4"""
    ps = []
    for c, l in expr:
        for cu, u in UNITP:
            for c2, a, dn in expand_numerators(u + l):
                ps.append((c * cu * c2 / 4, a, dn))
    return trace_terms(ps)

def ex(lines):
    return [(fmpq(1), l) for l in lines]

def delta_p(expr):
    """p.d/dp : S(P-K) -> - S P S"""
    return ins_vec(expr, ('v', P), lambda i, m: m[0])
