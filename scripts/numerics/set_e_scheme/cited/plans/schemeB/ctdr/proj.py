"""F2(0) projector at first order in q (own derivation). Phi_X[Gamma] = Pi^{al be} d/dq^be tr[(p+1) X_{mu al} (p'+1) Gamma^mu],
p = P - q/2, p' = P + q/2, Pi = g - P P. Gamma given as expression (list of (coef, line)) in which the external vertex is
('g', ('i','mu')) and every S left of it (outgoing side) carries +q/2, right of it -q/2."""
from alg import *
P = (1, 0, 0)
gP = ('g', ('v', P)); gMU = ('g', ('i', 'mu')); gAL = ('g', ('i', 'al')); gBE = ('g', ('i', 'be'))
UNITP = [(fmpq(1), [gP]), (fmpq(1), [])]          # P-slash + 1

def subst(line, old, new):
    return [new if el == old else el for el in line]

def ext_pos(line):
    for i, el in enumerate(line):
        if el == gMU:
            return i
    return None

def dGamma(expr):
    """d/dq^be Gamma  (index be)"""
    out = []
    for c, line in expr:
        e = ext_pos(line)
        for i, el in enumerate(line):
            if el[0] == 'S':
                k = fmpq(1, 2) if i < e else fmpq(-1, 2)     # coefficient of q in the momentum
                out.append((-c * k, line[:i] + [el, gBE, el] + line[i + 1:]))
    return out

def Xlines(kind):
    """X_{mu al} as list of (coef, line, mode) ; mode 'idx' keeps Gamma's mu as index, 'P' contracts it with P"""
    if kind == 'a':
        return [(fmpq(1), [gMU, gAL], 'idx'), (fmpq(-1), [gAL, gMU], 'idx')]
    if kind == 'b':
        return [(fmpq(1), [gAL], 'P')]
    raise ValueError

def raw_terms(kind, G):
    """the three terms before the Pi contraction, as list of (coef, line) with indices al, be"""
    out = []
    for cx, X, mode in Xlines(kind):
        Gm = G if mode == 'idx' else [(c, subst(l, gMU, gP)) for c, l in G]
        dG = dGamma(G)
        dGm = dG if mode == 'idx' else [(c, subst(l, gMU, gP)) for c, l in dG]
        for cu, u in UNITP:
            for cg, g in Gm:
                out.append((-cx * cu * cg / 2, [gBE] + X + u + g))     # T1
                out.append((cx * cu * cg / 2, u + X + [gBE] + g))      # T2
            for cu2, u2 in UNITP:
                for cg, g in dGm:
                    out.append((cx * cu * cu2 * cg, u + X + u2 + g))  # T3
    return out

def pi_contract(terms):
    out = []
    for c, l in terms:
        out.append((c, subst(l, gBE, gAL)))
        out.append((-c, subst(subst(l, gBE, gP), gAL, gP)))
    return out

def phi(kind, G):
    """returns list of (coef fmpq, atoms, denominators)"""
    res = []
    for c, l in pi_contract(raw_terms(kind, G)):
        for c2, atoms, dn in expand_numerators(l):
            res.append((c * c2, atoms, dn))
    return res

def trace_terms(terms):
    """sum over terms of coef * trace(atoms) / prod(den): returns dict (dens sorted tuple) -> scalar poly"""
    out = {}
    for c, atoms, dn in terms:
        t = dict(trace_str(tuple(atoms)))
        if not t:
            continue
        key = tuple(sorted(dn))
        padd(out.setdefault(key, {}), t, fmpq_poly([c]))
    return {k: v for k, v in out.items() if v}

if __name__ == '__main__':
    # basis structures: gamma^mu ; P^mu (as unit Gamma with X contracted) ; q^mu
    for kind in 'ab':
        g = trace_terms(phi(kind, [(fmpq(1), [gMU])]))
        # P^mu structure: Gamma^mu = P^mu (no q dependence): replace mu by P in X
        Pterms = []
        for cx, X, mode in Xlines(kind):
            if mode == 'idx':
                X2 = subst(X, gMU, gP); fac = fmpq(1)
            else:
                X2 = X; fac = fmpq(1)        # P.P = 1
            for cu, u in UNITP:
                Pterms.append((-cx * cu * fac / 2, [gBE] + X2 + u))
                Pterms.append((cx * cu * fac / 2, u + X2 + [gBE]))
        Pt = []
        for c, l in pi_contract(Pterms):
            for c2, a, dn in expand_numerators(l):
                Pt.append((c * c2, a, dn))
        p = trace_terms(Pt)
        # q^mu structure: d/dq^be q^mu = delta: Pi^{al be} tr[(P+1) X_{be al} (P+1)]
        Qterms = []
        for cx, X, mode in Xlines(kind):
            X2 = subst(X, gMU, gBE) if mode == 'idx' else None
            if X2 is None:      # P_mu delta^mu_be -> P_be : X = gamma_al with P_be
                for cu, u in UNITP:
                    for cu2, u2 in UNITP:
                        Qterms.append((cx * cu * cu2, u + X + u2 + [('P_be',)]))
                continue
            for cu, u in UNITP:
                for cu2, u2 in UNITP:
                    Qterms.append((cx * cu * cu2, u + X2 + u2))
        Qt = []
        for c, l in Qterms:
            if ('P_be',) in l:
                l0 = [e for e in l if e != ('P_be',)]
                # Pi^{al be} P_be = 0 identically
                continue
            for c2, (cc, ll) in [(1, (c, subst(l, gBE, gAL))), (-1, (-c, subst(subst(l, gBE, gP), gAL, gP)))]:
                for c3, a, dn in expand_numerators(ll):
                    Qt.append((cc * c3, a, dn))
        q = trace_terms(Qt)
        print(kind, 'gamma:', g, ' P:', p, ' q:', q)
