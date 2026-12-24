"""Pieces of scan.py (lead / os / fw parts, sharp exponents, soft lifts, insertion prefactors) as lazy exact series on a ray.
Used here for PROVED lower bounds of the t-order of every single piece (lo()), i.e. the combinatorial order bound."""
import sys, pickle
from fractions import Fraction as Fr
from en import *
GX = '../gx'
class Family:
    def __init__(s, x):
        s.D = pickle.load(open(GX+'/fam_%s.pkl' % x, 'rb')); s.x = x
        s.f = Fam(s.D['f']); s.nu = s.D['f']['nu']; s.L = s.D['L']
        s.fI = Fam(s.D['fI']) if 'fI' in s.D else None
        s.els = s.D['els']; s.SEL = s.D['SEL']; s.AB = s.D.get('AB')
        s.forests = s.D['forests']
    def blocks(s, F):
        bl = [frozenset(s.L)]
        for k in F:
            st = set(s.els[k][1]); bl = [c for b in bl for c in (b & st, b-st) if c]
        return [tuple(sorted(b)) for b in bl]
    def shb(s, b, F):
        q = [k for k in F if s.els[k][0] == 'UV' and set(b) <= set(s.els[k][1])]
        return min(q, key=lambda k: len(s.els[k][1])) if q else None
def bpoly(dct, ln):
    """block polynomial (dict over sorted block lines) -> R polynomial"""
    r = {}
    for e, c in dct.items():
        v = [0]*len(VN)
        for a, l in zip(e, ln): v[l] = a
        r[tuple(v)] = fmpq(Fr(c).numerator, Fr(c).denominator)
    return R.from_dict(r)
def sbpoly(dct, ln):
    r = {}
    for (e, dp), c in dct.items():
        v = [0]*len(VN)
        for a, l in zip(e, ln): v[l] = a
        v[9] = dp; r[tuple(v)] = r.get(tuple(v), 0)+Fr(c)
    return R.from_dict({k: fmpq(v.numerator, v.denominator) for k, v in r.items() if v})
def tser(P, w): return fromP(P, [0]*9, w)
def ordP(P, w):
    return min(sum(int(e[i])*w[i] for i in range(9)) for e in P.to_dict())
def piece_bounds(G, F, w, ins=True):
    """lower bounds of the t-order of each non-flat piece of forest F at ray w (9-vector); returns list of (part, bound) and the class key data"""
    f = G.f; nu = G.nu; out = []
    u = [0]*9
    for k in F:
        for i, x in enumerate(G.els[k][2]): u[i] += x
    bl = G.blocks(F)
    lO = sum(ordP(bpoly(G.D['UF'][b][0], b), w) for b in bl)
    def expo_ord(spec):
        r = []
        for kind, b in spec:
            if kind == 'S': r.append(min(w[l] for l in b if l < 3))
            else:
                U_, F_ = G.D['UF'][b]; r.append(ordP(bpoly(F_, b), w)-ordP(bpoly(U_, b), w))
        return min(r)
    base = [('S' if G.shb(b, F) else 'F', b) for b in bl]
    parts = [('lead', base)]
    if G.SEL and G.SEL in F and ins:
        A = tuple(sorted(G.els[G.SEL][1]))
        parts += [('os', [('F' if b == A else k, b) for k, b in base]), ('fw', base)]
    # soft factor order (exact: polynomials)
    so = 0
    for b in bl:
        if any(G.els[k][0] == 'IR' and set(b) <= set(G.els[k][1]) for k in F) and not G.shb(b, F):
            q = G.D['SB'][b]; ln = q['ln']
            o = [ordP(sbpoly(q[z], ln), w) for z in ('N', 'U', 'lN', 'lU')]
            so += o[0]-q['m']*o[1]-o[2]+q['m']*o[3]
    # lead part: E on the curve (u, w)
    lead_lo = None
    for kind, spec in parts:
        if expo_ord(spec) < 0: continue          # flat
        if kind == 'lead':
            if lead_lo is None:
                E, U0 = f.EN(u, w); U0s = fromP(f.U0, u, w); j0 = U0s.jlo
                JE = 2*j0-sum(u[i]*nu[i] for i in range(9))
                inU = Level(U0s, j0); n0 = Inv(inU).n0
                raw = Levels(E, JE); lead_lo = raw.lo(0)+sum(w[i]*nu[i] for i in range(9))-2*n0
            out.append((kind, lead_lo+so))
        else:
            # insertion: cI = 2 * raw(fI, reduced forest, w2) * prod c_t^2 ; prefactors fw, rh
            g, q = G.AB; w2 = [0 if i in G.AB else z for i, z in enumerate(w)]
            u2 = [0]*9
            for k in F:
                if k == G.SEL: continue
                for i, x in enumerate(G.els[k][2]):
                    if i not in G.AB: u2[i] += x
            fI = G.fI; nuI = fI.fam['nu']
            E2, _ = fI.EN(u2, w2); U2 = fromP(fI.U0, u2, w2); j2 = U2.jlo
            JE2 = 2*j2-sum(u2[i]*nuI[i] for i in range(9)); inU2 = Level(U2, j2); n2 = Inv(inU2).n0
            tw = 2*sum(w2[t] for t in fI.fam['tads'])
            cI = Levels(E2, JE2).lo(0)+sum(w2[i]*nuI[i] for i in range(9))-2*n2+tw
            oU = min(w[g], w[q]); ox = w[q]-oU; bo = w[g]+2*w[q]-2*oU
            fw = bo-oU; rh = bo+ox
            out.append((kind, cI+(min(fw, rh) if kind == 'os' else fw)+so))
    return out, lO
