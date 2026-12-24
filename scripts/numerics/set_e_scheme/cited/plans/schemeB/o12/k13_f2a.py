"""O12: K1 and K3 on f2a (run inside a copy of sharp/ at b62da98): k13_f2a.py d
Setup = scan_j2.py 2a (letters C, E: one-soft photon 0 / 1 with the plain label lifts SB; D: the lifted label object fD,
128[(2,1,1)+(1,2,1)+(1,1,2)]; DC, DE: forests C, E on fD).
R_S for S in {C, CA, E, EB}: lead_S(rho_f) / lead(SB label lift of the soft block)  (as h3_scan2.py).
K1: R_S unchanged when ALL soft parameters are redrawn (4 draws); control: one hard parameter changed -> differs.
D type: D := IRel(f, (0,1), (3,4,5)) (both photons soft, all electron lines eikonal; as low_m.py).
R_D = lead_D(rho_f) / lead_D(fD). Every line of the reduced graph is soft for D, so K1 means: R_D is one constant at all
parameter points (and the scan uses coefficient 1, so R_D = 1 is required).  K3: R_DC = R_D and R_DE = R_D, with
R_DX = lead_{D,X}(rho_f) / lead_{D,X}(fD)."""
import sys, os, random
sys.path.insert(0, ".")
d = sys.argv[1]
os.environ['DIMD'] = d
sys.argv = ['scan_j2.py', '2a', '1', '0/1']
src = open('scan_j2.py').read().split("if __name__=='__main__':")[0]
exec(src)
import forest as FR
el = e
al0 = f0.eng([0] * 9, 1)[3]
Dl = FR.IRel(f0, (0, 1), (3, 4, 5)); Dl.name = 'D'
def lead(F_, t, mu):
    rr, al, _ = forest.raw(F_, t, [0] * 9, 1, 2 + 2 * len(t), tuple(mu))
    if rr is None:
        return None
    a = [z * m % P for z, m in zip(al0, mu)]
    v = rr[1][0]
    for q in F_.tads:
        v = v * pow(a[q], 2, P) % P
    return rr[0], v, a
def softlines(t):
    s = set()
    for b in blocks(f0, t):
        if any(z.kind == 'IR' and b <= z.set for z in t) and not shb(b, t):
            s |= set(b)
    return s
def R1(names, mu):
    t = tuple(el[c] for c in names)
    r = lead(f0, t, mu)
    if r is None:
        return None
    o, v, a = r
    for b in blocks(f0, t):
        if any(z.kind == 'IR' and b <= z.set for z in t) and not shb(b, t):
            q = SB[tuple(sorted(b))]; w0 = [0] * 9
            l = pser(q['lN'], q['ln'], w0, a)[1][0]; u = pser(q['lU'], q['ln'], w0, a)[1][0]
            v = v * inv(l) % P * pow(u, q['m'], P) % P
    return o, v
def RD(extra, mu):
    t = (Dl,) + tuple(el[c] for c in extra)
    r1 = lead(f0, t, mu); r2 = lead(fD, t, mu)
    if r1 is None or r2 is None:
        return (None if r1 is None else r1[0]), (None if r2 is None else r2[0]), None
    return r1[0], r2[0], r1[1] * inv(r2[1]) % P
print('f2a d', d, 'lines', f0.L, 'tads', f0.tads, {k: (v.kind, tuple(sorted(v.set))) for k, v in el.items()}, 'D', tuple(sorted(Dl.set)))
rg = random.Random(11)
for n in ('C', 'CA', 'E', 'EB'):
    t = tuple(el[c] for c in n); sl = softlines(t); hard = [l for l in f0.L if l not in sl]
    base = [rg.randrange(2, 50) for _ in range(9)]
    r0 = R1(n, base)
    if r0 is None:
        print('  %-3s leading coefficient zero' % n); continue
    ok = []
    for _ in range(4):
        mu = list(base)
        for l in sl:
            mu[l] = rg.randrange(2, 10 ** 6)
        ok.append(R1(n, mu)[1] == r0[1])
    mu = list(base); mu[hard[0]] += 1; ctrl = R1(n, mu)[1] != r0[1]
    print('  %-3s order %d soft lines %s  K1: %s   control (hard line %d changed -> differs): %s' % (n, r0[0], sorted(sl), all(ok), hard[0], ctrl))
vals = {}
for ex_ in ((), ('C',), ('E',)):
    rs = []
    for _ in range(5):
        mu = [rg.randrange(2, 10 ** 6) for _ in range(9)]
        rs.append(RD(ex_, mu))
    nm = 'D' + ''.join(ex_)
    vals[nm] = rs
    v0 = rs[0][2]
    print('  %-4s orders rho_f %s fD %s ; R = lead(rho_f)/lead(fD) constant over 5 random points: %s ; R = 1: %s ; R mod p = %s' % (
        nm, rs[0][0], rs[0][1], all(r[2] == v0 for r in rs), v0 == 1, v0))
print('  K3: R_DC = R_D:', vals['DC'][0][2] == vals['D'][0][2], '  R_DE = R_D:', vals['DE'][0][2] == vals['D'][0][2])
# control: the D label object with one label removed or with a wrong coefficient must fail
for lab, ND2 in (('without (1,1,2)', [((1, 1, 0) + l + (0, 0, 0), (128,)) for l in ((2, 1, 1), (1, 2, 1))]),
                 ('(1,1,2) with 129', [((1, 1, 0) + l + (0, 0, 0), (128 if l != (1, 1, 2) else 129,)) for l in ((2, 1, 1), (1, 2, 1), (1, 1, 2))])):
    fD2 = lift('2aDc', ND2, V, m2, nu_); fD2.x = '2a'; fD2.L = list(f0.L)
    rs = []
    for _ in range(3):
        mu = [rg.randrange(2, 10 ** 6) for _ in range(9)]
        r1 = lead(f0, (Dl,), mu); r2 = lead(fD2, (Dl,), mu)
        rs.append(None if (r1 is None or r2 is None or r1[0] != r2[0]) else r1[1] * inv(r2[1]) % P)
    print('  control D label', lab, ': R values', rs, '-> K1 with R = 1 fails:', not all(r == 1 for r in rs))
