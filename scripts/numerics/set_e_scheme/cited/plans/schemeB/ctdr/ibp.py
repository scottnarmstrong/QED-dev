"""Own Laporta reduction at a fixed rational d (exact fmpq). Family: L loops, external P with P^2 = 1.
Propagator j: (sum_a c[j][a] k_a + c[j][L] P)^2 - msq[j]."""
from flint import fmpq, fmpq_mat
import itertools, sympy

class Family:
    def __init__(self, L, c, msq, d):
        self.L, self.c, self.msq, self.d = L, c, msq, fmpq(d)
        self.n = len(c)
        # scalar products: (a,b) a<=b<L loop-loop, (a,L) loop-P
        self.sps = [(a, b) for a in range(L) for b in range(a, L)] + [(a, L) for a in range(L)]
        assert len(self.sps) == self.n
        # A_j = sum_s M[j][s] sp_s + const_j
        M = []; const = []
        for j in range(self.n):
            row = []
            for (a, b) in self.sps:
                x = self.c[j][a] * self.c[j][b] * (1 if a == b else 2)
                row.append(fmpq(x))
            M.append(row)
            const.append(fmpq(self.c[j][L] ** 2 - self.msq[j]))
        Mi = fmpq_mat(M).inv()
        # sp_s = sum_j Mi[s][j] (A_j - const_j)
        self.spA = []
        for s in range(self.n):
            lin = {j: Mi[s, j] for j in range(self.n) if Mi[s, j] != 0}
            cst = -sum((Mi[s, j] * const[j] for j in range(self.n)), fmpq(0))
            self.spA.append((lin, cst))
        self.zero_cache = {}

    def vdot(self, u, v):
        """u, v coefficient vectors over (k_0..k_{L-1}, P): -> (lin in A, const)"""
        lin = {}; cst = fmpq(0)
        L = self.L
        for a in range(L + 1):
            for b in range(L + 1):
                x = u[a] * v[b]
                if not x:
                    continue
                if a == L and b == L:
                    cst += x
                    continue
                s = self.sps.index((min(a, b), max(a, b)))
                l, c0 = self.spA[s]
                for j, y in l.items():
                    lin[j] = lin.get(j, 0) + x * y
                cst += x * c0
        return lin, cst

    def is_zero_sector(self, mask):
        if mask in self.zero_cache:
            return self.zero_cache[mask]
        lines = [j for j in range(self.n) if mask >> j & 1]
        x = sympy.symbols('x0:%d' % self.n)
        L = self.L
        # sum x_j ((c_j.k + c_jP P)^2 - m^2) = k^T A k + 2 B.k + C  (Minkowski; signature only rescales F by sign)
        A = sympy.zeros(L, L); B = sympy.zeros(L, 1); C = 0
        for j in lines:
            cj = self.c[j]
            for a in range(L):
                for b in range(L):
                    A[a, b] += x[j] * cj[a] * cj[b]
                B[a] += x[j] * cj[a] * cj[L]
            C += x[j] * (cj[L] ** 2 - self.msq[j])
        U = sympy.expand(A.det())
        if U == 0:
            self.zero_cache[mask] = True
            return True
        F = sympy.expand(sympy.cancel(U * (C - (B.T * A.inv() * B)[0, 0])))
        G = sympy.Poly(U + F, *[x[j] for j in lines])
        mons = G.monoms()
        if len(mons) < 2:
            z = True
        else:
            v0 = mons[0]
            rk = sympy.Matrix([[m[i] - v0[i] for i in range(len(lines))] for m in mons[1:]]).rank()
            z = rk < len(lines)
        self.zero_cache[mask] = z
        return z

    def sector(self, idx):
        return sum(1 << j for j in range(self.n) if idx[j] > 0)

    def iszero(self, idx):
        m = self.sector(idx)
        return self.is_zero_sector(m)

    def key(self, idx):
        t = sum(1 for v in idx if v > 0)
        r = sum(v for v in idx if v > 0)
        s = -sum(v for v in idx if v < 0)
        return (t, self.sector(idx), r, s, tuple(idx))

    def ibps(self, seed):
        """6-ish identities for the seed: list of dict idx->coef"""
        L = self.L; n = self.n; d = self.d
        out = []
        for i in range(L):
            for vv in range(L + 1):
                v = [0] * (L + 1); v[vv] = 1
                eq = {}
                def add(idx, c):
                    idx = tuple(idx)
                    if c == 0 or self.iszero(idx):
                        return
                    w = eq.get(idx, 0) + c
                    if w == 0:
                        eq.pop(idx, None)
                    else:
                        eq[idx] = w
                if vv == i:
                    add(seed, d)
                for j in range(n):
                    if seed[j] == 0 or self.c[j][i] == 0:
                        continue
                    # v . dA_j/dk_i = 2 c_{j,i} v.mom_j
                    lin, cst = self.vdot(v, self.c[j])
                    f = -seed[j] * 2 * self.c[j][i]
                    base = list(seed); base[j] += 1
                    if cst:
                        add(base, f * cst)
                    for l, y in lin.items():
                        b2 = list(base); b2[l] -= 1
                        add(b2, f * y)
                if eq:
                    out.append(eq)
        return out

    def reduce(self, targets, rext=1, sext=1):
        """targets: iterable of index tuples. Returns (rules applied function, masters)."""
        targets = [tuple(t) for t in targets if not self.iszero(t)]
        sectors = {}
        for t in targets:
            m = self.sector(t)
            r = sum(v for v in t if v > 0) - bin(m).count('1')
            s = -sum(v for v in t if v < 0)
            R, S = sectors.get(m, (0, 0))
            sectors[m] = (max(R, r), max(S, s))
        # close under subsectors
        allsec = {}
        for m, (R, S) in sectors.items():
            sub = m
            while True:
                if not self.is_zero_sector(sub):
                    R0, S0 = allsec.get(sub, (0, 0))
                    extra = bin(m).count('1') - bin(sub).count('1')
                    allsec[sub] = (max(R0, R), max(S0, S + extra))
                if sub == 0:
                    break
                sub = (sub - 1) & m
        seeds = []
        for m, (R, S) in allsec.items():
            on = [j for j in range(self.n) if m >> j & 1]
            off = [j for j in range(self.n) if not m >> j & 1]
            for r in range(R + rext + 1):
                for comp in itertools.product(range(r + 1), repeat=len(on)):
                    if sum(comp) != r:
                        continue
                    for s in range(S + sext + 1):
                        for comp2 in itertools.product(range(s + 1), repeat=len(off)):
                            if sum(comp2) != s:
                                continue
                            idx = [0] * self.n
                            for j, e in zip(on, comp):
                                idx[j] = 1 + e
                            for j, e in zip(off, comp2):
                                idx[j] = -e
                            seeds.append(tuple(idx))
        seeds.sort(key=self.key)
        rules = {}
        key = self.key
        def red(eq):
            # fully reduce eq using rules (rules are in terms of lower integrals only after back substitution later)
            eq = dict(eq)
            while True:
                hit = [k for k in eq if k in rules]
                if not hit:
                    return eq
                for k in hit:
                    c = eq.pop(k, None)
                    if c is None:
                        continue
                    for k2, c2 in rules[k].items():
                        w = eq.get(k2, 0) + c * c2
                        if w == 0:
                            eq.pop(k2, None)
                        else:
                            eq[k2] = w
        for sd in seeds:
            for eq in self.ibps(sd):
                eq = red(eq)
                if not eq:
                    continue
                piv = max(eq, key=key)
                c = eq.pop(piv)
                rule = {k: -v / c for k, v in eq.items()}
                # keep rules fully reduced w.r.t. lower pivots: rule entries are lower than piv; substitute existing rules
                rule = red(rule)
                rules[piv] = rule
        # final: rules may reference integrals that later became pivots -> resolve recursively
        memo = {}
        def resolve(k):
            if k in memo:
                return memo[k]
            if k not in rules:
                memo[k] = {k: fmpq(1)}
                return memo[k]
            out = {}
            for k2, c2 in rules[k].items():
                for k3, c3 in resolve(k2).items():
                    w = out.get(k3, 0) + c2 * c3
                    if w == 0:
                        out.pop(k3, None)
                    else:
                        out[k3] = w
            memo[k] = out
            return out
        res = {t: resolve(t) for t in targets}
        return res, len(seeds), len(rules)
