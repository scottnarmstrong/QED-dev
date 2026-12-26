#!/usr/bin/env python3
"""Propose an HPL certificate for the equal-mass one/two-loop VP product.

Only exact arithmetic on fractions is used. The checker in QED-dev verifies
the full derivative and both endpoint expansions. The code below does not
prove or assume the identification of a momentum-space vertex with this
scalar integral.
"""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import argparse
from chain_certificates import mul, add, tidy, div1, encode, word, q, rows


def lift(p, a, b):
    for _ in range(a):
        p = mul(p, {0: F(1), 1: F(-1)})
    for _ in range(b):
        p = mul(p, {0: F(1), 1: F(1)})
    return p


def flip(p):
    return {i: (-c if i % 2 else c) for i, c in p.items()}


class R:
    """A Laurent polynomial divided by (1-u)^a (1+u)^b."""
    def __init__(self, p=0, a=0, b=0):
        p = tidy(p if isinstance(p, dict) else {0: F(p)})
        if not p:
            a = b = 0
        while a and not sum(p.values()):
            p = div1(p)
            a -= 1
        while b and not sum(flip(p).values()):
            p = flip(div1(flip(p)))
            b -= 1
        self.p, self.a, self.b = p, a, b

    @staticmethod
    def of(s):
        return s if isinstance(s, R) else R(s)

    def __bool__(self):
        return bool(self.p)

    def __neg__(self):
        return R({i: -c for i, c in self.p.items()}, self.a, self.b)

    def __mul__(self, y):
        y = R.of(y)
        return R(mul(self.p, y.p), self.a+y.a, self.b+y.b)

    __rmul__ = __mul__

    def __add__(self, y):
        y = R.of(y)
        a, b = max(self.a, y.a), max(self.b, y.b)
        def extend(x):
            return lift(x.p, a-x.a, b-x.b)
        return R(add(extend(self), extend(y)), a, b)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __truediv__(self, n):
        return self * F(1, n)

    def __pow__(self, n):
        if n < 0:
            assert len(self.p) == 1 and not self.a and not self.b
            i, x = next(iter(self.p.items()))
            return R({i*n: x**n})
        z = R(1)
        for _ in range(n):
            z *= self
        return z

    def integrate(self):
        """Return a rational primitive and the three simple-pole residues."""
        x, P, S = self, R(), {}
        while x.a:
            c = sum(x.p.values()) / 2**x.b
            if x.a == 1:
                S['p'] = c
            else:
                P += R(c/(x.a-1), x.a-1)
            x -= R(c, x.a)
        while x.b:
            c = sum(flip(x.p).values())
            if x.b == 1:
                S['m'] = c
            else:
                P += R(-c/(x.b-1), 0, x.b-1)
            x -= R(c, 0, x.b)
        if -1 in x.p:
            S['z'] = x.p[-1]
        P += R({i+1: c/(i+1) for i,c in x.p.items() if i != -1})
        return P, S


def shuffle(x, y):
    if x == '' or y == '':
        yield x + y
    else:
        for w in shuffle(x[1:], y):
            yield x[0]+w
        for w in shuffle(x, y[1:]):
            yield y[0]+w


def expand(words):
    if not words:
        yield ''
    else:
        for w in expand(words[1:]):
            yield from shuffle(words[0], w)


def density():
    # z, p and m denote the HPL letters 0, 1 and -1.
    # H_z = log u, H_p = -log(1-u), H_m = log(1+u).
    # H_zp = Li_2(u), H_zm = -Li_2(-u), H_zz = log(u)^2 / 2.
    u, h, ell = R({1: F(1)}), R(1,0,1), R(1,1)
    d = (1-u)*h
    g = F(1,2) + d**2/3 - d**4/6
    f = d*(F(1,2)-d**2/6)
    rho = {
        (): d*(F(5,8)-3*d**2/8),
        ('z',): -(F(11,16)+11*d**2/24-7*d**4/48) + 3*f,
        ('z','m'): g,
        ('z','p'): -2*g,
        ('p',): 4*f,
        ('m',): -2*f,
        ('zp',): 4*g,
        ('zm',): -2*g,
    }
    # The inner vertex integral in the proof.
    t, a = 5*u**2+22*u+5, u**2+4*u+1
    A, B = t*h*ell/9, a*h**2/3
    kernel = {
        (1, ()): t*u**-1/9-F(5,18)+(1+u)**2*u**-1/3-F(1,12),
        (1, ('m',)): A*(u**2-u**-2),
        (1, ('z',)): -A*u**2,
        (1, ('zz',)): -B*u**2,
        (1, ('zm',)): B*(u**2-u**-2),
        (3, ()): -(4*u*h**2/3+B*u**2)/6,
    }
    out = defaultdict(R)
    for (k, words), t in kernel.items():
        for rr, z in rho.items():
            out[k, tuple(sorted(words+rr))] += 2*d*u**-1*t*z
    return {key: z for key,z in sorted(out.items()) if z}


def primitive(L):
    # Eliminate the rational factors by integration by parts in decreasing
    # word length. A simple pole prefixes one HPL letter.
    D, P = defaultdict(R), defaultdict(R)
    for (k, words), x in L.items():
        for w in expand(words):
            D[k,w] += x
    den = {'z': R({-1: F(1)}), 'p': R(1,1), 'm': R(1,0,1)}
    for j in range(max(len(w) for k,w in D), -1, -1):
        for k,w in sorted(D):
            if len(w) != j:
                continue
            x, residues = D[k,w].integrate()
            P[k,w] += x
            if w:
                D[k,w[1:]] -= x*den[w[0]]
            for a,c in residues.items():
                P[k,a+w] += c
    return {key: z for key,z in sorted(P.items()) if z}


def hpl(w):
    return word([{'z':'zero', 'p':'one', 'm':'negOne'}[a] for a in w])


def term(k, w, z):
    c, p, m = encode(z.p)
    if isinstance(w, str):
        tail = hpl(w)
    else:
        tail = word([hpl(t) for t in w])
    return f'⟨[({k}, {q(c)})], {p}, {m}, {z.a}, {z.b}, {tail}⟩'


def cert(L, P):
    dens = rows([term(k,w,z) for (k,w),z in L.items()])
    prim = rows([term(k,w,z) for (k,w),z in P.items()])
    # Values suggested by hplCertEnd on the proposed primitive. The
    # rational combinations and the endpoint identities are rechecked.
    return """/-
Released under Apache 2.0. Generated by mixed_scalar.py.
-/
module

public import QED.Polylog.HPLCert

@[expose] public section
open QED.Polylog.HPL Letter

namespace QED.ChainPilot.KS

""" + f"""def mixedCert : HplCert where
  density := [
{dens}]
  prim := [
{prim}]
  value := [(1, ⟨-36653,3599⟩), (3, ⟨470,242⟩), (5, ⟨-1561,1349⟩), (7, ⟨-175,17⟩),
    (9, ⟨-7,6074⟩), (11, ⟨-1664,134⟩), (12, ⟨208,404⟩), (15, ⟨-70,26⟩),
    (16, ⟨-208,404⟩), (18, ⟨5,8⟩)]

theorem mixedCert_check : mixedCert.check = true := by decide +kernel

end QED.ChainPilot.KS
end"""


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    L = density()
    P = primitive(L)
    print('Mixed chain:', len(L), 'terms;', sum(len(list(expand(w))) for (k,w) in L),
          'shuffles;', len(P), 'primitive terms')
    path = Path(__file__).with_name('MixedCert.lean')
    contents = cert(L,P) + "\n"
    if args.write:
        path.write_text(contents, encoding='utf-8')
    else:
        assert path.read_text(encoding='utf-8') == contents

