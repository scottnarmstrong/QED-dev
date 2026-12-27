#!/usr/bin/env python3
"""The start of the group III integration at T = 4: the generator of two Lean files, and the finite tests in Python.

usage: start_four.py SYSTEM COLUMNS kernel        writes CentreKernelData.lean to the standard output
       start_four.py SYSTEM COLUMNS numbers       writes CentreNumbers.lean to the standard output
       start_four.py SYSTEM COLUMNS check         all tests of the start, and the same tests on changed lists

SYSTEM   pickle, dict with the final system: 'am'[i][j] (numerators, lists of integers, lowest power first), 'ak'[i] (integer
         factors) and 'ae'[i] (powers of T, T-1, T-2, T-4, T-16) of the denominators, i, j < 50
COLUMNS  pickle, dict with 'discs'[4]['sol'][c][i] = integer coefficients of z^k, T = 4 + 7 z / 4, for the columns c < 26 and the
         functions i < 51, 'discs'[4]['W'] = weights of the way up (51), 'discs'['4down']['W'] = weights of the way down (50)
Only the standard library is used. Lean does not trust this script: all numbers are tested in the kernel.
"""
import pickle
import sys
import textwrap
from fractions import Fraction
from math import gcd, lcm

ORDER, Q, UNIT, RATE = 6, 4, 1000, 4.0   # order of the start, start at z = 1/Q, unit of the growth, 1/RATE = damping of the weights
POINTS = [0, 1, 2, 4, 16]
FACTORS = [[-p, 1] if p else [0, 1] for p in POINTS]
SCALE = 25564363440                      # common denominator of the residue at T = 4
SHIFT = [2 if i in (0, 50) else 0 for i in range(51)]

HEAD = """/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
"""


# --- the system, and the bounds of QED/Quadrature/ComplexPanelData.lean for real centres

def ceil(a, b):
    return -(-a // b)


def deg(den):
    return sum(len(f) - 1 for f in den)


def rows(D, free):
    """Rows (denominator factors, entries); without the factors T - 4 if `free`."""
    out = []
    for i in range(50):
        den = [f for p, f, e in zip(POINTS, FACTORS, D['ae'][i]) for _ in range(0 if free and p == 4 else e)]
        top = max([len(l) for l in D['am'][i]] + [1])
        pad = [1] + [0] * max(0, top - 1 - deg(den))
        out.append(([[D['ak'][i]], pad] + den, [(j, list(l)) for j, l in enumerate(D['am'][i]) if l]))
    den = [[3], [0, 1], [0, 1]] + ([] if free else [[-4, 1]])
    return out + [(den, [(0, [-8, -2, 1]), (50, [0, -6])])]


def coefs(al, et, m, l, d):
    """Coefficients in z of m^d l((al + et z)/m)."""
    if not l:
        return []
    h = coefs(al, et, m, l[1:], max(d - 1, 0))
    u, out = l[0] * m ** d, []
    for b in h:
        out.append(u + al * b)
        u = et * b
    return out + [u]


def upsum(l):
    return sum(2 * abs(x) for x in l)


def lowsum(l):
    return max(0, 10 * abs(l[0]) - 5 * upsum(l[1:]))


def times(a, b):
    """Product of integer polynomials by packing."""
    if not a or not b:
        return []
    w = max(map(abs, a)).bit_length() + max(map(abs, b)).bit_length() + min(len(a), len(b)).bit_length() + 2
    x = sum(c << (w * i) for i, c in enumerate(a)) * sum(c << (w * i) for i, c in enumerate(b))
    out, h, mask = [], 1 << (w - 1), (1 << w) - 1
    for _ in range(len(a) + len(b) - 1):
        r = ((x + h) & mask) - h
        out.append(r)
        x = (x - r) >> w
    return out


class Start:
    def __init__(self, D, C):
        self.D, self.sol = D, C['discs'][4]['sol']
        self.up, self.down = C['discs'][4]['W'], C['discs']['4down']['W']
        self.full, self.free = rows(D, False), rows(D, True)
        self.pole = [D['ae'][i][3] for i in range(50)] + [1]
        self.low = []
        for den, _ in self.free:
            p = 1
            for f in den:
                p *= lowsum(coefs(16 * Q, 7, 4 * Q, f, len(f) - 1))
            assert p > 0
            self.low.append(p)
        self.kernel()

    # --- the residue at T = 4
    def kernel(self):
        self.res = []
        for i in range(1, 50):
            e = self.D['ae'][i]
            d = self.D['ak'][i]
            for p, k in zip(POINTS, e):
                d *= (4 - p) ** k if p != 4 else 1
            r = [Fraction(SCALE * sum(c * 4 ** k for k, c in enumerate(self.D['am'][i][j])) if e[3] else 0, d) for j in range(1, 50)]
            assert e[3] < 2 and all(x.denominator == 1 for x in r)
            self.res.append([int(x) for x in r])
        A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(49)] for i, r in enumerate(self.res)]
        self.piv, k = [], 0
        for c in range(49):
            r = next((r for r in range(k, 49) if A[r][c]), None)
            if r is None:
                continue
            A[k], A[r] = A[r], A[k]
            x = A[k][c]
            A[k] = [y / x for y in A[k]]
            for r in range(49):
                if r != k and A[r][c]:
                    f = A[r][c]
                    A[r] = [y - f * z for y, z in zip(A[r], A[k])]
            self.piv.append(c)
            k += 1
        self.cols = [c for c in range(49) if c not in self.piv]
        self.pivots = [lcm(*(x.denominator for x in A[r][49:])) for r in range(k)]
        self.elim = [[int(x * d) for x in A[r][49:]] for r, d in zip(range(k), self.pivots)]

    def head(self, c, i):
        return (self.sol[c][i] or [0])[0]

    def matrix(self):
        """The values at T = 4 modulo the first odd prime for which they have an inverse, and the inverse."""
        for p in (x for x in range(3, 2000, 2) if all(x % y for y in range(3, int(x ** .5) + 1, 2))):
            A = [[self.head(c, s + 1) % p for c in range(24)] for s in self.cols]
            M = [r + [int(i == j) for j in range(24)] for i, r in enumerate(A)]
            for c in range(24):
                r = next((r for r in range(c, 24) if M[r][c] % p), None)
                if r is None:
                    break
                M[c], M[r] = M[r], M[c]
                x = pow(M[c][c], -1, p)
                M[c] = [y * x % p for y in M[c]]
                for r in range(24):
                    if r != c:
                        f = M[r][c]
                        M[r] = [(a - f * b) % p for a, b in zip(M[r], M[c])]
            else:
                return p, A, [r[24:] for r in M]
        raise ValueError('no prime')

    # --- the growth for |z| <= 1/Q
    def factor(self, i):
        if i == 0:
            return Fraction(64 * Q, 343)
        return Fraction(4 * Q, 7) if self.pole[i] else Fraction(1)

    def weights(self):
        """Weights u with C u < RATE u for the matrix C of the bounds, by a geometric series."""
        C = [[(SHIFT[i] if i == j else 0) + 0.0 for j in range(51)] for i in range(51)]
        for i, (den, ent) in enumerate(self.free):
            for j, l in ent:
                b = Fraction(14 * upsum(coefs(16 * Q, 7, 4 * Q, l, deg(den))) * 10 ** len(den), 16 * Q * self.low[i])
                C[i][j] += float(self.factor(i) * b)
        v = [max(a, b) / Q ** s for a, b, s in zip(self.up, self.down + [0], SHIFT)]
        w = v[:]
        for _ in range(3000):
            v = [sum(x * y for x, y in zip(r, v) if x) / RATE for r in C]
            w = [x + y for x, y in zip(w, v)]
            if all(x <= 1e-7 * y for x, y in zip(v, w)):
                break
        u = [int(x * 2 ** 12 / min(w)) + 1 for x in w]
        G, K = [], 0
        for i, (den, ent) in enumerate(self.free):
            s = sum(upsum(coefs(16 * Q, 7, 4 * Q, l, deg(den))) * u[j] for j, l in ent)
            g = ceil(14 * s * 10 ** len(den) * UNIT, 4 * u[i] * 4 * Q * self.low[i])
            G.append(g)
            K = max(K, ceil(14 * UNIT + 4 * Q * g, 7) if i == 50 else ceil(686 * UNIT + 64 * Q * g, 343) if i == 0
                    else ceil(4 * Q * g, 7) if self.pole[i] else g)
        assert K < ORDER * UNIT
        return u, G, K

    # --- the residuals of a column
    def residual(self, sol, i):
        den, ent = self.full[i]
        d, E = deg(den), [1]
        for f in den:
            E = times(E, coefs(16, 7, 4, f, len(f) - 1))
        R = [4 * x for x in times(E, [k * c for k, c in enumerate(sol[i])][1:] or [0])]
        for j, l in ent:
            q = times([7 * x for x in coefs(16, 7, 4, l, d)], sol[j])
            R += [0] * (len(q) - len(R))
            for k, x in enumerate(q):
                R[k] -= x
        return R

    def lowest(self, i):
        """The number of the coefficients of the residual that have to be zero."""
        return ORDER - SHIFT[i] + self.pole[i] - 1

    def error(self, i, e, u):
        """The bound of the residual of the row i, in units of the column."""
        den = self.free[i][0]
        return ceil(2 ** (e + 1) * Q * 4 ** self.pole[i] * 10 ** len(den) * (4 * Q) ** deg(den),
                    (Q - 1) * 7 ** self.pole[i] * u[i] * 4 ** (deg(self.full[i][0]) + 1) * self.low[i])

    def bits(self, sol, i):
        return max(max(map(abs, self.residual(sol, i))) - 1, 0).bit_length()

    def column(self, sol, u):
        """The number d of the column, or None if a low coefficient is not zero."""
        d = 0
        for i in range(51):
            if any(self.residual(sol, i)[:self.lowest(i)]):
                return None
            d = max(d, self.error(i, self.bits(sol, i), u))
        return d

    def factors(self, u):
        return [max(ceil(u[i] * Q ** SHIFT[i], v[i]) for i in range(len(v))) for v in (self.up, self.down)]


# --- Lean text

def z(x):
    return str(x) if abs(x) < 10 ** 9 else hex(x)


def par(items):
    return textwrap.fill('[' + ', '.join(items) + ']', 98, initial_indent='  ', subsequent_indent='   ',
                         break_long_words=False, break_on_hyphens=False)


def table(M):
    return par('[' + ', '.join(map(z, r)) + ']' for r in M)


def trim(r):
    r = list(r)
    while r and r[-1] == 0:
        r.pop()
    return r


def lean_kernel(S):
    return f"""{HEAD}
public import QED.FourLoop.SetThree.Num.CentreData
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.NormNum

/-!
# The kernel of the residue at `T = 4`

The residue at `T = 4` has rank `25`. A vector in its kernel is determined by the entries with the
numbers in `freeCols`: the products of the rows `elim` with the residue have one entry different
from zero in the columns `pivCols`.
-/

@[expose] public section

open QED.Quadrature

namespace QED.FourLoop.SetThree.Num.Final

/-- The columns that determine a vector in the kernel. -/
def freeCols : List ℕ :=
{par(map(str, S.cols))}

/-- The other columns. -/
def pivCols : List ℕ :=
{par(map(str, S.piv))}

/-- The factors of the elimination. -/
def elim : List (List ℤ) :=
{table(map(trim, S.elim))}

/-- The pivots. -/
def pivots : List ℤ :=
{par(map(z, S.pivots))}

/-- The test of one row of the elimination. -/
def ElimRow (r : ℕ) : Prop := pivots.getD r 0 ≠ 0 ∧ ∀ s < 25,
  (ListMatrix.rowMul (elim.getD r []) resFour).getD (pivCols.getD s 0) 0 =
    if s = r then pivots.getD r 0 else 0

instance (r : ℕ) : Decidable (ElimRow r) := by unfold ElimRow; infer_instance

theorem elim_row : ∀ r < 25, ElimRow r := by decide +kernel

theorem cols_cover : ∀ j < 49, (∃ s < 25, pivCols.getD s 0 = j) ∨
    ∃ s < 24, freeCols.getD s 0 = j := by
  decide +kernel

theorem freeCols_lt : ∀ s < 24, freeCols.getD s 0 < 49 := by decide +kernel

theorem pivCols_lt : ∀ s < 25, pivCols.getD s 0 < 49 := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
end
"""


def lean_numbers(S):
    p, A, B = S.matrix()
    u, G, K = S.weights()
    up, down = S.factors(u)
    return f"""{HEAD}
public import QED.FourLoop.SetThree.Num.CentreColumns
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.NormNum.Prime

/-!
# The numbers of the start at `T = 4`

* `headMat`, `headInv`: the values of the columns `0, ..., 23` at `T = 4` modulo the prime number
  `headPrime`, and the inverse matrix.
* `startWt`: the weights for the segment `|z| ≤ 1 / {Q}`; `startGr`: the growth of the rows. The
  growth of the system is at most `startK / {UNIT}`, smaller than `{ORDER}`.
* `startUp`, `startDown`: the factors between these weights and the weights of the two paths.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.Final

/-- The prime number. -/
def headPrime : ℕ := {p}

/-- The values of the columns modulo the prime number. -/
def headMat : List (List ℤ) :=
{table(A)}

/-- The inverse matrix modulo the prime number. -/
def headInv : List (List ℤ) :=
{table(B)}

/-- The weights near `T = 4`. -/
def startWt : List ℕ :=
{par(map(z, u))}

/-- The growth of the rows, in units of `1 / {UNIT}`. -/
def startGr : List ℕ :=
{par(map(z, G))}

/-- The growth of the system, in units of `1 / {UNIT}`. -/
def startK : ℕ := {K}

/-- The factor for the weights of the path upwards. -/
def startUp : ℕ := {up}

/-- The factor for the weights of the path downwards. -/
def startDown : ℕ := {down}

theorem headPrime_prime : headPrime.Prime := by rw [headPrime]; norm_num

theorem head_inverse : ∀ s < 24, ∀ t < 24, (∑ c ∈ Finset.range 24,
    (headMat.getD s []).getD c 0 * (headInv.getD c []).getD t 0) % headPrime =
      if s = t then 1 else 0 := by
  decide +kernel

theorem start_grow : ∀ i < 51, growStart {Q} startWt startGr {UNIT} startK i = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.Final
end
"""


def check(S):
    p, A, B = S.matrix()
    unit = lambda A, B: all((sum(A[s][c] * B[c][t] for c in range(24)) - (s == t)) % p == 0 for s in range(24) for t in range(24))
    assert unit(A, B) and all(S.head(24, i) == 0 for i in range(1, 50)) and S.head(24, 0) != 0
    u, G, K = S.weights()
    lam = S.factors(u)
    d = [S.column(s, u) for s in S.sol]
    assert None not in d, d
    bound = [[ceil(L * x * UNIT, Q ** ORDER * (ORDER * UNIT - K)) for x in d] for L in lam]
    print('prime', p, ' growth', K, '/', UNIT, ' factors of the weights', lam)
    print('residuals of the columns', d)
    print('start errors in units of the columns, up  ', bound[0])
    print('start errors in units of the columns, down', bound[1])
    # changed lists
    B2 = [r[:] for r in B]
    B2[3][5] = (B2[3][5] + 1) % p
    assert not unit(A, B2)
    print('rejected: an entry of the inverse')
    # one coefficient, with the bounds E of the original column: orders below ORDER are exact, the others are rounded
    for c, name in ((5, 'a column'), (25, 'the vector')):
        E = [S.bits(S.sol[c], i) for i in range(51)]
        for k in (2, 50):
            i = next(i for i in range(1, 50) if len(S.sol[c][i]) > k)
            for b in range(400):
                sol = [f[:] for f in S.sol[c]]
                sol[i][k] += 1 << b
                if S.column(sol, u) is None or any(S.bits(sol, i) > e for i, e in enumerate(E)):
                    break
            else:
                raise AssertionError
            print('rejected: the coefficient of z^%d of %s, function %d, changed by 2^%d (smallest such power)' % (k, name, i, b))


if __name__ == '__main__':
    if len(sys.argv) != 4 or sys.argv[3] not in ('kernel', 'numbers', 'check'):
        sys.exit(__doc__)
    S = Start(*(pickle.load(open(f, 'rb')) for f in sys.argv[1:3]))
    if sys.argv[3] == 'check':
        check(S)
    else:
        sys.stdout.write((lean_kernel if sys.argv[3] == 'kernel' else lean_numbers)(S))
