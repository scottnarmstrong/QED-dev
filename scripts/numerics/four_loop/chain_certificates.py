#!/usr/bin/env python3
"""Find rational primitives of (1-x) PiHat(x²/(1-x))^n for the QED-dev HPL checker.

Python 3.10+, standard library. Run with --write to regenerate ChainValues.lean.
The generator is not trusted. Only the Lean checker and the density identity justify a result.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm
from pathlib import Path
from textwrap import fill

# Laurent polynomials as {exponent: coefficient}. H = -log(1-x).
A = {0: F(-5,9), -1: F(-4,3), -2: F(4,3)}
B = {0: F(-1,3), -2: F(2), -3: F(-4,3)}
weight = {0: F(1), 1: F(-1)}

def tidy(p):
    return {k: c for k, c in p.items() if c}

def mul(p, q):
    out = defaultdict(F)
    for i, a in p.items():
        for j, b in q.items():
            out[i+j] += a*b
    return tidy(out)

def add(p, q, scale=1):
    out = defaultdict(F, p)
    for j, b in q.items():
        out[j] += b*scale
    return tidy(out)

def div1(p):
    """Divide a Laurent polynomial vanishing at 1 by (1-x)."""
    if not p:
        return {}
    q, c = {}, F()
    for j in range(min(p), max(p)+1):
        c += p.get(j, 0)
        q[j] = c
    assert not c and mul(q, weight) == p
    return tidy(q)

def primitive(n, polynomial=weight):
    # D[j] multiplies H^j/j! in the density. HPL(1^j;x) = H^j/j!.
    D, P, R = {}, {n+1: {}}, {}
    for j in reversed(range(n+1)):
        d = mul(polynomial, {0: F(comb(n,j)*factorial(j))})
        for a in [A]*(n-j) + [B]*j:
            d = mul(d, a)
        D[j] = d
        # P'_j + P_(j+1)/(1-x) + R_j/x = D_j. HPL(0,1^j;1) = zeta(j+1).
        f = add(d, div1(P[j+1]), -1)
        R[j] = f.pop(-1, F())
        p = {k+1: c/(k+1) for k, c in f.items()}
        p[0] = -sum(p.values())
        P[j] = tidy(p)
    assert not R[0]
    # Constant at zero after cancellation of all poles, computed with rational Taylor series.
    end, powers = {}, {0: F(1)}
    precision = max(-min(p) for p in P.values() if p)
    h = {k: F(1,k) for k in range(1, precision+1)}
    for j in range(n+1):
        end = add(end, mul(P[j], powers), F(1,factorial(j)))
        powers = {k: c for k,c in mul(powers,h).items() if k <= precision}
    assert all(i >= 0 for i in end)
    return D, P, R, -end.get(0, F())

def encode(p):
    m = max(0,-min(p))
    den = lcm(*(c.denominator for c in p.values()))
    ns = [int(p.get(k,0)*den) for k in range(-m,max(p)+1)]
    g = gcd(*ns)
    return F(g,den), [t//g for t in ns], m

def q(c):
    return f'⟨{c.numerator}, {c.denominator-1}⟩'

def word(letters):
    return '[' + ', '.join(letters) + ']'

def term(p,w):
    c, ns, m = encode(p)
    return f'⟨[(1, {q(c)})], {ns}, {m}, 0, 0, {w}⟩'

def rows(L):
    return ',\n'.join(fill(row, width=96, initial_indent='    ', subsequent_indent='      ',
                break_long_words=False, break_on_hyphens=False) for row in L)

def formula(const,R):
    terms = [(1,const,''), (3,R[1]/6,'π ^ 2'), (5,R[2],'zeta3'), (9,R.get(3,F())/90,'π ^ 4'),
             (7,R.get(4,0),'zeta5')]
    val, rhs = [], ''
    for i,c,s in sorted(terms):
        if not c:
            continue
        val.append(f'({i}, {q(c)})')
        rhs += (' - ' if c < 0 else ' + ') if rhs else ('-' if c < 0 else '')
        rhs += f'{abs(c.numerator)} / {c.denominator}' + (' * '+s if s else '')
    return word(val), fill(rhs, width=80, subsequent_indent='        ',break_long_words=False)

def block(n, *, regression=False):
    factor = "x ^ 2" if n==2 and not regression else "(1 - x)"
    D,P,R,c = primitive(n, {2:F(1)} if n==2 and not regression else weight)
    dens, prim = [], []
    for j in range(n+1):
        # For j=4 use HPL(1^3)*HPL(1)/4. Avoid a 24-term shuffle.
        ws = [] if not j else [word(['one']*min(3,j))] + (['[one]'] if j == 4 else [])
        dens.append(term(mul(D[j], {0:F(1,4) if j == 4 else F(1)}), word(ws)))
        prim.append(term(P[j],word(['one']*j)))
    for j in range(1,n+1):
        if R[j]:
            prim.append(term({0:R[j]},word(['zero']+['one']*j)))
    val,rhs = formula(c,R)
    lbl = 'six' if regression else {3:'eight',4:'ten',2:'heavyLead'}[n]
    return f"""
/-- Certificate for {n} one-loop vacuum polarizations. -/
def {lbl}Cert : HplCert where
  density := [
{rows(dens)}]
  prim := [
{rows(prim)}]
  value := {val}

theorem {lbl}Cert_check : {lbl}Cert.check = true := by decide +kernel

theorem {lbl}Cert_density {{x : ℝ}} (hx : x ∈ Ioo (0 : ℝ) 1) :
    {factor} * piHat (x ^ 2 / (1 - x)) ^ {n} = hplCertDensity {lbl}Cert.density x := by
  have h0 := hx.1.ne'
  rw [piHat_photonVar hx]
  simp only [piHatX, {lbl}Cert]
  hpl_cert_dens
  simp only [hpl_one hx, hpl_one_one hx{', hpl_one_one_one hx' if n>2 else ''}]
  field_simp
  ring

/-- Exact scalar value with integrability. The regulated graph identity is separate. -/
theorem {lbl}_chain_value :
    IntervalIntegrable (fun x : ℝ => {factor} * piHat (x ^ 2 / (1 - x)) ^ {n}) volume 0 1 ∧
    (∫ x in (0 : ℝ)..1, {factor} * piHat (x ^ 2 / (1 - x)) ^ {n}) =
        {rhs} := by
  obtain ⟨hi, h⟩ := {lbl}Cert.integral_eq {lbl}Cert_check
    (f := fun x => {factor} * piHat (x ^ 2 / (1 - x)) ^ {n}) fun _ => {lbl}Cert_density
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine h.trans ?_
  simp only [{lbl}Cert]
  hpl_cert_simp
  ring
"""

header = """/-
Released under Apache 2.0. Generated by chain_certificates.py.
-/
module

public import QED.Chain.VPChainPiHat
public import QED.Polylog.HPLCert
import QED.Polylog.HPLLowWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equal-mass vacuum-polarization chains at fourth and fifth loop order

The first two results concern the single-chain I(a) at each order.
The third, with weight x², is the leading moment for a heavy flavour in eighth-order I(a).
No identification with the corresponding Wick sums is assumed or asserted.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.Polylog.HPL QED.Chain

namespace QED.ChainPilot

open Letter
"""

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    for n in range(1,5):
        D,P,R,c = primitive(n)
        print(n,c, '+', ' + '.join(f'{r} zeta({k+1})' for k,r in sorted(R.items()) if r))
    six = Path(__file__).with_name('SixValue.lean')
    six_header = header[:header.index('/-!')] + '/-! # Scalar regression at three loops -/\n\n' + header[header.index('@[expose]'):]
    six_code = six_header + block(2, regression=True) + '\nend QED.ChainPilot\n\nend\n'
    if args.write:
        six.write_text(six_code, encoding='utf-8')
    else:
        assert six.read_text(encoding='utf-8') == six_code
    path = Path(__file__).with_name('ChainValues.lean')
    code = header+block(3)+block(4)+block(2)+'\nend QED.ChainPilot\n\nend\n'
    if args.write:
        path.write_text(code,encoding='utf-8')
    else:
        assert path.read_text(encoding='utf-8') == code
        print("Certificate source is reproducible.")
