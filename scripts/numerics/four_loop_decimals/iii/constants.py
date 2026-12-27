"""OUT/Constants.lean: integers near 2^330 c for the constants c of group III.

usage: constants.py
Everything is computed with exact rational intervals from the two series behind
QED.FourLoop.Quadrature.EtaCheck. The enclosures of QED.FourLoop.Quadrature.EtaCert (106 decimals) are used.
With a larger number of bits as argument the file would get its own checks of the five numbers.
"""
import sys
import paths
from fractions import Fraction as F
from math import factorial
sys.set_int_max_str_digits(0)
BITS=int(sys.argv[1]) if len(sys.argv)>1 else 330; 
def series(alt,k,m):
    p=[]
    for i in range(m):
        p=[a-b for a,b in zip(p+[0],[0]+p)] if alt else [0]+p
        p[0]+=2**i
    d=factorial(2*m)**(k+1); a=sum(t*(d//(i+1)**(k+1)) for i,t in enumerate(p))
    return F(a,d*2**m),F(a+d,d*2**m)
own=BITS>330
DIG=106 if not own else int((BITS+20)*0.30103)+4           # decimals of the enclosures that are used
B=DIG+2 if own else 108; M=384 if not own else int(B/0.30103)+25
T=[('hp','piSq','π ^ 2',True,1,'alt_eq basel',F(12)),('hz','z3','zeta3',True,2,'alt_eq (show series 2 zeta3 from hasSum_zeta3)',F(4,3)),
   ('hw','z5','zeta5',True,4,'alt_eq (show series 4 zeta5 from hasSum_zeta5)',F(16,15)),('hl','logTwo','log 2',False,0,'log_eq',F(1)),
   ('ha','liFour','Li 4 (1 / 2)',False,3,'half_eq 3',F(1))]
V={};checks=[]
for h,n,s,alt,k,pf,sc in T:
    a,c=series(alt,k,M); t=(a*10**B).__floor__(); assert t<a*10**B and c*10**B<t+1,n
    f=(sc*F(t,10**B)*10**DIG).__floor__(); g=-((-sc*F(t+1,10**B)*10**DIG).__floor__()); V[h]=(F(f,10**DIG),F(g,10**DIG))
    checks.append((h,n,s,pf,t,f,g))
mul=lambda x,y:(x[0]*y[0],x[1]*y[1])                       # positive numbers
def lin(c,ts):
    lo=hi=F(c)
    for q,x in ts: q=F(q); lo+=q*x[0 if q>0 else 1]; hi+=q*x[1 if q>0 else 0]
    return lo,hi
p,z,w,l,a=(V[h] for h in ('hp','hz','hw','hl','ha'))
pl=mul(p,l); l2=mul(l,l); l4=mul(l2,l2); pl2=mul(p,l2); pp=mul(p,p); pz=mul(p,z)
tot=lin(F(-101,64),[(F(20,3),a),(F(5,18),l4),(F(-5,18),pl2),(F(-22,3),pl),(F(-139,2160),pp),(F(103,72),pz),(F(23,6),p),(F(241,24),z),(F(-235,24),w)])
tot=(9216*tot[0],9216*tot[1]); one=(F(1,616),)*2
three=lin(0,[(F(3,8*616),z),(F(-1,4*616),pl)]); six=lin(0,[(F(1,8*2464),pl),(F(1,16*2464),z)])
N=[]
for n,x in zip(('total','startOne','startThree','startSix'),(tot,one,three,six)):
    y=(x[0]*2**BITS,x[1]*2**BITS); c=((y[0]+y[1])/2).__round__(); r=max(abs(y[0]-c),abs(y[1]-c)); assert r<1,(n,float(r)); N.append(c)
    print(n,'2^-BITS n =',float(F(c,2**BITS)),'error in units',float(r),file=sys.stderr)
def lit(n):
    s=str(n); sg='-' if s[0]=='-' else ''; s=s.lstrip('-')
    if len(sg+s)<=96: return '\n  '+sg+s
    c=[s[max(0,i-90):i] for i in range(len(s),0,-90)][::-1]    # n = ((c0 * 10^90 + c1) * 10^90 + ...)
    e=c[0]
    for i,x in enumerate(c[1:]): e=(f'({e})' if i else e)+f' * 10 ^ 90 +\n    {int(x)}'
    return '\n  '+(f'-({e})' if sg else e)
dec=lambda n:str(n)[:-DIG]+'.'+str(n)[-DIG:] if n>=10**DIG else '0.'+str(n).zfill(DIG)
o=[]; e=o.append
e(f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Polylog.Basic
import QED.FourLoop.Quadrature.Eta{'Check' if own else 'Cert'}
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Group III, decimals: the constants

Generated file. The numbers in the start conditions of the closed system and in the final formula
are combinations of `π ^ 2`, `log 2`, `ζ(3)`, `ζ(5)` and `Li 4 (1 / 2)`. Here each of them is
given as an integer divided by `2 ^ {BITS}`, with an error of at most `2 ^ (-{BITS})`:

* `total_near`: `3072 · 3 · a1SixSetE`;
* `startOne_near`, `startThree_near`, `startSix_near`: the three start values, without the factor
  `vertexNorm 4`.

The enclosures of the five numbers {'are checked here by the functions of' if own else 'come from'}
`QED.FourLoop.Quadrature.Eta{'Check' if own else 'Cert'}`, which the kernel evaluates.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.FourLoop.SetThree.Num.Constants
''')
if own:
    for h,n,s,pf,t,f,g in checks:
        w_=lambda x:str(x) if len(str(x))<90 else lit(x).strip()
        e(f'''private theorem {n} : ({f} / 10 ^ {DIG} : ℝ) ≤ {s} ∧
    {s} ≤ ({g} / 10 ^ {DIG} : ℝ) := by
  have h := QFT.MomentBounds.verify (QFT.MomentBounds.{pf.replace('(show ','(show QFT.MomentBounds.').replace('basel','QFT.MomentBounds.basel')}) {M} {B}
    ({t}) (by decide +kernel)
  norm_num at h ⊢
  constructor <;> linarith only [h.1, h.2]
''')
doc=['`2 ^ %d · 3072 · 3 · a1SixSetE`, rounded.'%BITS]+['`2 ^ %d` times the %s start value without the factor `vertexNorm 4`, rounded.'%(BITS,x) for x in ('first','second','third')]
for n,c,d in zip(('totalInt','startOneInt','startThreeInt','startSixInt'),N,doc): e(f'/-- {d} -/\ndef {n} : ℤ :={lit(c)}\n')
q='' if own else 'QFT.MomentBounds.'
e(f'''/-- Bounds of a product of two positive numbers. -/
private theorem mul_mem {{a b c d x y : ℝ}} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : a * c ≤ x * y ∧ x * y ≤ b * d :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
    mul_le_mul hx.2 hy.2 (hc.trans hy.1) ((ha.trans hx.1).trans hx.2)⟩

/-- The closed form in terms of `π ^ 2` and the values of the polylogarithms. -/
private theorem closed : QED.ThreeLoop.a1SixSetE =
    20 / 3 * Li 4 (1 / 2) + 5 / 18 * (log 2 * log 2 * (log 2 * log 2)) -
      5 / 18 * (π ^ 2 * (log 2 * log 2)) - 22 / 3 * (π ^ 2 * log 2) - 139 / 2160 * (π ^ 2 * π ^ 2) +
      103 / 72 * (π ^ 2 * zeta3) + 23 / 6 * π ^ 2 + 241 / 24 * zeta3 - 235 / 24 * zeta5 -
      101 / 64 := by
  unfold QED.ThreeLoop.a1SixSetE Li zeta3 zeta5
  ring

/-- The power in parts which `norm_num` evaluates. -/
private theorem two_pow : (2 : ℝ) ^ {BITS} = (2 ^ 200) ^ {BITS//200} * 2 ^ {BITS%200} := by
  rw [← pow_mul, ← pow_add]

/-- **The constant of the final formula.** -/
theorem total_near :
    |(2 : ℝ) ^ {BITS} * (3072 * (3 * QED.ThreeLoop.a1SixSetE)) - (totalInt : ℝ)| ≤ 1 := by
  have hp := {q}piSq
  have hl := {q}logTwo
  have hz := {q}z3
  have hw := {q}z5
  have ha := {q}liFour
  have hll := mul_mem hl hl (by norm_num) (by norm_num)
  have h1 := mul_mem hll hll (by norm_num) (by norm_num)
  have h2 := mul_mem hp hll (by norm_num) (by norm_num)
  have h3 := mul_mem hp hl (by norm_num) (by norm_num)
  have h4 := mul_mem hp hp (by norm_num) (by norm_num)
  have h5 := mul_mem hp hz (by norm_num) (by norm_num)
  rw [two_pow, closed, totalInt, abs_le]
  push_cast
  constructor
  · linarith only [h1.1, h2.2, h3.2, h4.2, h5.1, hp.1, hz.1, hw.2, ha.1]
  · linarith only [h1.2, h2.1, h3.1, h4.1, h5.2, hp.2, hz.2, hw.1, ha.2]

/-- **The first start value.** -/
theorem startOne_near : |(2 : ℝ) ^ {BITS} * (1 / 616) - (startOneInt : ℝ)| ≤ 1 := by
  rw [two_pow, startOneInt, abs_le]
  push_cast
  constructor <;> norm_num

/-- **The second start value.** -/
theorem startThree_near :
    |(2 : ℝ) ^ {BITS} * ((3 / 8 * zeta3 - π ^ 2 * log 2 / 4) / 616) - (startThreeInt : ℝ)| ≤ 1 := by
  have hz := {q}z3
  have h := mul_mem {q}piSq {q}logTwo (by norm_num) (by norm_num)
  rw [two_pow, startThreeInt, abs_le]
  push_cast
  constructor
  · linarith only [hz.1, h.2]
  · linarith only [hz.2, h.1]

/-- **The third start value.** -/
theorem startSix_near :
    |(2 : ℝ) ^ {BITS} * ((π ^ 2 * log 2 / 8 + zeta3 / 16) / 2464) - (startSixInt : ℝ)| ≤ 1 := by
  have hz := {q}z3
  have h := mul_mem {q}piSq {q}logTwo (by norm_num) (by norm_num)
  rw [two_pow, startSixInt, abs_le]
  push_cast
  constructor
  · linarith only [hz.1, h.1]
  · linarith only [hz.2, h.2]

end QED.FourLoop.SetThree.Num.Constants
''')
(paths.OUT/'Constants.lean').write_text('\n'.join(o))
