"""Writes BridgeFlux.lean.  Usage: write_bridge_flux.py OUTFILE (after bridge_identity_text.py)."""
import sys
from bridge_identity_text import *
H='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeField

/-!
# A vector field with a given divergence

At momenta `K` and `L`, with the root `q` of `K (a d q)² - (1 + d (1 - d) K + a (1 - a) L) q + L`,
the integrand of the two classes over the triangle plus two auxiliary functions is the divergence
of the vector field `(fluxP0 + fluxP1 / p, fluxQ0 + fluxQ1 / p) / (3 K L)`, where
`p = L + K (a d q)²`. The file has the four polynomials, their partial derivatives (`...x` in the
weight that is differentiated, `...q` in the root), the polynomial identity (`flux_identity`) and
the values on the three edges after the symmetrization `x ↦ 1 - x`.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

'''
nmL={'P0':'fluxP0','P1':'fluxP1','Q0':'fluxQ0','Q1':'fluxQ1'}
def L_(nm): return nmL[nm[:2]]+nm[2:]
def used(txt,v):
    import re
    return re.search(r'(?<!\w)'+v+r'(?!\w)',txt) is not None
o=H
for nm,P,comp in defs:
    w='a' if comp==0 else 'd'
    if len(nm)==2: doc=f"/-- The {'first' if comp==0 else 'second'} component of the field, {'polynomial part' if nm[1]=='0' else 'numerator of the part with denominator `p`'}. -/"
    elif nm[2]=='x': doc=f"/-- The derivative of `{L_(nm[:2])}` in `{w}` at fixed `q`. -/"
    else: doc=f"/-- The derivative of `{L_(nm[:2])}` in `q`. -/"
    o+=f"{doc}\ndef {L_(nm)} (K L a d q : ℝ) : ℝ :=\n"+wrap(gtext(P,comp),'  ')+"\n\n"
qd=dic(quo*3); cn=[]
for k,g in sorted(group(qd,(3,4),V).items()):
    n='cofactor%d%d'%k; cn.append((n,k)); o+=f"/-- The coefficient of `K ^ {k[0]} * L ^ {k[1]}` in the cofactor of the equation for the root. -/\ndef {n} (a d q : ℝ) : ℝ :=\n"+wrap(lin(g,V[:3]),'  ')+"\n\n"
qs=' + '.join(f'{n} a d q'+''.join(' * '+u for u in mono(k,['K','L'])) for n,k in cn)
T=open('bridge_identity.txt').read()
i=T.index('    (18 * K ^ 2'); j=T.index(' = 0 := by\n  subst'); st=T[i:j]
import re
for z in ('P0q','Q0q','P0x','Q0x','P1x','Q1x','P1q','Q1q','P1','Q1'): st=re.sub(r'(?<!\w)'+z+r' K',L_(z)+' K',st)
st=st.replace('V K L','vertexNum K L')
o+='''/-- The numerator of the polynomial part of the vertex class on the triangle, divided by `32 / 3`. -/
def vertexNum (K L a d t : ℝ) : ℝ :=
  -6 * (1 - 2 * (d * (1 - d))) * t + 3 * (1 - 2 * d) * (2 * a - 1) * t ^ 2 +
    2 * (1 + 2 * (a * (1 - a))) * t ^ 3 - (d * (1 - d) - a * (1 - a)) * (3 * L * t - K * t ^ 3)

'''
o+='''/-- **The polynomial identity** behind the divergence, with denominators cleared. -/
theorem flux_identity {K L a d q m p : ℝ} (hm : m = L - K * (a * d * q) ^ 2)
    (hp : p = L + K * (a * d * q) ^ 2)
    (h : K * (a * d * q) ^ 2 - (1 + d * (1 - d) * K + a * (1 - a) * L) * q + L = 0) :
'''+st.rstrip()+''' = 0 := by
  subst hm hp
  refine Eq.trans ?_ (mul_eq_zero_of_right
'''+wrap('('+qs+') h)','    ')+'''
  simp only ['''
al=['vertexNum']+[L_(n) for n,_,_ in defs if n not in('P0','Q0')]+[n for n,_ in cn]
o=o.rstrip()+' '+wrap(', '.join(al)+']','    ').lstrip()+'\n  ring1\n\n'
o=o.replace('simp only [ ','simp only [')
# derivatives
for nm,comp in (('P0',0),('P1',0),('Q0',1),('Q1',1)):
    P=[p for n,p,_ in defs if n==nm][0]; D=dic(P); idx=(0,2) if comp==0 else (1,2); names=[v for i,v in enumerate(V) if i not in idx]
    x='a' if comp==0 else 'd'
    terms=[f'(pw {k[0]} {k[1]} ({lin(g,names)}))' for k,g in sorted(group(D,idx,V).items())]
    e=terms[0]
    for t in terms[1:]: e=f'({e}.fun_add {t})' 
    call=f'{L_(nm)} K L a d (q {x})'
    o+=f'''theorem hasDerivAt_{L_(nm)} {{K L a d q' : ℝ}} {{q : ℝ → ℝ}} (h : HasDerivAt q q' {x}) :
    HasDerivAt (fun {x} => {call})
      ({L_(nm+'x')} K L a d (q {x}) + {L_(nm+'q')} K L a d (q {x}) * q') {x} := by
  have pw := fun (i k : ℕ) (c : ℝ) => hasDerivAt_monomial h i k c
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv
'''+wrap(e+' ?_)','    ').replace('\n\n','\n')+f'''
    (Filter.Eventually.of_forall fun x => ?_)
  · simp only [{L_(nm+'x')}, {L_(nm+'q')}]
    push_cast
    ring
  · simp only [{L_(nm)}]
    ring

'''
o=o.replace('theorem hasDerivAt_fluxP0','''theorem hasDerivAt_monomial {x q' : ℝ} {q : ℝ → ℝ} (h : HasDerivAt q q' x) (i k : ℕ) (c : ℝ) :
    HasDerivAt (fun x => c * x ^ i * q x ^ k)
      (c * (i * x ^ (i - 1)) * q x ^ k + c * x ^ i * (k * q x ^ (k - 1) * q')) x :=
  ((hasDerivAt_pow i x).const_mul c).fun_mul (h.fun_pow k)

theorem hasDerivAt_fluxP0''',1)
# edges
cs={n:co(cert[n])*3 for n in ('c1','c2','c3')}
KLn=['K','L']
def klt(P): return lin({k[3:]:v for k,v in dic(P).items()},KLn)
def sub(P,aa,dd):
    R=0*a
    for k,v in dic(P).items(): R+=v*aa**k[0]*dd**k[1]*q**k[2]*K**k[3]*L**k[4]
    return R
PP={n:p for n,p,_ in defs}
x=a
def edge(aa,dd,rel,comps,tgt,qv=None):
    G=aa*dd; p_=L+K*G**2*q**2 
    tot=0*a
    for (u,v) in ((aa,dd),(1-aa if aa!=0*a else aa,1-dd if dd!=0*a else dd)):
        for c in comps: tot+=sub(PP[c+'0'],u,v)*p_+sub(PP[c+'1'],u,v)
    N=tot-tgt*p_
    qq,rr=divmod(N,rel); assert rr==0, len(rr.to_dict())
    return qq
Gx=a*(1-a)
rel1=q*(1+Gx*K)-L; rel2=q*(1+Gx*L)-L; rel3=K*(a*(1-a)*q)**2-(1+Gx*K+Gx*L)*q+L
z=0*a
q1=edge(z,a,rel1,['P'],288*K*q-2*cs['c1']); q2=edge(a,z,rel2,['Q'],288*K*q-2*cs['c2'])
q3=edge(a,1-a,rel3,['P','Q'],-48*K*(1-4*Gx)*(K*Gx*q**2-(K+L)*q)+2*cs['c3'])
print(len(q1.to_dict()),len(q2.to_dict()),len(q3.to_dict()))
def ct(Q): return wrap('('+lin(dic(Q),['x','d','q','K','L'])+') * h','    ')
o+=f'''/-- The field on the edge `a = 0`. -/
theorem fluxP_edge {{K L x q : ℝ}} (hL : L ≠ 0) (h : q * (1 + x * (1 - x) * K) = L) :
    fluxP0 K L 0 x q + fluxP1 K L 0 x q / L + (fluxP0 K L 0 (1 - x) q + fluxP1 K L 0 (1 - x) q / L) =
      288 * K * q - 2 * ({klt(cs['c1'])}) := by
  simp only [fluxP0, fluxP1]
  field_simp
  linear_combination
{ct(q1)}

/-- The field on the edge `d = 0`. -/
theorem fluxQ_edge {{K L x q : ℝ}} (hL : L ≠ 0) (h : q * (1 + x * (1 - x) * L) = L) :
    fluxQ0 K L x 0 q + fluxQ1 K L x 0 q / L + (fluxQ0 K L (1 - x) 0 q + fluxQ1 K L (1 - x) 0 q / L) =
      288 * K * q - 2 * ({klt(cs['c2'])}) := by
  simp only [fluxQ0, fluxQ1]
  field_simp
  linear_combination
{ct(q2)}

/-- The field on the edge `a + d = 1`. -/
theorem flux_edge {{K L x q p : ℝ}} (hp : p = L + K * (x * (1 - x) * q) ^ 2) (hp0 : p ≠ 0)
    (h : K * (x * (1 - x) * q) ^ 2 - (1 + x * (1 - x) * K + x * (1 - x) * L) * q + L = 0) :
    fluxP0 K L x (1 - x) q + fluxP1 K L x (1 - x) q / p +
      (fluxQ0 K L x (1 - x) q + fluxQ1 K L x (1 - x) q / p) +
      (fluxP0 K L (1 - x) x q + fluxP1 K L (1 - x) x q / p +
        (fluxQ0 K L (1 - x) x q + fluxQ1 K L (1 - x) x q / p)) =
      -48 * K * (1 - 4 * (x * (1 - x))) * (K * (x * (1 - x)) * q ^ 2 - (K + L) * q) +
        2 * ({klt(cs['c3'])}) := by
  have e : ∀ A B C D E F G H R : ℝ, (A + C + E + G - R) * p + (B + D + F + H) = 0 →
      A + B / p + (C + D / p) + (E + F / p + (G + H / p)) = R := fun A B C D E F G H R h => by
    field_simp
    linear_combination h
  refine e _ _ _ _ _ _ _ _ _ ?_
  simp only [fluxP0, fluxP1, fluxQ0, fluxQ1, hp]
  linear_combination
{ct(q3)}

end

end QED.FourLoop.DressedLoop.Bridge

end
'''
print(cs['c1']+cs['c2']+cs['c3'])
open(sys.argv[1],'w').write(o)
print(max(len(l) for l in o.split('\n')), o.count('\n'))
