"""StartB58.lean: the limit of one integral on the mass shell, from its reduction and the expansions of the masters."""
import sympy as sp, re, textwrap, sys
from perm import *; from exist import wrap
x,z,p,l=sp.symbols('ε z p l'); r5,r9,r12,r14,r15,r16=R=sp.symbols('r5 r9 r12 r14 r15 r16')
e=-2*x; d=4+e; F=sp.Rational
src=(paths.REPO/'QED/ThreeLoopD/SetDMastersLaurent.lean').read_text()
A,B,C1=sp.symbols('A li4 C1')
def tab(n,o):
    b=re.search(r'def setDLaurentI%d \(ε : ℂ\) : ℂ :=(.*?)\n\n'%n,src,re.S)[1]
    b=re.sub(r'\(\((\w+) : ℂ\)\)',r'(\1 : ℂ)',b)
    for a_,c in (('(π : ℂ) ^ (2 : ℕ)','p'),('(π : ℂ) ^ (4 : ℕ)','p**2'),('(Real.log 2 : ℂ)','l'),('(zeta3 : ℂ)','z'),('(zeta5 : ℂ)','z5'),('(Li 4 (1 / 2) : ℂ)','li4'),('laportaC1','C1'),('ε⁻¹','(1/ε)')): b=b.replace(a_,c)
    b=re.sub(r'\((\d) : ℕ\)',r'\1',b).replace('^','**')
    b=re.sub(r'(?<![\w.])(\d+)(?![\w.])',r'F(\1)',b)
    v=sp.expand(eval(' '.join(b.split()),dict(F=lambda k:sp.Integer(k),p=p,l=l,z=z,z5=sp.Symbol('z5'),li4=B,C1=C1,ε=x)))
    return sum(v.coeff(x,k)*x**k for k in range(-3,o))
M={18:1/(x*(x-1))**3}
for n,o,r in ((5,1,r5),(9,1,r9),(12,2,r12),(14,1,r14),(15,2,r15),(16,1,r16)): M[n]=tab(n,o)+x**o*r
n=(1,1,0,1,1,3,0,1,0)
rhs=(-3*(2*d-7)*(d-2)**3*(20*d**3-179*d**2+507*d-438)*M[18]+8*(d-4)*(d-3)*(d-2)*(2*d-7)*(3*d-8)*(d**2-23*d+72)*M[16]-4*(d-4)*(d-2)*(3*d-8)*(d-3)**2*(4*d**2-17*d+12)*M[14]-2*(d-3)*(2*d-7)*(2*d-5)*(3*d-8)*(19*d**2-143*d+270)*M[12]-4*(d-3)*(d-2)*(2*d-7)*(3*d-8)*(18*d**3-215*d**2+865*d-1170)*M[15]-128*(d-4)*(2*d-7)*(d-3)**3*(5*d**2-40*d+81)*M[9]+384*(d-5)*(2*d-7)*(3*d-10)*(d-4)**2*(d-3)**2*M[5])
K=sp.cancel(sp.together(rhs/(2048*(d-4)*(2*d-9)*(2*d-7)*(d-3)**2)))
def lay(s,n=(14, 8, 25, 12, 18)):     # the layout of the file: the number of words in each line
    w=iter(s.split()); o='\n  '.join(' '.join(next(w) for _ in range(i)) for i in n); assert next(w,None) is None; return o
pr=perm(OFF+6,(0,1,1,1,0,3,1,1,0),0,(1,1,0,1,1,3,0,1,0)); kk=key(6,(0,1,1,1,0,3,1,1,0))
nu,dn=sp.fraction(K); nu=sp.expand(nu)
def f(c):
    s=str(sp.expand(c)).replace('**','^')
    s=re.sub(r'\b(z5|z|p|l|li4|C1|r\d+)\b',lambda m:{'z':'(zeta3 : ℂ)','p':'P','l':'(Real.log 2 : ℂ)','z5':'(zeta5 : ℂ)','li4':'(Li 4 (1 / 2) : ℂ)','C1':'laportaC1'}.get(m[0],m[0]),s)
    return s.replace('P^2','(Real.pi : ℂ)^4').replace('P','(Real.pi : ℂ)^2')
cs=sp.Poly(nu,x).all_coeffs()[::-1]
body=' + '.join(f'({f(c)})*ε^{i}' for i,c in enumerate(cs) if c!=0).replace('*',' * ').replace('^',' ^ ')
P='\n'.join(textwrap.wrap(f'def b58Poly (r5 r9 r12 r14 r15 r16 ε : ℂ) : ℂ := {body}',97,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
dfac='3317760 * (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1)'; assert sp.expand(dn-3317760*(2*x-1)**2*(4*x-1)*(4*x+1))==0
dd={'d':'(4 - 2 * ε)'}
red=(paths.OUT/'StartRed/B58.lean' if (paths.OUT/'StartRed/B58.lean').is_file() else paths.SRC/'StartRed/B58.lean').read_text()
st=' '.join(re.search(r'theorem reduction.*?:= by',red,re.S)[0].split()); lhs,rhs_=st.split(' * shell.value d t 27759441527 = '); q=lhs[lhs.index('('):]; q=q[q.index('2048'):].replace(' : ℂ)','')
rhs_=rhs_[:-6]
names={'68719478647':'(1 / (ε * (ε - 1)) ^ 3)','343597414263':'setDMasterI16 ε','137438984055':'setDMasterI14 ε','412316890999':'setDMasterI12 ε','274877937527':'setDMasterI15 ε','481036826487':'setDMasterI9 ε','549763643255':'setDMasterI5 ε'}
def sub(s):
    for a,b in names.items(): s=s.replace(f'shell.value d t {a}',b)
    return re.sub(r'(?<![\w])d(?![\w])','(4 - 2 * ε)',s)
W=lambda s,i='    ':'\n'.join(textwrap.wrap(s,97,subsequent_indent=i,break_long_words=False,break_on_hyphens=False))
T=f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartSpecial
public import QED.FourLoop.SetThree.Num.StartRed.B58
import QED.ThreeLoopD.SetDMastersI5Final
import QED.ThreeLoopD.SetDMastersI9RemKuWire
import QED.ThreeLoopD.SetDMastersI12Final
import QED.ThreeLoopD.SetDMastersI15Final

/-!
# One integral on the mass shell at `d = 4`

The label `[0, 1, 1, 1, 0, 3, 1, 1, 0]` of the sector 6 has only massless photons. It is reduced to
seven of the eleven masters, and it tends to `π² log 2 / 8 + ζ(3) / 16` for `d → 4`.
-/

@[expose] public section

open Filter Topology Set
open QED.DimReg QED.DimReg.GaussCert QED.ThreeLoopD QED.ThreeLoopE QED.Polylog
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

noncomputable section

/-- The label as a label of the first sector of `shell`. -/
theorem value_b58 {{d t : ℝ}} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t {kk} = shell.value d t 27759441527 :=
  value_perm (r := {lay(pr)})
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The numerator after the poles cancel. -/
{P}

/-- The combination of the masters in the reduction. -/
def b58Num (ε : ℂ) : ℂ :=
{W('  '+sub(rhs_))}

/-- The combination of the masters that gives the integral. -/
def b58Of (ε : ℂ) : ℂ :=
{W('  b58Num ε / ('+sub(q)+')')}

theorem tendsto_b58Of : Tendsto b58Of (𝓝[≠] 0)
    (𝓝 ((Real.pi : ℂ) ^ 2 * (Real.log 2 : ℂ) / 8 + (zeta3 : ℂ) / 16)) := by
'''
full={5:2,9:2,12:3,14:3,15:3,16:2}; cut={5:1,9:1,12:2,14:1,15:2,16:1}
def lem(m):
    k=cut[m]; t=tab(m,full[m]); Pm=sp.expand(sum(t.coeff(x,i)*x**(i+3) for i in range(-3,k))); rr=[f(t.coeff(x,i)) for i in range(k,full[m])]
    ps=' + '.join(f'({f(Pm.coeff(x,i))}) * ε ^ {i}' for i in range(0,k+3) if Pm.coeff(x,i)!=0)
    re_=' + '.join(f'({c})'+(f' * ε ^ {i}' if i else '') for i,c in enumerate(rr))+f' + ε ^ {full[m]-k} * R ε'
    a=f"theorem laurentI{m} : ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ ε : ℂ in 𝓝[≠] 0, setDMasterI{m} ε = ({ps} + ε ^ {k+3} * r ε) / ε ^ 3 := by".replace('*',' * ').replace('^',' ^ ')
    a=' '.join(a.split())
    return f"""/-- The master `I{m}` with a remainder of the order `{k}`. -/
{W(a)}
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI{m}
  have := hR.continuousAt
{W('  refine ⟨fun ε => '+' '.join(re_.replace('*',' * ').replace('^',' ^ ').split())+', by fun_prop, ?_⟩')}
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, _⟩
  rw [e1, setDLaurentI{m}]
  field_simp
  ring

"""
i0=T.index('/-- The numerator after the poles'); T=T[:i0]+''.join(lem(m) for m in (5,9,12,14,15,16))+T[i0:]
for m in (5,9,12,14,15,16): T+=f'  obtain ⟨R{m}, hR{m}, h{m}⟩ := laurentI{m}\n'
ar=lambda s:' '.join(f'({s.format(m)})' for m in (5,9,12,14,15,16))
c12=f(M[12].coeff(x,2)) if 0 else ''
T+=f'''  have h1 : ContinuousAt (fun ε => b58Poly {ar('R{} ε')} ε /
      ({dfac})) 0 := by
    unfold b58Poly
'''+''.join('' for m in ())+f'''    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {{0}}ᶜ))
  have h3 : b58Poly {ar('R{} 0')} 0 /
      ({dfac.replace('ε','0')}) =
      (Real.pi : ℂ) ^ 2 * (Real.log 2 : ℂ) / 8 + (zeta3 : ℂ) / 16 := by
    unfold b58Poly
    ring
  rw [h3] at h2
  have h4 : ∀ᶠ ε : ℂ in 𝓝 0, 2 * ε - 1 ≠ 0 ∧ 4 * ε - 1 ≠ 0 ∧ 4 * ε + 1 ≠ 0 := by
    refine (ContinuousAt.eventually_ne (by fun_prop) (by norm_num)).and
      ((ContinuousAt.eventually_ne (by fun_prop) (by norm_num)).and
        (ContinuousAt.eventually_ne (by fun_prop) (by norm_num)))
  refine h2.congr' ?_
  filter_upwards [h5, h9, h12, h14, h15, h16, eventually_den,
    h4.filter_mono nhdsWithin_le_nhds] with ε e5 e9 e12 e14 e15 e16 ⟨e2, e3, _⟩ ⟨e4, e6, e7⟩
  have e8 : ε * b58Poly (R5 ε) (R9 ε) (R12 ε) (R14 ε) (R15 ε) (R16 ε) ε = -(810 * b58Num ε) := by
    rw [b58Num, e5, e9, e12, e14, e15, e16, b58Poly]
    field_simp
    ring
{W('  have e10 : '+sub(q)+' =','      ')}
      -4096 * ε * ((2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1)) := by ring
  have e11 : (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ e4) e6) e7
  rw [b58Of, e10, show (3317760 : ℂ) * (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1) =
    3317760 * ((2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1)) by ring]
  generalize (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1) = D at e11 ⊢
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) e11)
    (mul_ne_zero (mul_ne_zero (by norm_num) e2) e11)]
  linear_combination -4096 * D * e8

/-- **The limit of the integral.** -/
theorem tendsto_b58 {{T₀ : ℝ}} (h0 : 0 < T₀) :
    Tendsto (fun p : ℝ × ℝ => labelVal prob p.1 p.2 {kk}) (toFour ×ˢ 𝓝 T₀)
      (𝓝 (Real.pi ^ 2 * Real.log 2 / 8 + zeta3 / 16)) := by
  refine tendsto_of_eq (f := fun d T => labelVal prob d T {kk})
    (Y := fun d => (tadG d : ℂ) ^ 3 * b58Of (epsOf d)) ?_ ?_ h0
  · filter_upwards [toFour_dims, tendsto_epsOf.eventually eventually_den,
      eventually_dims shell_I5, eventually_dims shell_I9, eventually_dims shell_I12,
      eventually_dims shell_I14, eventually_dims shell_I15, eventually_dims shell_I16]
      with d h2 ⟨h3, h4, _⟩ k5 k9 k12 k14 k15 k16 T hT
    have hd := irr_of_dims h2
    have h0 : 0 < d := by linarith [h2.1]
    have h8 := StartRed.B58.reduction hd h2.1 h2.2.1 hT
    have h6 : ((tadG d / ((2 - d / 2) * (1 - d / 2)) : ℝ) : ℂ) =
        tadG d / (epsOf d * (epsOf d - 1)) := by
      simp only [epsOf]
      push_cast
      congr 1
      ring
    rw [k5, k9, k12, k14, k15, k16, value_I18 hd h0 hT, value_u1 hd hT, value_one hd hT, h6,
      gamma_epsOf] at h8
    have h9 : (d : ℂ) = 4 - 2 * epsOf d := by simp only [epsOf]; ring
{W('    have h10 : '+q.replace('(d','((d : ℂ)').replace('* d','* (d : ℂ)')+' ≠ 0','        ')} := by
      have a1 : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd 4)
      have a2 : 2 * (d : ℂ) - 9 ≠ 0 := fun h => hd (9 / 2) (by
        push_cast; linear_combination h / 2)
      have a3 : 2 * (d : ℂ) - 7 ≠ 0 := fun h => hd (7 / 2) (by
        push_cast; linear_combination h / 2)
      have a4 : (d : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd 3)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) a1) a2) a3)
        (pow_ne_zero _ a4)
    rw [labelVal, value_b58 hd h0 hT]
    congr 1
    refine mul_left_cancel₀ h10 ?_
    have h11 (q g n : ℂ) (hq : q ≠ 0) : q * (g * (n / q)) = g * n := by field_simp
    rw [h8, b58Of, ← h9, h11 _ _ _ h10, b58Num, ← h9]
    generalize epsOf d * (epsOf d - 1) = D
    ring
  · have h := (tadG_tendsto'.pow 3).mul (tendsto_b58Of.comp tendsto_epsOf)
    rw [one_pow, one_mul] at h
    push_cast
    exact h

end

end QED.FourLoop.SetThree.Num

end
'''
(paths.OUT/'StartB58.lean').write_text(T)
