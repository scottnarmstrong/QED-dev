"""StartMasters.lean: the masters on the mass shell as values of `shell`."""
import sys
from perm import *
from shell import EMB
S='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartLabels
public import QED.ThreeLoopE.SetEMastersUnitShared
import QED.DimReg.F3cJetPoly

/-!
# The masters on the mass shell as values of `shell`

The sectors 1 to 11 of `shell` contain the lines of one master each. Its value at unit powers is
the master in the normalization `setDMasterI`, times `Γ(1 + ε) ^ 3`, where `d = 4 - 2 ε`. It is
stated for `ε ≠ 0` close to `0`, on both sides of `4`, if `d` is not rational.
-/

@[expose] public section

open Filter Topology QED.DimReg QED.DimReg.Sector QED.DimReg.GaussCert QED.DimReg.LineCont
open QED.DimReg.ThreeLoop QED.ThreeLoopD QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.DimReg.F3cJet
open QED.Algebra.IBPCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-! ### Values that do not depend on the photon mass -/

/-- The check that a sector does not contain the parameter. -/
def still (P : Prob) (k : ℕ) : Bool :=
  decide (P.s₁ = 0) && (List.range ((P.sec k).N + (P.sec k).M)).all fun h =>
    decide (((P.sec k).var h).b = 0)

/-- **The value does not depend on the parameter.** -/
theorem value_still {P : Prob} {κ : ℕ} (h : still P (κ / 16 ^ 9) = true) (d t t' : ℝ) :
    P.value d t κ = P.value d t' κ := by
  simp only [still, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have h1 : P.sq t = P.sq t' := by simp [Prob.sq, h.1]
  have h2 : (P.sec (κ / 16 ^ 9)).form P.L t = (P.sec (κ / 16 ^ 9)).form P.L t' := by
    simp only [Sec.form]
    congr 1
    funext i
    rw [h.2 i i.2]
    simp
  rw [Prob.value, Prob.value, Prob.val, Prob.val, h1, h2]

/-! ### The identification -/

/-- **A master is the value at unit powers of its sector.** -/
theorem shell_master {k κ : ℕ} {τ : Tab} {U : List (List ℤ)} (H : CheckedOn shell k τ U)
    (hκ : κ / 16 ^ 9 = k) (hb : ∀ p ∈ τ.Φ, p.2.2 = 0) (hs : still shell (κ / 16 ^ 9) = true)
    (h1 : ∀ i : Fin ((shell.sec k).N + (shell.sec k).M), idx _ κ i = 1) (hM : (shell.sec k).M = 0)
    {F : (Fin (shell.sec k).N → ℝ) → ℝ} (hF : ∀ x, ZPoly.eval (tabPoly τ) x = F x)
    {m : ℂ → ℂ} (n : List ℤ)
    (hm : ∀ I : (Fin f3c.nProp → ℤ) → ℂ → ℂ, ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
      F3cIsUnitValue F I n ε → m ε = f3cNormalized I n ε) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
      shell.value d t κ = Complex.Gamma (1 + ε) ^ 3 * m ε := by
  filter_upwards [hm fun _ z => (-1) ^ n.sum * shell.value z.re 1 κ] with ε h d t hε hd h0
  have h2 := H.unit rfl hb hF hd h0 one_pos (n := idx _ κ) (fun i => h1 _)
    (fun b hb => absurd (mem_range_lines.2 (by have := b.2; omega)) hb) n hε
  have h3 : F3cIsUnitValue F (fun _ z => (-1) ^ n.sum * shell.value z.re 1 κ) n ε := by
    obtain ⟨w, h, v, a, b, c, e⟩ := h2
    refine ⟨w, h, v, a, b, c, ?_⟩
    rw [← e]
    simp only
    rw [hε, Complex.ofReal_re, shell.value_eq hκ]
  have h4 := h (hε ▸ hd) h3
  have hΓ : Complex.Gamma (1 + ε) ≠ 0 := Complex.Gamma_ne_zero fun j hj => hd (4 + 2 * (1 + j)) <| by
    rw [← hε]
    push_cast
    linear_combination -2 * hj
  have h5 : ((-1 : ℂ) ^ n.sum) * (-1) ^ n.sum = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [h4, f3cNormalized, hε, Complex.ofReal_re, ← mul_assoc, h5, one_mul,
    mul_div_cancel₀ _ (pow_ne_zero 3 hΓ)]
  exact value_still hs d t 1

/-! ### The masters -/

'''
P14='''  rw [ZPoly.eval_eq_of_isZeroB (Q := [%s]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [%s]
  ring'''
Q={18:"([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)",
14:"\n    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),\n    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),\n    ([2, 1, 1, 0], 1)",
16:"\n    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),\n    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)"}
DEF={18:'tadpoleCubePoly',14:'i14ActivePoly',16:'d8I16Poly'}
o=[]
for i,(m,e) in enumerate(EMB):
    k=i+1; N=len(e); kk=key0(k,(1,)*N)
    if m in Q: F=DEF[m]; pr=P14%(Q[m],DEF[m])
    elif m==12: F='fun x => (bananaPoly false).eval x'; pr='  rw [← ZPoly.eval_ofN]\n  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x'
    else: F=f'setDFacePoly setEI{m}Emb'; pr='  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]\n  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x'
    lhs=F if m!=12 else '(bananaPoly false).eval'
    n=f'f3cLRI{m}'
    o.append(f'''private theorem poly{m} (x : Fin {N} → ℝ) :
    ZPoly.eval (tabPoly shellTab{k}) x = {lhs} x := by
{pr}

/-- **The master `I{m}`.** -/
theorem shell_I{m} : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t {kk} = Complex.Gamma (1 + ε) ^ 3 * setDMasterI{m} ε :=
  shell_master (κ := {kk}) shellOk{k} (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := {F}) poly{m} {n}
    fun _ => setDMasterI{m}_eq_f3cNormalized_of_irr''')
(paths.OUT/'StartMasters.lean').write_text(S+'\n\n'.join(o)+'\n\nend QED.FourLoop.SetThree.Num\n\nend\n')
