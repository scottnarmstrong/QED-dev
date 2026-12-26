/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerMass
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Källén–Sabry weight is integrable with half a power of spectral mass
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Chain

theorem rho_meas : Measurable sigma := by
  have := li_meas
  unfold sigma ksRho
  fun_prop

theorem mass_meas : Measurable mass := by unfold mass;fun_prop

theorem rho_bound {a : Panels} (ha : Covers a B) : Bound rhoRoot 204 := by
  let f := fun v => |B v|/√v/(1+v)
  have hm : Measurable f := by have := b_meas;unfold f;fun_prop
  have he : ∀ v ∈ J, |f v| ≤ 1*|B v|/√v := by
    intro v hv
    have hp := hv.1
    dsimp only [f]
    rw [one_mul,abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  have hi := root_norm ha hm (by norm_num) he
  have h : Same J rhoRoot f := by
    refine reparam (d:=fun t => -2/(1+t)^2) (fun z hz =>
      (hasDerivAt_ksDelta (by linarith [hz.1])).hasDerivWithinAt)
      injOn_ksDelta image_ksDelta ?_ hi.1
    intro v hv
    have hp := hv.1
    have hq : 0 < 1+v := by linarith
    have ht := Real.sqrt_pos.mpr hp
    have hd : 1-ksDelta v^2 = 4*v/(1+v)^2 := by unfold ksDelta;field_simp;ring
    have hs : mass (ksDelta v) = (1+v)^2/v := by rw [mass,hd];field_simp
    have hk : sigma (ksDelta v) = (1+v)^2/(2*v) * B v := by
      rw [sigma,ksRho_ksDelta hv,hd,B,ksDelta]
      field_simp
      ring
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity),
      rhoRoot,hs,hk,abs_mul,abs_of_pos (by positivity : 0 < (1+v)^2/(2*v)),
      Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hq.le]
    unfold f
    field_simp
    rw [Real.sq_sqrt hp.le,mul_comm]
  exact ⟨h.1,h.2.1.trans_le (hi.2.trans_eq (by norm_num))⟩

end
end QFT.Corner
end
