/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.InsertDiff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed tail estimate governed by the smaller heavy mass
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

def tail (s : ℝ) := 408*(409+2*log s)/√s

variable {a b c d : ℝ}

theorem joint_signed (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1+c+d=0) (hm : 1+c*a+d*b=0) {x z : ℝ} (hx : x ∈ J) (hz : z ∈ J) :
    |c*jointAt a (x,z)+d*jointAt b (x,z)| ≤
    lambdaRoot x * (2*rhoRoot z + (2*log a+1)) / √a := by
  have hq := Same.qnn hx
  have hp := zero_lt_one.trans_le ha
  have ht : 0 < mass z := lt_of_lt_of_le (by norm_num) (mass_lower hz)
  have hl := log_nonneg ha
  simp only [jointAt]
  rw [mul_left_comm c,mul_left_comm d,← mul_add,abs_mul]
  have hf := signed_resolvent ha hab hc hm hq hz
  have hu := mul_le_mul_of_nonneg_left (hf.trans
    (mul_le_mul_of_nonneg_left (ratio_half hq hp ht) (by positivity)))
      (abs_nonneg (setCLambda x))
  refine hu.trans ?_
  rw [lambdaRoot,show |setCLambda x| *((2*|sigma z|+(2*log a+1))*
      (√(setCKQ x)/(√a*√(mass z)))) = |setCLambda x| * √(setCKQ x) *
        ((2*|sigma z|+(2*log a+1))/√(mass z)) / √a by
        simp only [div_eq_mul_inv,mul_inv];ring]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  rw [add_div,mul_div_assoc,rhoRoot]
  exact add_le_add le_rfl (div_le_self (by positivity) (mass_one hz))

theorem signed_order (h₁ : Bound lambdaRoot 408) (h₂ : Bound rhoRoot 204)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1+c+d=0) (hm : 1+c*a+d*b=0) :
    |c * part a + d * part b| ≤ tail a := by
  have hp := zero_lt_one.trans_le ha
  have hq := log_nonneg ha
  have hx : Has μ lambdaRoot (∫ x, lambdaRoot x ∂μ) := ⟨h₁.1,rfl⟩
  have hz : Has μ rhoRoot (∫ z, rhoRoot z ∂μ) := ⟨h₂.1,rfl⟩
  have ht := (hx.prod ((hz.mul 2).add (one_has.mul (2*log a+1)))).div (√a)
  have hi (s : ℝ) (hs : 1 ≤ s) : Has square (jointAt s) (part s) :=
    ⟨joint_int h₁ h₂ hs,(pair_has h₁ h₂ hs).2.symm⟩
  have h := ((hi a ha).mul c).add ((hi b (ha.trans hab)).mul d)
  rw [← h.2,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ht.1 ?_).trans (ht.2.trans_le ?_)
  · filter_upwards [both] with z hv
    rw [Real.norm_eq_abs,mul_one]
    exact joint_signed ha hab hc hm hv.1 hv.2
  · have hnn : 0 ≤ ∫ z, rhoRoot z ∂μ := integral_nonneg_of_ae
      (ae_of_all _ fun _ => by unfold rhoRoot;positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul h₁.2
      (by linarith only [h₂.2] : 2*(∫ z, rhoRoot z ∂μ)+(2*log a+1)*1 ≤ 409+2*log a)
      (by positivity) (by norm_num)) (by positivity)

theorem signed (h₁ : Bound lambdaRoot 408) (h₂ : Bound rhoRoot 204)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1+c+d=0) (hm : 1+c*a+d*b=0) :
    |c * part a + d * part b| ≤ tail (min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h];exact signed_order h₁ h₂ ha h hc hm
  · rw [min_eq_right h,add_comm]
    exact signed_order h₁ h₂ hb h (by linarith) (by linarith)

theorem decay : Tendsto tail atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => log s / √s) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hg := ((Real.tendsto_sqrt_atTop.const_div_atTop 409).add (h.const_mul 2)).const_mul 408
  norm_num at hg
  refine hg.congr' (Eventually.of_forall fun s => ?_)
  rw [tail];ring

end
end QED.ChainPilot.Insert
end
