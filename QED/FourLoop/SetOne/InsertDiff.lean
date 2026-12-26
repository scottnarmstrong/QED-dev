/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.InsertBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divided differences avoid any separation assumption on the two regulator masses
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

variable {q t u v a b c d : ℝ}

theorem log_charge (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1+c+d=0) (hm : 1+c*a+d*b=0) : |d*(log b-log a)| ≤ 1 := by
  rcases hab.eq_or_lt with h|h
  · rw [h,sub_self,mul_zero,abs_zero];norm_num
  have hp := zero_lt_one.trans_le ha
  have hq := hp.trans h
  have hd : d*(b-a) = a-1 := by nlinarith
  have hn : 0 ≤ d := nonneg_of_mul_nonneg_left (by rw [hd];linarith) (sub_pos.mpr h)
  have hl : log b-log a ≤ (b-a)/a := by
    rw [←Real.log_div hq.ne' hp.ne',sub_div,div_self hp.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  rw [abs_of_nonneg (mul_nonneg hn (sub_nonneg.mpr (Real.log_le_log hp h.le)))]
  refine (mul_le_mul_of_nonneg_left hl hn).trans ?_
  rw [←mul_div_assoc,hd,div_le_one hp]
  linarith

theorem signed_weight (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1+c+d=0) (hm : 1+c*a+d*b=0) (hv : 0 ≤ v)
    (hvu : v ≤ u) (h : |c*u+d*v| ≤ u+v) {k r : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    |c*((r+k*log a)*u)+d*((r+k*log b)*v)| ≤ (2*|r|+(2*log a+1))*u := by
  have hl := log_nonneg ha
  have hr : |r+k*log a| ≤ |r|+log a := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg hk hl)]
    exact add_le_add le_rfl (mul_le_of_le_one_left hl hk')
  rw [show c*((r+k*log a)*u)+d*((r+k*log b)*v) =
        (r+k*log a)*(c*u+d*v)+k*(d*(log b-log a))*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (k*_),abs_mul,abs_of_nonneg hk,abs_of_nonneg hv]
  have h₁ := mul_le_mul hr (h.trans (show u+v ≤ 2*u by linarith)) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) hk').trans (log_charge ha hab hc hm)) hv
  linarith only [hvu,h₁,h₂]

theorem signed_resolvent (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1+c+d=0) (hm : 1+c*a+d*b=0) (hq : 0 ≤ q) {z : ℝ} (hz : z ∈ J) :
    |c * (profile a z * (q/(q+a*mass z))) + d * (profile b z * (q/(q+b*mass z)))| ≤
       (2*|sigma z|+(2*log a+1))*(q/(q+a*mass z)) := by
  have ht : 0 < mass z := lt_of_lt_of_le (by norm_num) (mass_lower hz)
  have hp := zero_lt_one.trans_le ha
  have hb := hp.trans_le hab
  have hv := div_nonneg hq (show 0 ≤ q+b*mass z by positivity)
  have h₁ := div_le_div_of_nonneg_left hq (show 0 < q+a*mass z by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hab ht.le))
  exact signed_weight ha hab hc hm hv h₁ (abs_pvComb_le hq ht ha (ha.trans hab) hc hm)
    (k:=3/4*(1-z^2)) (by nlinarith [hz.1,hz.2]) (by nlinarith)

end
end QED.ChainPilot.Insert
end
