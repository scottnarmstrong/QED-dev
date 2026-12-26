/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerIntegral
public import QED.FourLoop.Quadrature.CornerDiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed rational moments including powers of the endpoint logarithm
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def U : ℤ := D*M
theorem Upos : 0 < (U:ℝ) := by rw [U,Int.cast_mul];exact mul_pos Dpos Mpos

def w (k j : ℕ) (p : List ℤ) := weighted M k j p

theorem log_power {j k : ℕ} (p : List ℤ) (hj : j+p.length ≤ 320) (hk : k ≤ 2) :
    Has μ (fun z => z^j * (-log z)^k * ev p z) (k.factorial*w k j p / (M:ℝ)) := by
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t => exp (-t))
      (-exp (-s)) (Ioi 0) s := by
    intro s _
    refine HasDerivAt.hasDerivWithinAt ?_
    simpa using ((hasDerivAt_id' s).neg).exp
  have hinj : InjOn (fun t : ℝ => exp (-t)) (Ioi 0) := by
    intro s _ t _ h
    exact neg_injective (exp_injective h)
  have img : (fun t : ℝ => exp (-t)) '' Ioi 0 = J := by
    ext z; constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hs)⟩
    · intro hz
      exact ⟨-log z,neg_pos.mpr (log_neg hz.1 hz.2),by simp only [neg_neg,exp_log hz.1]⟩
  have e : (fun s : ℝ => |-exp (-s)| • (exp (-s)^j * (-log (exp (-s)))^k *
      ev p (exp (-s)))) = term p k j := by
    funext s
    rw [term,smul_eq_mul,abs_neg,abs_of_pos (exp_pos _),log_exp,neg_neg,
      ←exp_nat_mul,show -(((j:ℝ)+1)*s) = j*(-s) + -s by ring,exp_add]
    ring
  constructor
  · change IntegrableOn _ J
    rw [←img,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj,e]
    exact term_int _ _ _
  · unfold μ
    rw [←img,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj,e,divided p hj hk]
    rfl

theorem W_integral : Has μ W 2 := by
  have h := (log_power (j:=0) (k:=0) [1] (by decide) (by decide)).add
    (log_power (j:=0) (k:=1) [1] (by decide) (by decide))
  refine h.of_ae ?_ ?_
  · filter_upwards [inside] with z hz
    simp [W,ev,abs_of_neg (log_neg hz.1 hz.2)]
  · simp [w,weighted]
    have := Mpos
    field_simp
    ring

theorem W2_integral : Has μ (fun z => W z ^ 2) 5 := by
  have h := (W_integral.add (log_power (j:=0) (k:=1) [1] (by decide) (by decide))).add
    (log_power (j:=0) (k:=2) [1] (by decide) (by decide))
  refine h.of_ae ?_ ?_
  · filter_upwards [inside] with z hz
    simp only [W,ev,abs_of_neg (log_neg hz.1 hz.2),Int.cast_one]
    ring
  · norm_num [w,weighted,Nat.factorial]
    have := Mpos
    field_simp
    ring

end
end QFT.Corner
end
