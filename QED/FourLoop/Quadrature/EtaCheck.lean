/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.EtaBounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking decimal proposals by two integer comparisons
-/

@[expose] public section
open Real MeasureTheory Set Filter Topology QFT.IntSeries QED.Polylog
namespace QFT.MomentBounds
noncomputable section

theorem alt_eq {k : ℕ} {z : ℝ} (hz : series k z) :
    (∫ s in Ioi (0:ℝ), kernel true k s) = k.factorial * ((1-2/2^(k+1))*z) := by
  rw [← integrate hz]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [kernel,eta,arg,ite_true,ev]
  push_cast
  ring_nf

theorem half_eq (k : ℕ) :
    (∫ s in Ioi (0:ℝ), kernel false k s) = k.factorial * Li (k+1) (1/2) := by
  rw [← integrate_half]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp [kernel,half,arg,ev]

theorem basel : series 1 (π^2/6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa [series] using h

theorem log_eq :
    (∫ s in Ioi (0:ℝ), kernel false 0 s) = Nat.factorial 0 * log 2 := by
  simpa only [zero_add,Li_one_one_half] using half_eq 0

theorem verify {alt : Bool} {k : ℕ} {z : ℝ}
    (hz : (∫ s in Ioi (0:ℝ), kernel alt k s) = k.factorial * z)
    (m b : ℕ) (t : ℤ)
    (h : t * (2^m * D k m) < 10^b * value alt k m ∧
        10^b * (value alt k m + D k m) < (t+1) * (2^m * D k m)) :
    (t:ℝ)/10^b < z ∧ z < ((t:ℝ)+1)/10^b := by
  obtain ⟨hl,hu⟩ := bounds alt k m hz
  have hd : 0 < (D k m:ℝ) := common_pos _ _
  have hd' : 0 < (2:ℝ)^m * D k m := by positivity
  have ht : (t:ℝ)*(2^m * (D k m:ℝ)) < 10^b * value alt k m := by exact_mod_cast h.1
  have hv : (10:ℝ)^b * (value alt k m + (D k m:ℝ)) < ((t:ℝ)+1) * (2^m * D k m) := by
    exact_mod_cast h.2
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> apply lt_of_mul_lt_mul_right _ hd'.le
  · linarith only [ht.trans_le (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 10^b))]
  · linarith only [(mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 10^b)).trans_lt hv]

end
end QFT.MomentBounds
end
