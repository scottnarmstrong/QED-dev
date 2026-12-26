/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerVariable
public import QED.ChainProof.SetCKFormOCFinal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two equivalent scalar representations, before comparison to the regulated Wick sum
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Chain QED.ChainProof.SetCK

def euclidean (x : ℝ) := setCLambda x * piHat4 (x^2/(1-x))
def spectral (d : ℝ) := sigma d * setCKKernelPairSum (mass d)

theorem euclidean_formula (x : ℝ) :
    euclidean x = ∫ d, joint (x,d) ∂μ := by
  rw [euclidean,piHat4,interval_eq_Ioo]
  simp only [joint,integral_const_mul]
  rfl

theorem mass_lower {d : ℝ} (hd : d ∈ J) : 4 ≤ mass d := by
  have h : 0 < 1-d^2 := by nlinarith [hd.1,hd.2]
  rw [mass,le_div_iff₀ h]
  nlinarith

theorem spectral_formula {d : ℝ} (hd : d ∈ J) :
    spectral d = ∫ x, joint (x,d) ∂μ := by
  have hh : 0 < mass d := lt_of_lt_of_le (by norm_num) (mass_lower hd)
  rw [spectral,isSetCKStieltjes_proved _ hh,setCKStieltjes,interval_eq_Ioo,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only [joint]
  ring

theorem two_forms {x : ℝ} (h : Has square (density A B) x) :
    Has μ euclidean x ∧ Has μ spectral x := by
  have hh := lift_back h
  constructor
  · rw [show euclidean = fun x => ∫ d, joint (x,d) ∂μ from funext euclidean_formula]
    exact ⟨hh.1.integral_prod_left,(integral_prod _ hh.1).symm.trans hh.2⟩
  · have hg : spectral =ᵐ[μ] fun d => ∫ t, joint (t,d) ∂μ :=
      inside.mono fun _ hd => spectral_formula hd
    exact ⟨hh.1.integral_prod_right.congr hg.symm,
      (integral_congr_ae hg).trans ((integral_prod_symm _ hh.1).symm.trans hh.2)⟩

end
end QFT.Corner
end
