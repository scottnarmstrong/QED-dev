/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerChange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport through restrictions and null boundaries
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

theorem Same.gate {s : Set ℝ} {f g : ℝ → ℝ} (h : Same s f g)
    (hs : MeasurableSet s) (hi : s ⊆ J) : Same J (s.indicator f) g := by
  have hr := Measure.restrict_restrict_of_subset (μ:=volume) hi
  refine ⟨?_,?_,?_⟩
  · rw [IntegrableOn,integrable_indicator_iff hs,IntegrableOn,hr]
    exact h.1
  · rw [integral_indicator hs,hr]; exact h.2.1
  · rw [show (fun z => ‖s.indicator f z‖) = s.indicator (fun z => ‖f z‖) by
         funext z
         by_cases hz : z ∈ s <;> simp [hz],integral_indicator hs,hr]
    exact h.2.2

theorem avoid (x : ℝ) : ∀ᵐ t ∂μ, t ≠ x := by
  unfold μ
  apply ae_restrict_of_ae
  simp [ae_iff]

theorem off_diag : ∀ᵐ z ∂square, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · exact ae_of_all _ fun x => (avoid x).mono fun _ h => Ne.symm h
  · exact (measurableSet_eq_fun measurable_fst measurable_snd).compl

end
end QFT.Corner
end
