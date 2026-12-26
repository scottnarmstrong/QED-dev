/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicFold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A certified scalar limit for two insertions on one photon of a two-loop host
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.Chain QED.ChainPilot.Same QED.ChainPilot.Same.Folded
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine
open QFT.Corner (J Has inside square prod_mem reparam)
open QFT.Fold

/-- The pointwise line used in each radial term integrates to the full
squared physical-plus-regulator bubble with all three photon factors. -/
theorem line_identity (R : PV) {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 0 < q) :
    Has square (applyTo (mixed R) (factor (fun T => line3 1 a b T q)))
      (Third.line R 3 a b q) := by
  have e : (fun T => line3 1 a b T q) = fun T => Third.radial 1 a b T q :=
    funext fun _ => original ha hab hq.le
  rw [e]
  exact Third.transfer R hq a b

/-- The third adjacent factor is harmless after integration of the full
subtracted radial sum. Both expressions use the very same cutoff assignment.
There is no small-error assertion for an individual divergent term. -/
theorem extra_vanishes {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m)
    {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X =>
      Integrable (effective P X) ν ∧ Integrable (Folded.effective P X) ν ∧
      |(∫ u, effective P X u - Folded.effective P X u ∂ν)| < η := by
  apply Cutoffs.zip (ordered he hm (half_pos hη)) (Folded.ordered he hm (half_pos hη))
  intro X _ _ h k
  refine ⟨h.1,k.1,?_⟩
  rw [integral_sub h.1 k.1]
  refine (abs_sub_le (readout P X) value (Folded.readout P X)).trans_lt ?_
  rw [abs_sub_comm value]
  exact (add_lt_add h.2 k.2).trans_eq (add_halves η)

/-- The result concerns the explicitly defined radial functional. Its
identification with a selected order-nine amplitude is `Test`. -/
theorem scalar_result (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    -0.07345215351888869 < Same.value ∧ Same.value < -0.07345215351888816 ∧
      ∀ η : ℝ, 0 < η → Cutoffs P fun X =>
        Integrable (effective P X) ν ∧ |readout P X - Same.value| < η :=
  ⟨Same.enclosure.1, Same.enclosure.2, fun _ => ordered he hm⟩

end
end QED.ChainPilot.Cubic
end
