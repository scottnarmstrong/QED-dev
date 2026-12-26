/-
Released under Apache 2.0.
Portions adapted from QED/ChainProof/SetALinkIntVRot.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.BendContour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration with a translated energy contour at every loop order
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

/-- Translate separately on each spatial fiber, then rotate. No change of
the spatial variables or invariance under a Lorentz boost is invoked. -/
theorem deform (θ : Shift L) (G : CLoops L → ℂ)
    (hd : ∀ v τ, ∀ z ∈ rotRect 1, DifferentiableAt ℂ G (move θ z τ v))
    {g : Times L → ℝ} (hg : Integrable g)
    (hb : ∀ v, ∃ K, ∀ z ∈ rotRect 1, ∀ τ, ‖G (move θ z τ v)‖ ≤ K * g τ)
    (hk : Integrable fun x => G (bent θ x)) :
    (jointEnergyFirstIntegrable L fun x => G fun i => cv (x i)) ∧
    (jointEnergyFirstIntegral L fun x => G fun i => cv (x i)) = zeta ^ L * ∫ x, G (bent θ x) := by
  have hcont : ∀ z ∈ rotRect 1, ∀ v, Continuous fun τ => G (move θ z τ v) := fun z hz v =>
    continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp (f := fun τ => move θ z τ v)
      (hd v τ z hz).continuousAt (move_cont θ z v).continuousAt
  have hr : ∀ v, ∫ τ : Times L, G (fun i => cv (Fin.cons (τ i) (v i))) =
      zeta^L * ∫ τ, G (move θ zeta τ v) := by
    intro v
    obtain ⟨K, hK⟩ := hb v
    rw [← integral_add_right_eq_self (fun τ : Times L => G (fun i =>
      cv (Fin.cons (τ i) (v i)))) (θ v)]
    simp only [← move_one]
    exact integral_eq_rotate (f := fun z τ => G (move θ z τ v))
      (fun z τ r _ => by rw [move_dilate]) zero_lt_one (hg.const_mul K) hK
      (fun τ z hz => DifferentiableAt.comp (g := G) (f := fun w => move θ w τ v)
        z (hd v τ z hz) (move_diff θ τ v z))
      (fun z hz => (hcont z hz v).aestronglyMeasurable) (s:=1/2) (by norm_num) (by norm_num)
  have hj : ∀ v, (fun τ => G (bent θ (joinMomenta τ v))) = fun τ => G (move θ zeta τ v) := by
    intro v
    funext τ
    have ht : times (joinMomenta τ v) = τ := by funext i; simp [times,joinMomenta]
    have hv : spaces (joinMomenta τ v) = v := by funext i j; simp [spaces,joinMomenta,Fin.tail]
    rw [bent,ht,hv]
  have ha := join hk
  simp only [hj] at ha
  refine ⟨⟨fun v => ?_,?_⟩,?_⟩
  · obtain ⟨K,hK⟩ := hb v
    have h1 := one_mem_rotRect (zero_le_one' ℝ)
    have hi := (hg.const_mul K).mono' (hcont 1 h1 v).aestronglyMeasurable
      (Filter.Eventually.of_forall (hK 1 h1))
    simpa only [move_one,neg_add_cancel_right] using hi.comp_add_right (-θ v)
  · simp only [hr]
    exact ha.1.const_mul _
  · simp only [jointEnergyFirstIntegral,hr,integral_const_mul,ha.2]

end
end QED.PowerCounting
end
