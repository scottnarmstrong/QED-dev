/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeavy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A two-variable dominated limit in the physical order of the photon cutoffs
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainProof.SetCRegDisp
variable {P X : Params}

/-- The exceptional set in the estimate may vary with the regulators.
The exceptional set for convergence may include the diagonal. -/
structure Control (F : Cut → Kernel) (K : Kernel) : Prop where
  bound : ∃ B : ℝ, ∀ᶠ p in photon, ∀ᵐ v ∂square, |F p v| ≤ B
  converge : ∀ᵐ v ∂square, Tendsto (fun p => F p v) photon (𝓝 (K v))

theorem Control.integral {F : Cut → Kernel} (h : Control F K)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hI : ∀ᶠ p in photon, Integrable (test f g (F p)) square) :
    Tendsto (fun p => ∫ v, test f g (F p) v ∂square) photon (𝓝 (∫ v, test f g K v ∂square)) := by
  obtain ⟨C,hc⟩ := h.bound
  refine tendsto_integral_filter_of_dominated_convergence (envelope f g C)
    (hI.mono fun _ hi => hi.aestronglyMeasurable) ?_ (envelope_int hf hg C) ?_
  · filter_upwards [hc] with p hp
    filter_upwards [hp] with v hv
    rw [test,Real.norm_eq_abs,abs_mul,abs_mul,envelope]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  · filter_upwards [h.converge] with v hv
    exact hv.const_mul _

theorem Control.integrate {F : Cut → Kernel} (h : Control F K) (R : PV)
    (hI : ∀ᶠ p in photon, Integrable (test (mixed R) (mixed R) (F p)) square) :
    Tendsto (fun p => against (mixed R) (F p)) photon (𝓝 (against (mixed R) K)) :=
  h.integral (mixed_int R) (mixed_int R) hI
end
end QED.ChainPilot.Twin
end
