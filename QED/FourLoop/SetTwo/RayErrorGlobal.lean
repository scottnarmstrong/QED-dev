/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorLocal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Logarithmic estimates for the error and its increments
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

theorem along : Tendsto (fun t : ℝ => (t⁻¹,t)) atTop photons := by
  have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop 0).mono fun t ht => inv_pos.mpr ht⟩
  exact h.prodMk tendsto_id

theorem uniform (w : Config P Φ rep m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in photons,
      (∀ x, 0 ≤ x → ‖remainder Φ rep P.e p.1 p.2 x‖ ≤ K*majW x) ∧
      (∀ x y, 1 ≤ y → y ≤ x → x ≤ 2*y →
        ‖remainder Φ rep P.e p.1 p.2 x - remainder Φ rep P.e p.1 p.2 y‖ ≤
          K*majW x*((x-y)/y)) := by
  obtain ⟨A,δ,R,hδ,hA⟩ := values w
  obtain ⟨B,σ,T,hσ,hB⟩ := increments w
  have val : ∀ᶠ p in photons, ∀ x, 0 ≤ x → ‖subQ Φ rep P.e p.1 p.2 x‖ ≤ A*majW x :=
    (range (R := R) hδ).mono fun p hp => hA p.1 p.2 hp.1 hp.2.1 hp.2.2
  have inc : ∀ᶠ p in photons, ∀ x y, 1 ≤ y → y ≤ x → x ≤ 2*y →
      ‖subQ Φ rep P.e p.1 p.2 x - subQ Φ rep P.e p.1 p.2 y‖ ≤ B*majW x*((x-y)/y) := by
    filter_upwards [range (R := T) hσ] with p hp
    intro x y hy hxy hx
    rw [diff]
    exact hB p.1 p.2 hp.1 hp.2.1 hp.2.2 x y hy hxy hx
  let K := 2*(|A|+|B|)
  refine ⟨K, by unfold K; positivity, ?_⟩
  filter_upwards [val,inc] with p hv hi
  constructor
  · intro x hx
    have hlim : ‖asmPolLim Φ rep P.e x‖ ≤ A*majW x :=
      le_of_tendsto (diag w hx).norm ((along.eventually val).mono fun t h => h x hx)
    refine (norm_sub_le _ _).trans ((add_le_add (hv x hx) hlim).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by unfold K; linarith [le_abs_self A,abs_nonneg B]) (majW_pos hx).le
  intro x y hy hxy hx
  have hy0 := zero_le_one.trans hy
  have hx0 := hy0.trans hxy
  have hlim : ‖asmPolLim Φ rep P.e x - asmPolLim Φ rep P.e y‖ ≤ B*majW x*((x-y)/y) :=
    le_of_tendsto ((diag w hx0).sub (diag w hy0)).norm
      ((along.eventually inc).mono fun t h => h x y hy hxy hx)
  unfold remainder
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (hi x y hy hxy hx) hlim).trans ?_)
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold K; linarith [le_abs_self B,abs_nonneg A])
      (majW_pos hx0).le) (div_nonneg (sub_nonneg.mpr hxy) hy0)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
