/-
Released under Apache 2.0.
-/
module


public import QED.FourLoop.Statement.WardCentral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the two remaining estimates over arbitrary finite groups
-/

@[expose] public section

open Complex Filter Topology Matrix QED.Dirac
open QED.Graded QED.GradedProof.GEx2
open QED.WickModel (Params)
namespace QED.Numerical.Level.Ward
noncomputable section

abbrev Family := ℝ → ℝ → ℂ

structure Tests (e : ℝ) (S V : Family) : Prop where
  vanishes : Vanishes e S V
  nearby : Nearby V

variable {e : ℝ} {S V T W : Family}

theorem Tests.zero (e : ℝ) : Tests e 0 0 := by
  constructor
  · refine Eventually.of_forall fun _ => ?_
    unfold defect
    simp
  · intro η hη
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simpa

theorem Tests.add (h : Tests e S V) (g : Tests e T W) : Tests e (S+T) (V+W) := by
  constructor
  · filter_upwards [h.vanishes,g.vanishes] with t ht ht'
    have hl := ht.add ht'
    rw [zero_add] at hl
    exact hl.congr (fun ε => by simp only [defect,Pi.add_apply]; ring)
  · intro η hη
    filter_upwards [h.nearby _ (half_pos hη),g.nearby _ (half_pos hη)] with t ht ht'
    filter_upwards [ht,ht'] with ε he he'
    simp only [Pi.add_apply]
    rw [show (V t ε + W t ε + (V (-t) ε + W (-t) ε))/2 =
      (V t ε + V (-t) ε)/2 + (W t ε + W (-t) ε)/2 by ring]
    exact (dist_add_add_le _ _ _ _).trans_lt (by simpa using add_lt_add he he')

theorem Tests.sum {ι : Type} {S V : ι → Family} (s : Finset ι)
    (h : ∀ i ∈ s, Tests e (S i) (V i)) :
    Tests e (∑ i ∈ s, S i) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero e
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Neither radius is required to be uniform outside its stated filter. -/
theorem Tests.of_bounds
    (hp : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ (R : ℝ → ℂ) (r : ℝ → ℝ),
      (∀ᶠ ε in 𝓝[>] (0:ℝ), defect e S V t ε = (ε:ℂ)*R ε) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), ε * ‖R ε‖ ≤ r ε) ∧ Tendsto r (𝓝[>] 0) (𝓝 0))
    (hs : ∃ r : ℝ → ℝ, Tendsto r (𝓝[≠] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
       ‖V 0 ε - (V t ε + V (-t) ε)/2‖ ≤ r t) : Tests e S V := by
  obtain ⟨_,hr,he⟩ := hs
  refine ⟨?_,Nearby.of_estimate hr he⟩
  filter_upwards [hp] with t ht
  obtain ⟨_,_,hx,hy,hz⟩ := ht
  exact vanish_residue hx hy hz

end
end QED.Numerical.Level.Ward
end
