/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters lifted jointly to complex external momenta
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

abbrev Data (r : ℕ) := Fin r → Vec
abbrev Plane (r : ℕ) := Fin r → CVec
variable {r : ℕ}

def into (x : Data r) : Plane r := fun i => cv (x i)

@[simp] theorem into_zero : into (0 : Data r) = 0 := by
  funext i j
  simp [into,cv]

theorem into_diff : Differentiable ℝ (into (r:=r)) := by
  unfold into cv
  fun_prop

theorem into_cont : Continuous (into (r:=r)) := into_diff.continuous

def Lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (u : Data r → E) :=
  ∃ U : Plane r → E, Differentiable ℂ U ∧ ∀ t : Data r, U (into t) = u t

namespace Lift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {u v : Data r → E}

theorem const (c : E) : Lift (r:=r) (fun _ => c) :=
  ⟨fun _ => c,differentiable_const c,fun _ => rfl⟩

theorem add (hu : Lift u) (hv : Lift v) : Lift (fun t => u t + v t) := by
  obtain ⟨U,hU,he⟩ := hu
  obtain ⟨V,hV,hf⟩ := hv
  exact ⟨fun z => U z + V z,hU.add hV,fun t => by simp only [he,hf]⟩

theorem sub (hu : Lift u) (hv : Lift v) : Lift (fun t => u t - v t) := by
  obtain ⟨U,hU,he⟩ := hu
  obtain ⟨V,hV,hf⟩ := hv
  exact ⟨fun z => U z - V z,hU.sub hV,fun t => by simp only [he,hf]⟩

theorem mul {a b : Data r → ℂ} (ha : Lift a) (hb : Lift b) :
    Lift (fun t => a t * b t) := by
  obtain ⟨U,hU,he⟩ := ha
  obtain ⟨V,hV,hf⟩ := hb
  exact ⟨fun z => U z * V z,hU.mul hV,fun t => by simp only [he,hf]⟩

theorem continuous (hu : Lift u) : Continuous u := by
  obtain ⟨U,hU,he⟩ := hu
  rw [show u = U ∘ into from (funext he).symm]
  exact hU.continuous.comp into_cont

theorem prod {ι : Type*} (s : Finset ι) (f : ι → Data r → ℂ)
    (h : ∀ i, Lift (f i)) : Lift (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (1:ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

end Lift

end
end QED.PowerCounting.Joint
end
