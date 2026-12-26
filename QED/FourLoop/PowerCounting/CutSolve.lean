/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutChoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous flows on finite graphs with continuously varying bounds
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {α E X : Type} [DecidableEq α] {a : E → α × α} {s : α → ℝ} {k : E → ℝ}
variable {U : Finset E} {e : E} {S T : Finset α}
variable [Fintype α]
variable [TopologicalSpace X] {b : X → α → ℝ} {w : X → E → ℝ}

theorem no_edges (hf : feasible a s k ∅) (h : ∑ v, s v = 0) (v : α) : s v = 0 := by
  have h₁ : s v ≤ 0 := by simpa [capacity] using hf {v}
  have h₂ : ∑ u ∈ ({v} : Finset α)ᶜ, s u ≤ 0 := by simpa [capacity] using hf {v}ᶜ
  have hu := Finset.sum_compl_add_sum {v} s
  rw [Finset.sum_singleton,h] at hu
  exact le_antisymm h₁ (by linarith)

theorem solve (a : E → α × α) (U : Finset E)
    (hw : ∀ i, Continuous (fun x => w x i)) (hk : ∀ x i, 0 ≤ w x i)
    (hb : ∀ v, Continuous (fun x => b x v)) (h0 : ∀ x, ∑ v, b x v = 0)
    (hf : ∀ x, feasible a (b x) (w x) U) :
    ∃ f : X → E → ℝ, Continuous f ∧ (∀ x i, |f x i| ≤ w x i) ∧
      ∀ x v, ∑ i ∈ U, sign a {v} i * f x i = b x v := by
  classical
  induction U using Finset.induction_on generalizing b with
  | empty =>
    exact ⟨fun _ _ => 0,continuous_const,fun x i => by simpa using hk x i,
      fun x v => by simp [no_edges (hf x) (h0 x) v]⟩
  | @insert e U he ih =>
    let u (x : X) := choose a (b x) (w x) U e
    let r (x : X) := remainder a (b x) (w x) U e
    have hu : Continuous u := choose_cont a U e hb hw
    have hr (v : α) : Continuous (fun x => r x v) :=
      (hb v).sub (continuous_const.mul hu)
    have hz (x : X) : ∑ v, r x v = 0 := by
      unfold r
      rw [payment,h0]
      simp [sign,bit]
    obtain ⟨f,hc,hk',hf'⟩ := ih hr hz (fun x => after he (hf x) (hk x))
    let g (x : X) (i : E) := if i = e then u x else f x i
    refine ⟨g,continuous_pi fun i => ?_,?_,?_⟩
    · by_cases hi : i = e
      · simpa [g,hi] using hu
      · simpa [g,hi,Function.comp_def] using ((continuous_apply i).comp hc)
    · intro x i
      by_cases hi : i = e
      · simpa [g,hi,u] using fits he (hf x) (hk x)
      · simpa [g,hi] using hk' x i
    · intro x v
      have hh : ∑ i ∈ U, sign a {v} i * g x i = r x v := by
        refine Eq.trans (Finset.sum_congr rfl ?_) (hf' x v)
        intro i hi
        have hn : i ≠ e := fun ht => he (ht ▸ hi)
        simp [g,hn]
      rw [Finset.sum_insert he,hh]
      simp [r,remainder,g,u]

end
end QED.PowerCounting.Network
end
