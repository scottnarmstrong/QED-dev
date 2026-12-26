/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real flows, oriented edges and the graph conservation equations
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical

def drain (C : Contraction nf na κ) : (Line C → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun f v := ∑ e, ((if e.ends.2 = v then f e else 0) - (if e.ends.1 = v then f e else 0))
  map_add' := by
    intro f g
    ext v
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  map_smul' := by
    intro a f
    ext v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring

def delta (i : Fin N) : Fin N → ℝ := fun v => if i = v then 1 else 0

def step (e : Line C) (r : ℝ) : Line C → ℝ := fun f => if f=e then r else 0

theorem step_change (e : Line C) (r : ℝ) :
    drain C (step e r) = r • (delta e.ends.2 - delta e.ends.1) := by
  ext v
  change (∑ f, ((if f.ends.2 = v then step e r f else 0) -
    (if f.ends.1 = v then step e r f else 0))) = _
  rw [Finset.sum_eq_single e]
  · simp only [step,delta,ite_true,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    split_ifs <;> ring
  · intro f _ hf
    simp [step,hf]
  · simp

theorem change {u v : Fin N} {e : Line C}
    (h : e.ends = (u,v) ∨ e.ends = (v,u)) :
    ∃ r : ℝ, |r| = 1 ∧ drain C (step e r) = delta v - delta u := by
  rcases h with h|h
  · exact ⟨1,abs_one,by rw [step_change,h,one_smul]⟩
  · exact ⟨-1,by simp,by rw [step_change,h,neg_one_smul,neg_sub]⟩

def UnitPath (S : Set (Line C)) (u v : Fin N) (f : Line C → ℝ) :=
  drain C f = delta v - delta u ∧ (∀ i ∈ S, f i = 0) ∧ ∀ i, |f i| ≤ 1

theorem UnitPath.reverse {S : Set (Line C)} {u v : Fin N} {f : Line C → ℝ}
    (h : UnitPath S u v f) : UnitPath S v u (-f) := by
  exact ⟨by rw [map_neg,h.1,neg_sub],fun i hi => by simp [h.2.1 i hi],
    fun i => by simpa using h.2.2 i⟩

theorem UnitPath.extend {S : Set (Line C)} {u v w : Fin N} {f : Line C → ℝ}
    (h : UnitPath S u v f) {e : Line C} (he : e ∉ S) (hf : f e = 0) {r : ℝ} (hr : |r| = 1)
    (hd : drain C (step e r) = delta w - delta v) :
    UnitPath S u w (f + step e r) := by
  refine ⟨by rw [map_add,h.1,hd]; abel,?_,?_⟩
  · intro i hi
    have hn : i ≠ e := fun g => he (g ▸ hi)
    simp [h.2.1 i hi,step,hn]
  · intro i
    by_cases hx : i = e
    · subst i; simp [hf,step,hr]
    · simpa [step,hx] using h.2.2 i

end
end QED.PowerCounting
end
