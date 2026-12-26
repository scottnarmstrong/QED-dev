/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendCurrent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Routing one unit without repeating an edge after any single deletion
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

/-- All reached vertices can be supplied by paths supported entirely on the
reached set. A new endpoint can therefore be attached by an unused edge. -/
def Reached (S : Set (Line C)) (u : Fin N) (T : Set (Fin N)) :=
  ∀ v ∈ T, ∃ f, UnitPath S u v f ∧ ∀ i, f i ≠ 0 → i.ends.1 ∈ T ∧ i.ends.2 ∈ T

variable {S : Set (Line C)} {u v w : Fin N}

theorem add_vertex {T : Set (Fin N)} (h : Reached S u T) (hv : v ∈ T)
    (hj : Joined C S v w) : Reached S u (insert w T) := by
  by_cases hw : w ∈ T
  · rwa [Set.insert_eq_of_mem hw]
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|hx
  · obtain ⟨f,hf,hs⟩ := h v hv
    obtain ⟨e,he,hc⟩ := hj
    obtain ⟨r,hr,hd⟩ := change hc
    have hew : e.ends.1 = x ∨ e.ends.2 = x := by rcases hc with H|H <;> simp [H]
    have h0 : f e = 0 := by
      by_contra hn
      apply hw
      rcases hew with H|H
      · exact H ▸ (hs e hn).1
      · exact H ▸ (hs e hn).2
    refine ⟨_,hf.extend he h0 hr hd,fun i hi => ?_⟩
    by_cases hi' : i = e
    · subst i; rcases hc with H|H <;> simp [H,hv]
    · have := hs i (by simpa [step,hi'] using hi)
      exact ⟨.inr this.1,.inr this.2⟩
  · obtain ⟨f,hf,hs⟩ := h x hx
    exact ⟨f,hf,fun i hi => ⟨.inr (hs i hi).1,.inr (hs i hi).2⟩⟩

theorem reachable (h : Relation.ReflTransGen (Joined C S) u v) :
    ∃ T, v ∈ T ∧ Reached S u T := by
  induction h with
  | refl =>
    refine ⟨{u},Set.mem_singleton _,?_⟩
    rintro v (rfl : v = u)
    exact ⟨0,⟨by simp,by simp,by simp⟩,by simp⟩
  | tail _ hj ih =>
    obtain ⟨T,hv,ht⟩ := ih
    exact ⟨_,Set.mem_insert _ _,add_vertex ht hv hj⟩

theorem path (h : Relation.ReflTransGen (Joined C S) u v) :
    ∃ f, UnitPath S u v f := by
  obtain ⟨T,hv,ht⟩ := reachable h
  obtain ⟨f,hf,_⟩ := ht v hv
  exact ⟨f,hf⟩

theorem reverse_walk (h : Relation.ReflTransGen (Joined C S) u v) :
    Relation.ReflTransGen (Joined C S) v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e,he,h⟩ := he
    exact .head ⟨e,he,h.symm⟩ ih

theorem detour (hc : IsOnePI C) (e : Line C) (x y : Fin N) :
    ∃ f, UnitPath {e} x y f := by
  apply path
  have ha : Relation.ReflTransGen (Joined C {e}) e.ends.1 e.ends.2 := not_not.mp (hc.2.2 e)
  induction hc.2.1 x y with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨f,_,h⟩ := he
    by_cases hs : f = e
    · subst f
      apply ih.trans
      rcases h with h|h
      · rw [h] at ha; exact ha
      · rw [h] at ha; exact reverse_walk ha
    · exact .tail ih ⟨f,hs,h⟩

end
end QED.PowerCounting
end
