/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Following the open fermion line between the external legs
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
variable {B : Contraction 1 na κ}

structure Ends (B : Contraction 1 na κ) where
  source : Wick.FermionVertex κ
  target : Wick.FermionVertex κ
  enter : B.1.1 (.inr source) = .inl 0
  leave : B.1.1 (.inl 0) = .inr target

theorem endpoints (hc : ExternalsAttached B) : Nonempty (Ends B) := by
  obtain ⟨s,hs⟩ := B.1.1.surjective (.inl 0)
  rcases s with i|s
  · exact absurd hs (hc.1 _ _)
  cases he : B.1.1 (.inl 0) with
  | inl j => exact absurd he (hc.1 _ _)
  | inr t => exact ⟨⟨s,t,hs,he⟩⟩

def blocked (B : Contraction 1 na κ) : Set (Line B) :=
  Set.range (Sum.inr : PhotonLine B → Line B)

theorem open_walk (e : Ends B) :
    Relation.ReflTransGen (Joined B (blocked B)) e.target.1 e.source.1 := by
  let p : SpinEnds B → Prop := Sum.elim (fun _ => True) (fun t =>
    Relation.ReflTransGen (Joined B (blocked B)) e.target.1 t.1)
  have forward' (a : SpinEnds B) (h : p a) : p (B.1.1 a) := by
    rcases a with i|t
    · rw [Subsingleton.elim i 0,e.leave]
      exact Relation.ReflTransGen.refl
    cases he : B.1.1 (.inr t) with
    | inl j => trivial
    | inr s =>
      let f : FermionLine B := ⟨t,by simp [he]⟩
      have eq : f.tail = s := Sum.inr.inj ((sigma f).symm.trans he)
      refine Relation.ReflTransGen.tail h ⟨.inl f,?_,.inr ?_⟩
      · simp [blocked]
      · change (f.tail.1,t.1) = (s.1,t.1)
        rw [eq]
  have hpow (i : ℕ) : p ((B.1.1 ^ i) (.inl 0)) := by
    induction i with
    | zero => exact True.intro
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact forward' _ ih
  have hs : B.1.1.SameCycle (.inl 0) (.inr e.source) := by
    rw [← e.enter]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_left
  obtain ⟨i,hi⟩ := hs.exists_nat_pow_eq
  have h := hpow i
  rw [hi] at h
  exact h

theorem spin_path (e : Ends B) :
    ∃ f, UnitPath (blocked B) e.source.1 e.target.1 f :=
  path (reverse_walk (open_walk e))

end
end QED.PowerCounting
end
