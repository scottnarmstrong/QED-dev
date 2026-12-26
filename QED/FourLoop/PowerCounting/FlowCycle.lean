/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Injectivity using the photon slots and one reading per closed cycle
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

variable {X : Type} [AddCommGroup X] {k : Line C → X}

def passage (k : Line C → X) : SpinEnds C → X :=
  Sum.elim 0 (fun t => right k t.1)

theorem follows (h : Balanced k) (hs : ∀ a, current k a = 0) (a : SpinEnds C) :
    passage k (C.1.1 a) = passage k a := by
  rcases a with i | t
  · cases e : C.1.1 (.inl i) with
    | inl => rfl
    | inr u => exact (no_transfer h hs _).trans (external_tail k e)
  · cases e : C.1.1 (.inr t) with
    | inl i => exact (external_head k e).symm
    | inr u =>
      let f : FermionLine C := ⟨t,by rw [e];rfl⟩
      have hu : f.tail = u := Sum.inr.inj ((sigma f).symm.trans e)
      change right k u.1 = right k f.1.1
      rw [← hu]
      rw [no_transfer h hs f.tail.1,left_at,right_at]

theorem loop_zero (hc : External C) (h : Balanced k)
    (hs : ∀ a : Wick.PhotonSlot κ, readsPhoton a → current k a = 0)
    (c : Choice C) (hw : ∀ z, k (.inl (c z).1) = 0) : k = 0 := by
  have hp := zero_currents hc h hs
  have he := by_tag (passage k) (follows h hp) 0 (fun _ => rfl)
  have hu (f : FermionLine C) :
      k (.inl f) = (cycleOf f).elim 0 (fun z => passage k z.1.out) :=
    (right_at k f).symm.trans (he (.inr f.1))
  have hz (z : ClosedLoop C) : passage k z.1.out = 0 := by
    have ho := hu (c z).1
    rw [(c z).2] at ho
    exact ho.symm.trans (hw z)
  funext l
  cases l with
  | inr g => exact photon_vanish hp g
  | inl f =>
    rw [hu f]
    cases cycleOf f with
    | none => rfl
    | some z => exact hz z

theorem photon_zero (hc : External C) (x : Fin (n C) → ℝ)
    (hs : ∀ a : Wick.PhotonSlot κ, readsPhoton a → current (evaluate C x) a = 0)
    (c : Choice C) (hw : ∀ z, evaluate C x (.inl (c z).1) = 0) : x = 0 :=
  separate C ((loop_zero hc (load hc.connected x) hs c hw).trans (evaluate_zero C).symm)

end
end QED.PowerCounting
end
