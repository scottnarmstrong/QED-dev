/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowVertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A connected diagram with external legs has no isolated rings of two-leg vertices
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

/-- Connectivity and an attached external leg suffice. -/
structure External (C : Contraction nf na κ) : Prop where
  connected : VerticesConnected C
  attached : ExternalsAttached C
  leg : 0 < nf + na

theorem External.of_one (h : IsOnePI C) (hp : 0 < nf + na) : External C :=
  ⟨h.2.1,h.1,hp⟩

theorem across (hc : VerticesConnected C) (p : Fin N → Prop)
    (hf : ∀ f : FermionLine C, p f.1.1 ↔ p f.tail.1)
    (hg : ∀ g : PhotonLine C, p g.1.1 ↔ p g.head.1)
    {u : Fin N} (hu : p u) (v : Fin N) : p v := by
  have move {i j : Fin N} (h : Joined C ∅ i j) : p i ↔ p j := by
    obtain ⟨f,_,h⟩ := h
    have he : p f.ends.1 ↔ p f.ends.2 := by
      cases f with
      | inl l => exact (hf l).symm
      | inr l => exact hg l
    rcases h with h|h
    · rw [h] at he; exact he
    · rw [h] at he; exact he.symm
  induction hc u v with
  | refl => exact hu
  | tail _ h ih => exact (move h).mp ih

variable {X : Type} [AddCommGroup X] {k : Line C → X}

theorem external_photon (k : Line C → X) {j : Fin na} {a : Wick.PhotonSlot κ}
    (h : C.1.2 (.inl j) = .inr a) : current k a = 0 := by
  apply absent
  rintro (g|g) hg
  · have ho : g.head = a := hg
    have hh := C.1.2.injective (((photon g).trans (congrArg Sum.inr ho)).trans h.symm)
    cases hh
  · have ho : g.1 = a := hg
    have hh := C.1.2.injective (((back g).trans (congrArg Sum.inr ho)).trans h.symm)
    cases hh

theorem external_tail (k : Line C → X) {i : Fin nf} {t : Wick.FermionVertex κ}
    (h : C.1.1 (.inl i) = .inr t) : left k t.1 = 0 := by
  apply absent
  intro f hf
  have e : f.tail = t := Subtype.ext hf
  have hh := C.1.1.injective (((sigma f).trans (congrArg Sum.inr e)).trans h.symm)
  cases hh

theorem external_head (k : Line C → X) {i : Fin nf} {t : Wick.FermionVertex κ}
    (h : C.1.1 (.inr t) = .inl i) : right k t.1 = 0 := by
  apply absent
  intro f hf
  have e : f.1 = t := Subtype.ext hf
  have hh := (sigma f).symm.trans ((congrArg C.1.1 (congrArg Sum.inr e)).trans h)
  cases hh

theorem External.some_leg (hc : External C) :
    (∃ (i : Fin nf) (t : Wick.FermionVertex κ), C.1.1 (.inl i) = .inr t) ∨
    (∃ (j : Fin na) (a : Wick.PhotonSlot κ), C.1.2 (.inl j) = .inr a) := by
  by_cases h : 0 < nf
  · let i : Fin nf := ⟨0,h⟩
    cases e : C.1.1 (.inl i) with
    | inl j => exact (hc.attached.1 _ _ e).elim
    | inr t => exact .inl ⟨i,t,e⟩
  · have := hc.leg
    let j : Fin na := ⟨0,by omega⟩
    cases e : C.1.2 (.inl j) with
    | inl l => exact (hc.attached.2 _ _ e).elim
    | inr a => exact .inr ⟨j,a,e⟩

theorem pair_move (h : Balanced k) (a b : Wick.PhotonSlot κ)
    (he : a.1 = b.1) (hp : κ a.1 = .photonCt) (ha : current k a ≠ 0) :
    current k b ≠ 0 := by
  rcases a with ⟨t,i⟩
  rcases b with ⟨s,j⟩
  change t = s at he
  subst s
  rcases pair_slots hp i with e|e <;> rw [e] at ha <;>
    rcases pair_slots hp j with d|d <;> rw [d] <;>
    simp only [opposite h hp,ne_eq,neg_eq_zero] at ha ⊢ <;> exact ha

end
end QED.PowerCounting
end
