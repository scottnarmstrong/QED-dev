/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous momentum identities at all four vertex kinds
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

variable {X : Type} [AddCommGroup X] {k : Line C → X}

def first (t : Fin N) (h : κ t = .photonCt) : Wick.PhotonSlot κ :=
  ⟨t,0,by simp [h,Wick.VertexKind.photonSlots]⟩

def second (t : Fin N) (h : κ t = .photonCt) : Wick.PhotonSlot κ :=
  ⟨t,1,by simp [h,Wick.VertexKind.photonSlots]⟩

theorem pair_slots {t : Fin N} (h : κ t = .photonCt) (i : Fin (κ t).photonSlots) :
    (⟨t,i⟩ : Wick.PhotonSlot κ) = first t h ∨ (⟨t,i⟩ : Wick.PhotonSlot κ) = second t h := by
  have h₂ : (κ t).photonSlots = 2 := by simp [h,Wick.VertexKind.photonSlots]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hq|hq
  · left; exact congrArg (Sigma.mk t) (Fin.ext hq)
  · right; exact congrArg (Sigma.mk t) (Fin.ext hq)

theorem pair_product {M : Type*} [CommMonoid M] {t : Fin N} (h : κ t = .photonCt)
    (f : Wick.PhotonSlot κ → M) :
    ∏ i : Fin (κ t).photonSlots, f ⟨t,i⟩ = f (first t h) * f (second t h) := by
  have h₂ : 2 = (κ t).photonSlots := by simp [h,Wick.VertexKind.photonSlots]
  rw [← Equiv.prod_comp (finCongr h₂) (fun i => f ⟨t,i⟩),Fin.prod_univ_two]
  rfl

theorem no_spin (k : Line C → X) {t : Fin N} (h : κ t = .photonCt) :
    right k t = 0 ∧ left k t = 0 := by
  constructor
  · exact absent (p:=start) (fun f he => f.1.2 ((congrArg κ he).trans h)) _
  · exact absent (p:=stop) (fun f he => f.tail.2 ((congrArg κ he).trans h)) _

theorem opposite (hk : Balanced k) {t : Fin N} (h : κ t = .photonCt) :
    current k (second t h) = -current k (first t h) := by
  have hv := hk t
  have h₂ : 2 = (κ t).photonSlots := by simp [h,Wick.VertexKind.photonSlots]
  rw [(no_spin k h).1,(no_spin k h).2,sub_zero,zero_add,flux,
    ← Equiv.sum_comp (finCongr h₂) (fun i => current k ⟨t,i⟩),Fin.sum_univ_two] at hv
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hv)

theorem fermion (hk : Balanced k) {t : Fin N} (h : κ t = .fermionCt) :
    right k t = left k t := by
  have h₀ : (κ t).photonSlots = 0 := by simp [h,Wick.VertexKind.photonSlots]
  have hu : flux k t = 0 := by
    unfold flux
    refine Finset.sum_eq_zero fun i _ => ?_
    have := i.isLt
    omega
  have hv := hk t
  rwa [hu,add_zero,sub_eq_zero] at hv

theorem only_current (k : Line C → X) (a : Wick.PhotonSlot κ)
    (ha : κ a.1 ≠ .photonCt) : flux k a.1 = current k a := by
  have hh : (κ a.1).photonSlots ≤ 1 := by
    revert ha
    cases κ a.1 <;> simp [Wick.VertexKind.photonSlots]
  unfold flux
  rw [Finset.sum_eq_single a.2]
  · intro b _ hn
    exact (hn (Fin.ext (by omega))).elim
  · simp

theorem at_vertex (hk : Balanced k) (a : Wick.PhotonSlot κ)
    (ha : κ a.1 ≠ .photonCt) : current k a = left k a.1 - right k a.1 := by
  have h := hk a.1
  rw [only_current k a ha] at h
  rw [eq_neg_of_add_eq_zero_right h,neg_sub]

end
end QED.PowerCounting
end
