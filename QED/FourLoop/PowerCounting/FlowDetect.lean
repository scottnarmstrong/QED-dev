/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowRings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every loop momentum is determined by the incoming fermions at gauge vertices
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

def readsSpin (f : FermionLine C) := κ f.1.1 ≠ .fermionCt
def readsPhoton (a : Wick.PhotonSlot κ) := κ a.1 ≠ .photonCt

variable {X : Type} [AddCommGroup X] {k : Line C → X}

theorem other_end (h : Balanced k) (hs : ∀ v, κ v ≠ .fermionCt → right k v = 0) :
    ∀ v, κ v ≠ .fermionCt → left k v = 0 := by
  classical
  let w (x : X) : ℝ := if x = 0 then 0 else 1
  have hz : w 0 = 0 := by simp [w]
  have hpos (v : Fin N) (_ : v ∈ Finset.univ) : 0 ≤ w (left k v) - w (right k v) := by
    by_cases he : κ v = .fermionCt
    · rw [fermion h he,sub_self]
    · rw [hs _ he,hz,sub_zero]
      unfold w
      split <;> norm_num
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp
    (by rw [Finset.sum_sub_distrib,even_split k w hz,sub_self])
  intro v hv
  have he := h0 v (Finset.mem_univ _)
  rw [hs _ hv,hz,sub_zero] at he
  by_contra hu
  simp [w,hu] at he

theorem photon_vanish (h : ∀ a, current k a = 0) (g : PhotonLine C) : k (.inr g) = 0 :=
  (head k g).symm.trans (h g.head)

theorem no_transfer (h : Balanced k) (hs : ∀ a, current k a = 0) (v : Fin N) :
    right k v = left k v := by simpa [flux,hs,sub_eq_zero] using h v

theorem spin_zero (hc : External C) (h : Balanced k)
    (hs : ∀ f : FermionLine C, readsSpin f → k (.inl f) = 0) : k = 0 := by
  have hw : ∀ v, κ v ≠ .fermionCt → right k v = 0 := by
    intro v hv
    by_contra ho
    obtain ⟨f,hf⟩ := present ho
    subst v
    exact ho ((right_at k f).trans (hs f hv))
  have ht := other_end h hw
  have hg : ∀ a, current k a = 0 := by
    refine zero_currents hc h fun a ha => ?_
    have hx : κ a.1 ≠ .fermionCt := by
      have hm := a.2.isLt
      exact fun he => by simp [he,Wick.VertexKind.photonSlots] at hm
    rw [at_vertex h a ha,hw _ hx,ht _ hx,sub_zero]
  funext l
  cases l with
  | inl f => exact (right_at k f).symm.trans (no_fermion_ring hc h hw ht _)
  | inr g => exact photon_vanish hg g

theorem evaluate_zero (C : Contraction nf na κ) : evaluate C 0 = 0 := by
  funext f
  simp [evaluate,reading]

theorem spin (hc : External C) (x : Fin (n C) → ℝ)
    (hs : ∀ f : FermionLine C, readsSpin f → evaluate C x (.inl f) = 0) : x = 0 :=
  separate C ((spin_zero hc (load hc.connected x) hs).trans (evaluate_zero C).symm)

end
end QED.PowerCounting
end
