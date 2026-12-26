/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowActive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauge endpoints detect all homogeneous fermion and photon transfers
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

variable {X : Type} [AddCommGroup X] {k : Line C → X}

theorem zero_currents (hc : External C) (h : Balanced k)
    (hs : ∀ a : Wick.PhotonSlot κ, κ a.1 ≠ .photonCt → current k a = 0) :
    ∀ a, current k a = 0 := by
  let p (t : Fin N) := ∃ a : Wick.PhotonSlot κ, a.1 = t ∧ current k a ≠ 0
  have hp (t) (ht : p t) : κ t = .photonCt := by
    obtain ⟨a,rfl,ha⟩ := ht
    exact of_not_not fun hn => ha (hs a hn)
  have obs (a : Wick.PhotonSlot κ) : p a.1 ↔ current k a ≠ 0 := by
    refine ⟨fun ha => ?_,fun ha => ⟨a,rfl,ha⟩⟩
    obtain ⟨b,hb,hn⟩ := ha
    exact pair_move h b a hb (hp b.1 ⟨b,rfl,hn⟩) hn
  have hf (f : FermionLine C) : p f.1.1 ↔ p f.tail.1 :=
    iff_of_false (fun h => f.1.2 (hp _ h)) (fun h => f.tail.2 (hp _ h))
  have hg (g : PhotonLine C) : p g.1.1 ↔ p g.head.1 := by
    rw [obs g.1,obs g.head,head,foot,ne_eq,neg_eq_zero]
  intro a
  by_contra ha
  have all := across hc.connected p hf hg ((obs a).mpr ha)
  rcases hc.some_leg with ⟨i,t,_⟩|⟨j,b,hb⟩
  · exact t.2 (hp _ (all t.1))
  · exact (obs b).mp (all _) (external_photon k hb)

theorem no_fermion_ring (hc : External C) (h : Balanced k)
    (hs : ∀ v, κ v ≠ .fermionCt → right k v = 0)
    (ht : ∀ v, κ v ≠ .fermionCt → left k v = 0) : ∀ v, right k v = 0 := by
  have hw (v) : right k v = left k v := by
    by_cases e : κ v = .fermionCt
    · exact fermion h e
    · rw [hs v e,ht v e]
  let p (v : Fin N) := right k v ≠ 0
  have stop_at (a : Wick.PhotonSlot κ) : ¬p a.1 := by
    have h₁ : κ a.1 ≠ .fermionCt := by
      have hm := a.2.isLt
      exact fun he => by simp [he,Wick.VertexKind.photonSlots] at hm
    exact not_not.mpr (hs _ h₁)
  have hf (f : FermionLine C) : p f.1.1 ↔ p f.tail.1 := by
    simp only [p,right_at,hw f.tail.1,left_at]
  have hg (g : PhotonLine C) : p g.1.1 ↔ p g.head.1 :=
    iff_of_false (stop_at _) (stop_at _)
  intro v
  by_contra hv
  have all := across hc.connected p hf hg hv
  rcases hc.some_leg with ⟨i,t,ht⟩|⟨j,b,_⟩
  · exact all _ ((hw _).trans (external_tail k ht))
  · exact stop_at b (all _)

theorem even_split {M : Type} [AddCommMonoid M] (k : Line C → X) (w : X → M) (hz : w 0 = 0) :
    ∑ v, w (right k v) = ∑ v, w (left k v) := by
  unfold right left
  exact (place_sum start_inj _ (fun _ x => w x) (fun _ => hz)).trans
    (place_sum stop_inj _ (fun _ x => w x) (fun _ => hz)).symm

end
end QED.PowerCounting
end
