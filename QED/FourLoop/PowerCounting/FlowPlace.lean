/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowLines
public import QED.TwoLoop.RoutingChange
public import QED.GradedProof.X0LoopCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Putting line values at the corresponding vertices and photon slots
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

section
variable {ι α X M : Type*} [Zero X]

/-- Extend by zero outside the image. -/
def place (p : ι → α) (f : ι → X) (a : α) := Function.extend p f 0 a

theorem placed {p : ι → α} (hp : Function.Injective p) (f : ι → X) (i : ι) :
    place p f (p i) = f i := hp.extend_apply _ _ _

theorem absent {p : ι → α} {a : α} (h : ∀ i, p i ≠ a) (f : ι → X) :
    place p f a = 0 := by
  simp [place,Function.extend,not_exists.mpr h]

theorem present {p : ι → α} {f : ι → X} {a : α} (h : place p f a ≠ 0) :
    ∃ i, p i = a := by
  by_contra! hn
  exact h (absent hn _)

variable [Fintype α] [Fintype ι] [DecidableEq α]
theorem place_prod [CommMonoid M] {p : ι → α} (hp : Function.Injective p)
    (f : ι → X) (g : α → X → M) (hg : ∀ a, g a 0 = 1) :
    ∏ a, g a (place p f a) = ∏ i, g (p i) (f i) := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image p))
    (f:=fun a => g a (place p f a)) (by
      intro a _ ha
      rw [absent (fun i hi => ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)),hg]),
    Finset.prod_image hp.injOn]
  exact Finset.prod_congr rfl fun i _ => by rw [placed hp]

theorem place_sum [AddCommMonoid M] {p : ι → α} (hp : Function.Injective p)
    (f : ι → X) (g : α → X → M) (hg : ∀ a, g a 0 = 0) :
    ∑ a, g a (place p f a) = ∑ i, g (p i) (f i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p))
    (f:=fun a => g a (place p f a)) (by
      intro a _ ha
      rw [absent (fun i hi => ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)),hg]),
    Finset.sum_image hp.injOn]
  exact Finset.sum_congr rfl fun i _ => by rw [placed hp]
end

theorem sigma (f : FermionLine C) : C.1.1 (.inr f.1) = .inr f.tail :=
  (Sum.inr_getRight _ _).symm

theorem tail_inj : Function.Injective (FermionLine.tail (C:=C)) :=
  fun f g h => Subtype.ext (Sum.inr.inj (C.1.1.injective (by rw [sigma,sigma,h])))

theorem photon (g : PhotonLine C) : C.1.2 (.inr g.1) = .inr g.head :=
  (Sum.inr_getRight _ _).symm

theorem back (g : PhotonLine C) : C.1.2 (.inr g.head) = .inr g.1 :=
  (congrArg C.1.2 (photon g).symm).trans (C.2 _).1

theorem key_lt (g : PhotonLine C) : Wick.photonKey g.1 < Wick.photonKey g.head := by
  obtain ⟨b,h,hb⟩ := g.2
  rwa [Sum.inr.inj ((photon g).symm.trans h)]

theorem away (g h : PhotonLine C) : g.1 ≠ h.head := by
  intro he
  have hh : g.head = h.1 := Sum.inr.inj ((photon g).symm.trans
    ((congrArg C.1.2 (congrArg Sum.inr he)).trans (back h)))
  have h1 := key_lt g
  rw [he,hh] at h1
  exact (key_lt h).not_ge h1.le

theorem head_inj : Function.Injective (PhotonLine.head (C:=C)) :=
  fun g h e => Subtype.ext (Sum.inr.inj (C.1.2.injective (by rw [photon,photon,e])))

def side : PhotonLine C ⊕ PhotonLine C → Wick.PhotonSlot κ :=
  Sum.elim PhotonLine.head Subtype.val

theorem side_inj : Function.Injective (side (C:=C)) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (head_inj h)
  · exact (away b a h.symm).elim
  · exact (away a b h).elim
  · exact congrArg Sum.inr (Subtype.ext h)

end
end QED.PowerCounting
end
