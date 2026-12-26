/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local form of conservation using the field slots
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

def start (f : FermionLine C) : Fin N := f.1.1
def stop (f : FermionLine C) : Fin N := f.tail.1

theorem start_inj : Function.Injective (start (C:=C)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem stop_inj : Function.Injective (stop (C:=C)) :=
  fun _ _ h => tail_inj (Subtype.ext h)

variable {X : Type} [AddCommGroup X]

def right (k : Line C → X) := place start (fun f => k (.inl f))
def left (k : Line C → X) := place stop (fun f => k (.inl f))
def current (k : Line C → X) :=
  place side (Sum.elim (fun g => k (.inr g)) (fun g => -k (.inr g)))

theorem right_at (k : Line C → X) (f : FermionLine C) : right k f.1.1 = k (.inl f) :=
  placed start_inj _ f
theorem left_at (k : Line C → X) (f : FermionLine C) : left k f.tail.1 = k (.inl f) :=
  placed stop_inj _ f

theorem head (k : Line C → X) (g : PhotonLine C) : current k g.head = k (.inr g) :=
  placed side_inj (Sum.elim (fun g => k (.inr g)) (fun g => -k (.inr g))) (.inl g)
theorem foot (k : Line C → X) (g : PhotonLine C) : current k g.1 = -k (.inr g) :=
  placed side_inj (Sum.elim (fun g => k (.inr g)) (fun g => -k (.inr g))) (.inr g)

theorem current_formula (k : Line C → X) (a : Wick.PhotonSlot κ) :
    current k a = ∑ g : PhotonLine C, ((if g.head = a then k (.inr g) else 0)
      - (if g.1 = a then k (.inr g) else 0)) := by
  have h := place_sum (side_inj (C:=C))
    (Sum.elim (fun g => k (.inr g)) (fun g => -k (.inr g)))
    (fun b x => if b = a then x else 0) (by simp)
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ a),Fintype.sum_sum_type] at h
  simpa [current,side,Finset.sum_add_distrib,sub_eq_add_neg,neg_ite] using! h

def flux (k : Line C → X) (v : Fin N) :=
  ∑ i : Fin (κ v).photonSlots, current k ⟨v,i⟩

def Balanced (k : Line C → X) := ∀ v, right k v - left k v + flux k v = 0

theorem sum_flux (k : Line C → X) (v : Fin N) :
    flux k v = ∑ g : PhotonLine C, ((if g.head.1 = v then k (.inr g) else 0)
      - (if g.1.1 = v then k (.inr g) else 0)) := by
  have h := place_sum (side_inj (C:=C))
    (Sum.elim (fun g => k (.inr g)) (fun g => -k (.inr g)))
    (fun b x => if b.1 = v then x else 0) (by simp)
  rw [Fintype.sum_sigma,Fintype.sum_sum_type] at h
  change (∑ t, ∑ i, if t = v then current k ⟨t,i⟩ else 0) = _ at h
  rw [Finset.sum_eq_single v] at h
  · simpa [flux,side,Finset.sum_add_distrib,sub_eq_add_neg,neg_ite] using! h
  · intro b _ hn
    simp [hn]
  · simp

theorem balanced (k : Line C → X)
    (h : ∀ v, ∑ f : Line C, ((if f.ends.2 = v then k f else 0)
      - (if f.ends.1 = v then k f else 0)) = 0) : Balanced k := by
  intro v
  have u := place_sum (start_inj (C:=C)) (fun f => k (.inl f))
    (fun t a => if t = v then a else 0) (by simp)
  have w := place_sum (stop_inj (C:=C)) (fun f => k (.inl f))
    (fun t a => if t = v then a else 0) (by simp)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at u w
  rw [sum_flux,right,left,u,w,← Finset.sum_sub_distrib]
  simpa only [Fintype.sum_sum_type,Line.ends,start,stop] using! h v

end
end QED.PowerCounting
end
