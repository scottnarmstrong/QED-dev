/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchExtend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal lines and their endpoints at a closed leaf
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink
namespace Search

variable {nf na N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}
variable {s : State} {u : ℕ → Site N} {x y : Port}

def left : Line C → Pin N
  | .inl f => incoming (nf:=nf) (.inr f.tail)
  | .inr g => light (na:=na) (.inr g.val)

def right : Line C → Pin N
  | .inl f => outgoing (nf:=nf) (.inr f.val)
  | .inr g => light (na:=na) (.inr g.head)

theorem endpoint (l : Line C) : (left l).1 = some l.ends.1 ∧
    (right l).1 = some l.ends.2 := by
  cases l <;> exact ⟨rfl,rfl⟩

theorem head_eq (g : PhotonLine C) : Sum.inr g.head = C.1.2 (.inr g.val) :=
  Sum.inr_getRight _ _

theorem head_lt (g : PhotonLine C) : Wick.photonKey g.val < Wick.photonKey g.head := by
  obtain ⟨t,he,hl⟩ := g.property
  rwa [Sum.inr.inj ((head_eq g).trans he)]

theorem connected_pins (l : Line C) : Wire C (left l) (right l) := by
  cases l with
  | inl f =>
    have h : Sum.inr f.tail = C.1.1 (.inr f.val) := Sum.inr_getRight _ _
    rw [left,right,h]
    exact .back _
  | inr g =>
    rw [left,right,head_eq]
    exact .photon _

theorem ends_inj [Rooted nf na] {f g : Line C}
    (h : left f = left g ∧ right f = right g ∨ left f = right g ∧ right f = left g) :
    f = g := by
  rcases f with f|f <;> rcases g with g|g <;> rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact congrArg Sum.inl (Subtype.ext (Sum.inr.inj (site_inj (nf:=nf) (Rooted.fermion (na:=na)) (show
      siteF (.inr f.val) = siteF (.inr g.val) from congrArg Prod.fst hb))))
  · exact (Nat.zero_ne_one (congrArg Prod.snd hb)).elim
  · exact (light_ne_in _ _ ha.symm).elim
  · exact (light_ne_in _ _ ha.symm).elim
  · exact (light_ne_in _ _ ha).elim
  · exact (light_ne_out _ _ ha).elim
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (light_inj ha)))
  · have ha' : f.val = g.head := Sum.inr.inj (light_inj ha)
    have hb' : f.head = g.val := Sum.inr.inj (light_inj hb)
    have hh := head_lt f
    rw [ha',hb'] at hh
    exact (not_lt_of_ge (head_lt g).le hh).elim

def onLink (u : ℕ → Site N) (a b : Pin N) (e : Link) :=
  (pin u e.1 = a ∧ pin u e.2 = b) ∨ (pin u e.1 = b ∧ pin u e.2 = a)

namespace Fits
variable [Rooted nf na]
variable (h : Fits C g s u) (hz : s.todo = [])
include h hz

theorem recorded {a b : Pin N} (hw : Wire C a b) (ha : a.1 ∈ seen s u) :
    ∃ e ∈ s.links, onLink u a b e := by
  obtain ⟨i,hi,he⟩ := seen_iff.mp ha
  let z : Port := (i,a.2)
  have hp : pin u z = a := Prod.ext he rfl
  have hf : fixed s z := by
    by_contra hn
    have hm := (h.free z).mpr ⟨hi,hp.symm ▸ hw.symm.valid,hn⟩
    simp [hz] at hm
  obtain ⟨e,he',ha'⟩ := hf
  have hw' := (h.sound e he').2.2
  refine ⟨e,he',?_⟩
  rcases ha' with h₀|h₁
  · rw [h₀] at hp
    exact .inl ⟨hp,hw'.unique hw hp⟩
  · rw [h₁] at hp
    exact .inr ⟨hw'.symm.unique hw hp,hp⟩

theorem expanded {a b : Pin N} (hw : Wire C a b) (ha : a.1 ∈ seen s u) :
    b.1 ∈ seen s u := by
  obtain ⟨e,he,hh⟩ := h.recorded hz hw ha
  obtain ⟨hi,hj,_⟩ := h.sound e he
  apply seen_iff.mpr
  rcases hh with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact ⟨_,hj,rfl⟩
  · exact ⟨_,hi,rfl⟩

theorem propagate (l : Line C) :
    some l.ends.1 ∈ seen s u ↔ some l.ends.2 ∈ seen s u := by
  rw [← (endpoint l).1,← (endpoint l).2]
  exact ⟨h.expanded hz (connected_pins l), h.expanded hz (connected_pins l).symm⟩

end Fits

end Search
end Campaign

end
end QED.OrderNine
end
