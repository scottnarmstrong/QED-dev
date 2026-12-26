/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchSpace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four possible ports of an order-nine Wick vertex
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

abbrev Site (N : ℕ) := Option (Fin N)
abbrev Pin (N : ℕ) := Site N × ℕ
abbrev Fer (nf : ℕ) (κ : Fin N → Wick.VertexKind) := Fin nf ⊕ Wick.FermionVertex κ
abbrev Pho (na : ℕ) (κ : Fin N → Wick.VertexKind) := Fin na ⊕ Wick.PhotonSlot κ

def kind (κ : Fin N → Wick.VertexKind) : Site N → Wick.VertexKind
  | none => .gauge
  | some t => κ t

def cost (g : Graded.Grading κ) : Site N → ℕ
  | none => 1
  | some t => OpenCatalogue.cost g t

def tag (g : Graded.Grading κ) (t : Site N) : SortKey := (kind κ t,cost g t)

def Live (nf na : ℕ) (κ : Fin N → Wick.VertexKind) (a : Pin N) :=
  a.2 ∈ if a.1 = none then boundary nf na else fields (kind κ a.1)

theorem boundary_iff (j : ℕ) :
    j ∈ boundary nf na ↔ (0 < nf ∧ (j = 0 ∨ j = 1)) ∨ (2 ≤ j ∧ j-2 < na) := by
  have hv : j ∈ (List.range na).map (· + 2) ↔ 2 ≤ j ∧ j-2 < na := by
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      omega
    · rintro ⟨hj,h⟩
      exact ⟨j-2,h,Nat.sub_add_cancel hj⟩
  simp only [boundary]
  split
  · rw [hv]
    omega
  · rw [List.mem_cons,List.mem_append,hv,List.mem_singleton]
    omega

theorem positive (g : Graded.Grading κ) (t : Site N) : 0 < cost g t := by
  cases t with
  | none => exact Nat.zero_lt_one
  | some t => exact OpenCatalogue.positive g t

theorem candidate {v : Site N} (h : cost g v ≤ 9) : tag g v ∈ kinds := by
  cases v with
  | none => simp [tag,kind,cost,kinds]
  | some v =>
    change OpenCatalogue.cost g v ≤ 9 at h
    change (κ v,OpenCatalogue.cost g v) ∈ kinds
    by_cases hk : κ v = .gauge
    · simp [OpenCatalogue.cost,hk,Wick.VertexKind.order,kinds]
    rw [OpenCatalogue.cost,dite_eq_left hk] at h ⊢
    generalize g ⟨v,hk⟩ = m at h ⊢
    revert h hk
    cases κ v <;> simp [kinds,Wick.VertexKind.order] <;> omega

def siteF : Fer nf κ → Site N := Sum.elim (fun _ => none) (fun v => some v.val)
def incoming (x : Fer nf κ) : Pin N := (siteF x,1)
def outgoing (x : Fer nf κ) : Pin N := (siteF x,0)
def light : Pho na κ → Pin N :=
  Sum.elim (fun i => (none,i.val+2)) (fun s => (some s.1,s.2.val+2))

theorem site_inj (hn : nf ≤ 1) : Function.Injective (@siteF nf N κ) := by
  rintro (i|x) (j|y) h
  · exact congrArg Sum.inl (unique_ext hn i j)
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Option.some.inj h))

theorem light_inj : Function.Injective (@light na N κ) := by
  rintro (i|x) (j|y) h
  · exact congrArg Sum.inl (Fin.ext (Nat.add_right_cancel (congrArg Prod.snd h)))
  · cases h
  · cases h
  · exact congrArg Sum.inr (ps_ext (Option.some.inj (congrArg Prod.fst h))
      (Nat.add_right_cancel (congrArg Prod.snd h)))

theorem light_pos (s : Pho na κ) : 2 ≤ (light s).2 := by
  cases s with
  | inl i => exact Nat.le_add_left ..
  | inr s => exact Nat.le_add_left ..

theorem live_f (x : Fer nf κ) : Live nf na κ (outgoing x) ∧ Live nf na κ (incoming x) := by
  cases x with
  | inl i =>
    change 0 ∈ boundary nf na ∧ 1 ∈ boundary nf na
    have := i.isLt
    rw [boundary_iff,boundary_iff]
    omega
  | inr x =>
    change 0 ∈ fields (κ x.val) ∧ 1 ∈ fields (κ x.val)
    have hk := x.property
    revert hk
    cases κ x.val <;> simp [fields]

theorem live_p (x : Pho na κ) : Live nf na κ (light x) := by
  cases x with
  | inl i =>
    change i.val+2 ∈ boundary nf na
    rw [boundary_iff]
    omega
  | inr x =>
    change x.2.val+2 ∈ fields (κ x.1)
    have hl := x.2.isLt
    generalize x.2.val = j at hl ⊢
    revert hl
    cases κ x.1 <;> simp [fields,Wick.VertexKind.photonSlots]
    omega

theorem classify {a : Pin N} (h : Live nf na κ a) :
    (∃ x : Fer nf κ, a = outgoing x) ∨ (∃ x : Fer nf κ, a = incoming x) ∨
      (∃ s : Pho na κ, a = light s) := by
  obtain ⟨_|i,j⟩ := a
  · change j ∈ boundary nf na at h
    rcases boundary_iff j |>.mp h with ⟨hn,rfl|rfl⟩ | ⟨hj,hi⟩
    · exact .inl ⟨.inl ⟨0,hn⟩,rfl⟩
    · exact .inr (.inl ⟨.inl ⟨0,hn⟩,rfl⟩)
    · exact .inr (.inr ⟨.inl ⟨j-2,hi⟩,Prod.ext rfl (Nat.sub_add_cancel hj).symm⟩)
  change j ∈ fields (κ i) at h
  have h₀ : (j=0 ∧ κ i ≠ .photonCt) ∨ (j=1 ∧ κ i ≠ .photonCt) ∨
      (2 ≤ j ∧ j-2 < (κ i).photonSlots) := by
    revert h
    cases κ i <;> simp [fields,Wick.VertexKind.photonSlots] <;> omega
  rcases h₀ with ⟨rfl,hi⟩|⟨rfl,hi⟩|⟨hj,hi⟩
  · exact .inl ⟨.inr ⟨i,hi⟩,rfl⟩
  · exact .inr (.inl ⟨.inr ⟨i,hi⟩,rfl⟩)
  · exact .inr (.inr ⟨.inr ⟨i,⟨j-2,hi⟩⟩,Prod.ext rfl (Nat.sub_add_cancel hj).symm⟩)

inductive Wire (C : Contraction nf na κ) : Pin N → Pin N → Prop
  | forw (x : Fer nf κ) : Wire C (outgoing x) (incoming (C.1.1 x))
  | back (x : Fer nf κ) : Wire C (incoming (C.1.1 x)) (outgoing x)
  | photon (s : Pho na κ) : Wire C (light s) (light (C.1.2 s))

theorem pair_up (C : Contraction nf na κ) {a : Pin N} (h : Live nf na κ a) :
    ∃ b, Wire C a b := by
  rcases classify h with ⟨x,rfl⟩|⟨x,rfl⟩|⟨s,rfl⟩
  · exact ⟨_,.forw _⟩
  · have hh := Wire.back (C:=C) (C.1.1.symm x)
    rw [Equiv.apply_symm_apply] at hh
    exact ⟨_,hh⟩
  · exact ⟨_,.photon _⟩

end Search
end Campaign

end
end QED.OrderNine
end
