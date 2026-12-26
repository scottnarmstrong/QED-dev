/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchWire
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A partial exposure of an arbitrary graded contraction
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

def pin (u : ℕ → Site N) (x : Port) : Pin N := (u x.1,x.2)

def seen (s : State) (u : ℕ → Site N) : Finset (Site N) :=
  (Finset.range (s.n+1)).image u

def fixed (s : State) (x : Port) : Prop := ∃ e ∈ s.links, x = e.1 ∨ x = e.2

structure Fits (C : Contraction nf na κ) (g : Graded.Grading κ) (s : State) (u : ℕ → Site N) :
    Prop where
  base : u 0 = none
  inj : ∀ i ≤ s.n, ∀ j ≤ s.n, u i = u j → i = j
  tags : ∀ i ≤ s.n, tag g (u i) = s.tags i
  money : (∑ t ∈ seen s u, cost g t) + s.remaining = 1 + Graded.gradedOrder κ g
  free : ∀ a : Port, a ∈ s.todo ↔ a.1 ≤ s.n ∧ Live nf na κ (pin u a) ∧ ¬ fixed s a
  sound : ∀ e ∈ s.links, e.1.1 ≤ s.n ∧ e.2.1 ≤ s.n ∧ Wire C (pin u e.1) (pin u e.2)

theorem seen_iff {t : Site N} : t ∈ seen s u ↔ ∃ i ≤ s.n, u i = t := by
  simp only [seen,Finset.mem_image,Finset.mem_range,Nat.lt_succ_iff]

theorem begin_fit (C : Contraction nf na κ) (g : Graded.Grading κ) :
    Fits C g (start nf na (Graded.gradedOrder κ g)) (fun _ => none) := by
  constructor
  · rfl
  · simp [start]
  · intro i _
    rfl
  · simp [seen,start,cost,Finset.range_one]
  · rintro ⟨i,j⟩
    simp [start,Live,pin,fixed]
    aesop
  · simp [start]

theorem total_money (g : Graded.Grading κ) : (∑ t, cost g t) = 1 + Graded.gradedOrder κ g := by
  rw [Fintype.sum_option]
  change 1 + ∑ t, OpenCatalogue.cost g t = 1 + Graded.gradedOrder κ g
  rw [OpenCatalogue.sum_cost]

namespace Fits
variable (h : Fits C g s u)
include h

theorem exterior : none ∈ seen s u := seen_iff.mpr ⟨0,Nat.zero_le _,h.base⟩

theorem capacity (hg : Graded.gradedOrder κ g ≤ 9) {t : Site N} (ht : t ∉ seen s u) :
    cost g t ≤ s.remaining ∧ s.remaining ≤ 9 := by
  have he : ∑ v ∈ insert t (seen s u), cost g v ≤ ∑ v, cost g v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert ht,total_money g] at he
  have hu := Finset.single_le_sum (f:=cost g) (fun _ _ => Nat.zero_le _) h.exterior
  change 1 ≤ _ at hu
  have hh := h.money
  omega

theorem zero_only {i : ℕ} (hi : i ≤ s.n) : u i = none ↔ i = 0 :=
  ⟨fun e => h.inj _ hi _ (Nat.zero_le _) (e.trans h.base.symm),fun e => e ▸ h.base⟩

theorem unique {a b : Port} (ha : a.1 ≤ s.n) (hb : b.1 ≤ s.n)
    (he : pin u a = pin u b) : a = b :=
  Prod.ext (h.inj _ ha _ hb (congrArg Prod.fst he)) (congrArg (fun z : Pin N => z.2) he)

theorem discover [Rooted nf na] (hx : x ∈ s.todo) (hy : y.1 ≤ s.n) (hw : Wire C (pin u x) (pin u y)) :
    y ∈ s.todo := by
  refine (h.free _).mpr ⟨hy,hw.valid,?_⟩
  rintro ⟨e,he,h'⟩
  obtain ⟨h₁,h₂,hw'⟩ := h.sound e he
  have ha := (h.free x).mp hx
  apply ha.2.2
  rcases h' with rfl|rfl
  · exact ⟨e,he,.inr (h.unique ha.1 h₂ (hw.symm.unique hw' rfl))⟩
  · exact ⟨e,he,.inl (h.unique ha.1 h₁ (hw.symm.unique hw'.symm rfl))⟩

theorem old_ok (ha : ExternalsAttached C) (hx : x ∈ s.todo) (hy : y ∈ s.todo)
    (hw : Wire C (pin u x) (pin u y)) : old x y = true := by
  rw [old,Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne,bne_iff_ne]
  refine ⟨⟨fun e => hw.separate (congrArg (pin u) e),?_⟩,hw.kind_ok⟩
  intro e
  have x₀ : x.1 = 0 := by omega
  have y₀ : y.1 = 0 := by omega
  exact hw.exterior ha ((h.zero_only ((h.free _).mp hx).1).mpr x₀)
    ((h.zero_only ((h.free _).mp hy).1).mpr y₀)

theorem pair (hx : x ∈ s.todo) (hy : y ∈ s.todo)
    (hw : Wire C (pin u x) (pin u y)) : Fits C g (link s x y) u := by
  refine ⟨h.base,h.inj,h.tags,h.money,?_,?_⟩
  · intro a
    have eq : fixed (link s x y) a ↔ (a = x ∨ a = y) ∨ fixed s a := by
      simp only [fixed,link,List.mem_cons]
      constructor
      · rintro ⟨e,rfl|he,ha⟩
        · exact .inl ha
        · exact .inr ⟨e,he,ha⟩
      · rintro (he|⟨e,he,ha⟩)
        · exact ⟨_,.inl rfl,he⟩
        · exact ⟨e,.inr he,ha⟩
    rw [eq]
    simp only [link,List.mem_filter,Bool.and_eq_true,bne_iff_ne,h.free]
    tauto
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨((h.free _).mp hx).1,((h.free _).mp hy).1,hw⟩
    · exact h.sound e he

end Fits

end Search
end Campaign

end
end QED.OrderNine
end
