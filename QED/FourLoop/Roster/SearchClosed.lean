/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchRecord
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connectedness forces the search to expose every vertex and spend the entire grade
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

def Indexing (s : State) (u : ℕ → Site N) (v : Site N → ℕ) :=
  ∀ t, v t ≤ s.n ∧ u (v t) = t

namespace Fits
variable [Rooted nf na]
variable (h : Fits C g s u) (hz : s.todo = []) (hc : IsOnePI C)
include h hz hc

theorem reached (v : Site N) : v ∈ seen s u := by
  cases v with
  | none => exact h.exterior
  | some v =>
    have hw₀ : ∃ p q : Pin N, Wire C p q ∧ p.1 = none := by
      by_cases hn : 0 < nf
      · exact ⟨_,_,.forw (.inl ⟨0,hn⟩),rfl⟩
      have he := Rooted.exists_field (nf:=nf) (na:=na)
      exact ⟨_,_,.photon (.inl ⟨0,by omega⟩),rfl⟩
    obtain ⟨p,q,hw,hp⟩ := hw₀
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists.mp (hw.exterior hc.1 hp)
    have hi : some a ∈ seen s u := ha.symm ▸ h.expanded hz hw (hp.symm ▸ h.exterior)
    induction hc.2.1 a v with
    | refl => exact hi
    | tail _ hj ih =>
      obtain ⟨l,_,hl⟩ := hj
      have hp := h.propagate hz l
      rcases hl with hf|hf
      · rw [hf] at hp
        exact hp.mp ih
      · rw [hf] at hp
        exact hp.mpr ih

theorem full : seen s u = Finset.univ := Finset.eq_univ_of_forall (h.reached hz hc)

theorem count : s.n = N := by
  have he : (seen s u).card = (Finset.range (s.n+1)).card := by
    refine Finset.card_image_iff.mpr ?_
    intro i hi j hj he
    exact h.inj i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he
  rw [h.full hz hc,Finset.card_range,Finset.card_univ,Fintype.card_option,
    Fintype.card_fin] at he
  exact Nat.succ.inj he.symm

theorem spent : s.remaining = 0 := by
  have he := h.money
  rw [h.full hz hc,total_money g] at he
  exact Nat.add_left_cancel he

theorem numbered : ∃ v, Indexing s u v := by
  have w (t : Site N) : ∃ i, i ≤ s.n ∧ u i = t := seen_iff.mp (h.reached hz hc t)
  exact ⟨fun t => (w t).choose,fun t => (w t).choose_spec⟩

omit hz hc [Rooted nf na] in
theorem back {v : Site N → ℕ} (hv : Indexing s u v) {i : ℕ} (hi : i ≤ s.n) :
    v (u i) = i := h.inj _ (hv _).1 _ hi (hv _).2

omit hz hc [Rooted nf na] in
theorem for_index {v : Site N → ℕ} (hv : Indexing s u v)
    {i : ℕ} (hi : i ≤ s.n) (h₀ : i ≠ 0) : ∃ a, v (some a) = i := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists.mp ((h.zero_only hi).not.mpr h₀)
  exact ⟨a,ha.symm ▸ h.back hv hi⟩

end Fits

end Search
end Campaign

end
end QED.OrderNine
end
