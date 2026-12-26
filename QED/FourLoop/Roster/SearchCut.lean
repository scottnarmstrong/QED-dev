/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchClosed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A genuine one-particle irreducible contraction crosses every nontrivial cut twice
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

theorem cross_path {a b : Fin N} {S : Set (Line C)} (color : Fin N → Bool)
    (hp : Relation.ReflTransGen (WickModel.Joined C S) a b)
    (hne : color a ≠ color b) :
    ∃ f ∉ S, color f.ends.1 ≠ color f.ends.2 := by
  induction hp with
  | refl => exact (hne rfl).elim
  | @tail b c _ hj ih =>
    by_cases hb : color a = color b
    · obtain ⟨f,hf,he⟩ := hj
      refine ⟨f,hf,?_⟩
      rw [hb] at hne
      rcases he with he | he
      · rw [he]
        exact hne
      · rw [he]
        exact Ne.symm hne
    · exact ih hb

theorem two_cross (hc : IsOnePI C) {a b : Fin N} (color : Fin N → Bool)
    (hne : color a ≠ color b) :
    ∃ f g : Line C, f ≠ g ∧ color f.ends.1 ≠ color f.ends.2 ∧
      color g.ends.1 ≠ color g.ends.2 := by
  obtain ⟨f,_,hf⟩ := cross_path color (hc.2.1 a b) hne
  have hp : Relation.ReflTransGen (WickModel.Joined C {f}) f.ends.1 f.ends.2 :=
    Classical.byContradiction (hc.2.2 f)
  obtain ⟨g,hg,he⟩ := cross_path color hp hf
  exact ⟨f,g,fun h => hg (Set.mem_singleton_iff.mpr h.symm),hf,he⟩

theorem tiny {α : Type} {l : List α} (h : l.length ≤ 1) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  match l with
  | [] => exact (List.not_mem_nil hx).elim
  | [_] => exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm
  | _::_::_ => simp at h

theorem same_link [Rooted nf na] {f g : Line C} {e : Link} (hw : onLink u (left f) (right f) e)
    (hw' : onLink u (left g) (right g) e) : f = g := by
  apply ends_inj
  rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hw' with ⟨hc,hd⟩|⟨hc,hd⟩
  · exact .inl ⟨ha.symm.trans hc,hb.symm.trans hd⟩
  · exact .inr ⟨ha.symm.trans hc,hb.symm.trans hd⟩
  · exact .inr ⟨hb.symm.trans hd,ha.symm.trans hc⟩
  · exact .inl ⟨hb.symm.trans hd,ha.symm.trans hc⟩

namespace Fits
variable [Rooted nf na]
variable (h : Fits C g s u) (hz : s.todo = []) (hc : IsOnePI C) {m : ℕ}
include h hz hc

theorem crossed {v : Site N → ℕ} (hv : Indexing s u v) (f : Line C)
    (he : side m (v (some f.ends.1)) ≠ side m (v (some f.ends.2))) :
    ∃ e ∈ s.links.filter (crosses m), onLink u (left f) (right f) e := by
  obtain ⟨e,he',hw⟩ := h.recorded hz (connected_pins f) (h.reached hz hc _)
  refine ⟨e,List.mem_filter.mpr ⟨he',?_⟩,hw⟩
  obtain ⟨hi,hj,_⟩ := h.sound _ he'
  rw [crosses,Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne,bne_iff_ne,bne_iff_ne]
  have aux {i : ℕ} {t : Fin N} (hi : i ≤ s.n) (ha : u i = some t) :
      i ≠ 0 ∧ v (some t) = i :=
    ⟨fun e => Option.some_ne_none t (ha.symm.trans ((h.zero_only hi).mpr e)),
      (congrArg v ha.symm).trans (h.back hv hi)⟩
  obtain ⟨hl,hr⟩ := endpoint f
  rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨h₁,h₂⟩ := aux hi ((congrArg Prod.fst ha).trans hl)
    obtain ⟨h₃,h₄⟩ := aux hj ((congrArg Prod.fst hb).trans hr)
    rw [h₂,h₄] at he
    exact ⟨⟨h₁,h₃⟩,he⟩
  · obtain ⟨h₁,h₂⟩ := aux hi ((congrArg Prod.fst ha).trans hr)
    obtain ⟨h₃,h₄⟩ := aux hj ((congrArg Prod.fst hb).trans hl)
    rw [h₂,h₄] at he
    exact ⟨⟨h₁,h₃⟩,Ne.symm he⟩

theorem no_cut (m : ℕ) : cut m s ≠ true := by
  rw [ne_eq,cut,Bool.and_eq_true,Bool.and_eq_true,List.any_eq_true,List.any_eq_true,
    decide_eq_true_eq]
  rintro ⟨⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩,hlen⟩
  obtain ⟨v,hv⟩ := h.numbered hz hc
  obtain ⟨a,ha⟩ := h.for_index hv (Nat.succ_le_of_lt (List.mem_range.mp hi))
    (Nat.succ_ne_zero _)
  obtain ⟨b,hb⟩ := h.for_index hv (Nat.succ_le_of_lt (List.mem_range.mp hj))
    (Nat.succ_ne_zero _)
  have hne : side m (v (some a)) ≠ side m (v (some b)) := by
    rw [ha,hb,hi']
    exact fun he => Bool.false_ne_true (by rwa [← he,Bool.not_true] at hj')
  obtain ⟨f,l,hfl,hf,hl⟩ := two_cross hc (a:=a) (b:=b) (fun t => side m (v (some t))) hne
  obtain ⟨e,he,he'⟩ := h.crossed hz hc hv (m:=m) f hf
  obtain ⟨w,hw,hw'⟩ := h.crossed hz hc hv (m:=m) l hl
  have hw'' := tiny hlen he hw
  subst w
  exact hfl (same_link he' hw')

end Fits

end Search
end Campaign

end
end QED.OrderNine
end
