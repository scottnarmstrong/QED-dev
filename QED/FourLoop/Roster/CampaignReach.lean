/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignKey
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every connected vertex is reached and its relabeling is unique
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

variable {v : List (Fin N)}

theorem grow_iff {t : Fin N} :
    t ∈ grow C v ↔ t ∈ v ∨ ∃ u ∈ v, t ∈ neighbors C u := by
  simp only [grow,List.mem_reverse,List.mem_dedup,List.mem_append,List.mem_flatMap]

theorem inc : v ⊆ grow C v := fun _ ht => grow_iff.mpr (.inl ht)

theorem photon_neighbor {a b : Wick.PhotonSlot κ} (h : C.1.2 (.inr a) = .inr b) :
    b.1 ∈ neighbors C a.1 := by
  have hv : a.2.val = 0 ∨ a.2.val = 1 := by
    have hl : a.2.val < 2 := a.2.isLt.trans_le (by cases κ a.1 <;> decide)
    omega
  have hc : b.1 ∈ (contact C a.1 a.2.val).map Prod.fst := by
    rw [contact,dite_eq_left a.2.isLt]
    change b.1 ∈ (portAt a.1
      (C.1.2 (.inr a))).map Prod.fst
    rw [h]
    exact List.mem_singleton_self _
  rw [neighbors,List.mem_append,List.mem_append]
  rcases hv with ht|ht <;> rw [ht] at hc
  · exact .inl (.inr hc)
  · exact .inr hc

def live (v : List (Fin N)) : Set (Fin nf ⊕ Wick.FermionVertex κ) :=
  {x | ∀ t ∈ destination x, t ∈ v}

theorem live_iff (x : Wick.FermionVertex κ) :
    Sum.inr x ∈ live (nf:=nf) v ↔ x.1 ∈ v := by
  change (∀ t ∈ [x.1], t ∈ v) ↔ _
  simp

theorem root_single [Rooted nf na] (hc : IsOnePI C) : ∃ t, roots C = [t] := by
  rw [roots]
  by_cases h : 0 < nf
  · rw [dite_eq_left h]
    cases he : C.1.1 (.inl ⟨0,h⟩) with
    | inl i => exact (hc.1.1 _ _ he).elim
    | inr x => exact ⟨x.1,rfl⟩
  have p : 0 < na := by have := Rooted.exists_field (nf:=nf) (na:=na); omega
  rw [dite_eq_right h,dite_eq_left p]
  cases he : C.1.2 (.inl ⟨0,p⟩) with
  | inl i => exact (hc.1.2 _ _ he).elim
  | inr x => exact ⟨x.1,rfl⟩

variable [Rooted nf na]

theorem closed_on (hr : roots C ⊆ v) (h : grow C v ⊆ v) :
    Set.MapsTo C.1.1 (live v) (live v) := by
  rintro (i|x) hx
  · have hi : 0 < nf := Nat.zero_lt_of_lt i.isLt
    have he : i = ⟨0,hi⟩ := Fin.ext (by have := Rooted.fermion (nf:=nf) (na:=na); simp; omega)
    subst i
    rw [roots,dite_eq_left hi] at hr
    exact fun _ ht => hr ht
  · intro u hu
    apply h
    refine grow_iff.mpr (.inr ⟨x.1,(live_iff (nf:=nf) x).mp hx,?_⟩)
    rw [neighbors,List.mem_append,List.mem_append]
    refine .inl (.inl ?_)
    rw [forward,dite_eq_right x.2]
    exact hu

theorem constant_on_line (hr : roots C ⊆ v) (h : grow C v ⊆ v) (f : Line C) :
    f.ends.1 ∈ v ↔ f.ends.2 ∈ v := by
  rcases f with f|f
  · change f.tail.1 ∈ v ↔ f.1.1 ∈ v
    rw [← live_iff (nf:=nf),← live_iff (nf:=nf),show Sum.inr f.tail = C.1.1 (.inr f.1) from
      Sum.inr_getRight _ _]
    have he := closed_on hr h
    refine ⟨fun hu => ?_,fun hu => he hu⟩
    obtain ⟨k,hk⟩ := (Equiv.Perm.SameCycle.refl C.1.1 (.inr f.1)).apply_left.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    exact hk ▸ he.iterate k hu
  · have hv : C.1.2 (.inr f.1) = .inr f.head := (Sum.inr_getRight _ _).symm
    have hw : C.1.2 (.inr f.head) = .inr f.1 := by rw [← hv,(C.2 _).1]
    exact ⟨fun hu => h (grow_iff.mpr (.inr ⟨_,hu,photon_neighbor hv⟩)),
      fun hu => h (grow_iff.mpr (.inr ⟨_,hu,photon_neighbor hw⟩))⟩

theorem all_of_closed (hc : IsOnePI C) (hr : roots C ⊆ v) (h : grow C v ⊆ v) (t : Fin N) :
    t ∈ v := by
  obtain ⟨a,he⟩ := root_single hc
  have ha := hr (show a ∈ roots C by rw [he]; simp)
  have ht := hc.2.1 a t
  induction ht with
  | refl => exact ha
  | @tail u w _ hu ih =>
    obtain ⟨f,_,hf⟩ := hu
    have he := constant_on_line hr h f
    rcases hf with hf|hf <;> rw [hf] at he
    · exact he.mp ih
    · exact he.mpr ih

def layer (C : Contraction nf na κ) (m : ℕ) := (grow C)^[m] (roots C)

omit [Rooted nf na] in
theorem layer_step (m : ℕ) : layer C (m+1) = grow C (layer C m) := by
  rw [layer,Function.iterate_succ_apply',layer]

omit [Rooted nf na] in
theorem layer_inc (m : ℕ) : roots C ⊆ layer C m := by
  induction m with
  | zero => exact List.Subset.refl _
  | succ m ih => rw [layer_step]; exact fun _ ht => inc (ih ht)

omit [Rooted nf na] in
theorem layer_nodup (m : ℕ) : (layer C m).Nodup := by
  cases m with
  | zero =>
    change (roots C).Nodup
    unfold roots
    split
    · cases C.1.1 (.inl _) <;> simp [destination]
    split
    · cases C.1.2 (.inl _) <;> simp
    exact List.nodup_nil
  | succ m => rw [layer_step,grow,List.nodup_reverse]; exact List.nodup_dedup _

theorem layer_enough (hc : IsOnePI C) (m : ℕ) :
    (∀ t, t ∈ layer C m) ∨ m < (layer C m).length := by
  induction m with
  | zero =>
    right
    change 0 < (roots C).length
    obtain ⟨t,h⟩ := root_single hc
    rw [h]
    exact Nat.zero_lt_one
  | succ m ih =>
    rw [layer_step]
    by_cases h : grow C (layer C m) ⊆ layer C m
    · exact .inl fun t => inc (all_of_closed hc (layer_inc m) h t)
    right
    have he : (layer C m).length < (grow C (layer C m)).length := by
      by_contra! hn
      exact h (((layer_nodup m).subperm inc).perm_of_length_le hn).symm.subset
    rcases ih with h₀|h₀
    · exact (h fun t _ => h₀ t).elim
    · omega

omit [Rooted nf na] in
theorem visit_nodup (C : Contraction nf na κ) : (visit C).Nodup := layer_nodup N

theorem covers (hc : IsOnePI C) (t : Fin N) : t ∈ visit C := by
  refine (layer_enough hc N).resolve_right ?_ t
  exact not_lt.mpr ((layer_nodup _).length_le_card.trans_eq (Fintype.card_fin N))

theorem full (hc : IsOnePI C) : (visit C).length = N :=
  le_antisymm ((visit_nodup C).length_le_card.trans_eq (Fintype.card_fin N))
    (by
      have h : List.finRange N ⊆ visit C := fun t _ => covers hc t
      simpa using (List.nodup_finRange N).length_le_of_subset h)

theorem free (hc : IsOnePI C) {π π' : Equiv.Perm (Fin N)}
    (h : ∀ t, κ' (π t) = κ t) (h' : ∀ t, κ' (π' t) = κ t)
    (he : relabelK π h C = relabelK π' h' C) : π = π' := by
  have hv := congrArg visit he
  rw [visit_relabel,visit_relabel] at hv
  exact Equiv.ext fun t => List.map_inj_left.mp hv t (covers hc t)


end Campaign

end
end QED.OrderNine
end
