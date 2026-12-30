/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertLines
public import QED.FourLoop.PowerCounting.BendPath
public import QED.TwoLoop.LoopBoundTwoExact

/-!
# Irreducibility and loop count under subdivision
-/

@[expose] public section

open QED.WickModel QED.PowerCounting QED.PowerCounting.Network QED.TwoLoop.LoopBound
open Relation Equiv QED.TwoLoop.LoopBoundTwo
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable (f : FermionLine C)

private theorem oldLine_injective : Function.Injective (oldLine f) := by
  intro i j h
  rw [← lineAppend_old, ← lineAppend_old] at h
  exact Sum.inl.inj ((lineAppend f).injective h)

private theorem newLine_ne_old (i : Line C) : newLine f ≠ oldLine f i := by
  intro h
  rw [← lineAppend_new, ← lineAppend_old] at h
  have he := (lineAppend f).injective h
  cases he

private theorem edge_step {N' nf' na' : ℕ} {κ' : Fin N' → Wick.VertexKind}
    {B : Contraction nf' na' κ'} {S : Set (Line B)} (i : Line B) (hi : i ∉ S) :
    ReflTransGen (Joined B S) i.ends.1 i.ends.2 :=
  .single ⟨i, hi, .inl rfl⟩

private theorem lift_walk {T : Set (Line C)} {S : Set (Line (appendInsertion C f))}
    (ho : ∀ i ∉ T, oldLine f i ∉ S) (hn : (.inl f : Line C) ∉ T → newLine f ∉ S)
    {u v : Fin N} (h : ReflTransGen (Joined C T) u v) :
    ReflTransGen (Joined (appendInsertion C f) S) u.castSucc v.castSucc := by
  have step (i : Line C) (hi : i ∉ T) :
      ReflTransGen (Joined (appendInsertion C f) S) i.ends.1.castSucc i.ends.2.castSucc := by
    by_cases hm : i = .inl f
    · subst i
      have h₁ := edge_step (newLine f) (hn hi)
      have h₂ := edge_step (oldLine f (.inl f)) (ho _ hi)
      rw [newLine_ends] at h₁
      rw [oldLine_ends_marked] at h₂
      exact h₁.trans h₂
    · have hh := edge_step (oldLine f i) (ho i hi)
      rwa [oldLine_ends_other f i hm] at hh
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨i, hi, hends | hends⟩ := h
    · have hh := step i hi
      rw [hends] at hh
      exact ih.trans hh
    · have hh := reverse_walk (step i hi)
      rw [hends] at hh
      exact ih.trans hh

/-- Subdividing an internal fermion line preserves connectedness. -/
theorem appendInsertion_connected (hc : VerticesConnected C) :
    VerticesConnected (appendInsertion C f) := by
  intro u v
  have h (a b : Fin N) : ReflTransGen (Joined (appendInsertion C f) ∅)
      a.castSucc b.castSucc :=
    lift_walk f (fun _ _ => by simp) (fun _ => by simp) (hc a b)
  have he := edge_step (S := ∅) (newLine f) (by simp)
  rw [newLine_ends] at he
  rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last v with ⟨b, rfl⟩ | rfl
  · exact h a b
  · exact (h a f.tail.1).trans he
  · exact (reverse_walk he).trans (h f.tail.1 b)
  · exact .refl

private theorem detour_old (hc : IsOnePI C) (i : Line C) :
    ReflTransGen (Joined (appendInsertion C f) {oldLine f i})
      i.ends.1.castSucc i.ends.2.castSucc := by
  refine lift_walk f (fun j hj => ?_) (fun _ => ?_)
    (not_not.mp (hc.2.2 i))
  · intro h
    exact hj (Set.mem_singleton_iff.mpr (oldLine_injective f (Set.mem_singleton_iff.mp h)))
  · exact newLine_ne_old f i

private theorem detour_new (hc : IsOnePI C) :
    ReflTransGen (Joined (appendInsertion C f) {newLine f}) f.tail.1.castSucc
      f.1.1.castSucc := by
  refine lift_walk f (fun j _ => ?_) (fun h => ?_) (not_not.mp (hc.2.2 (.inl f)))
  · exact Ne.symm (newLine_ne_old f j)
  · exact (h (Set.mem_singleton _)).elim

/-- Inserting an ordinary photon vertex on a line of a one-particle irreducible
graph leaves the resulting graph one-particle irreducible. -/
theorem appendInsertion_onePI (hc : IsOnePI C) : IsOnePI (appendInsertion C f) := by
  refine ⟨appendInsertion_attached f hc.1, appendInsertion_connected f hc.2.1, ?_⟩
  intro i hi
  apply hi
  obtain ⟨j, rfl⟩ := (lineAppend f).surjective i
  rcases j with g | u
  · rw [lineAppend_old]
    by_cases h : g = .inl f
    · subst g
      rw [oldLine_ends_marked]
      have ha := edge_step (S := {oldLine f (.inl f)}) (newLine f) (newLine_ne_old f _)
      rw [newLine_ends] at ha
      exact (reverse_walk ha).trans (detour_old f hc (.inl f))
    · rw [oldLine_ends_other f g h]
      exact detour_old f hc g
  · have h : u = () := Subsingleton.elim _ _
    subst u
    rw [lineAppend_new, newLine_ends]
    have h₁ := detour_new f hc
    have h₂ := edge_step (S := {newLine f}) (oldLine f (.inl f))
      (Ne.symm (newLine_ne_old f _))
    rw [oldLine_ends_marked] at h₂
    exact h₁.trans (reverse_walk h₂)

/-- The number of independent loops is unchanged when an internal fermion line is
split by an additional gauge vertex. -/
theorem appendInsertion_loops (hc : IsOnePI C) :
    loopCount (appendInsertion C f) = loopCount C := by
  have hN : 0 < N := Nat.zero_lt_of_lt f.1.1.isLt
  have h₁ := loopCount_add_eq hc.2.1 hN
  have h₂ := loopCount_add_eq (appendInsertion_connected f hc.2.1) (Nat.succ_pos N)
  have hL := Fintype.card_congr (lineAppend f)
  simp only [Fintype.card_sum, Fintype.card_unit] at hL
  rw [Nat.card_eq_fintype_card] at h₁ h₂
  simp only [Fintype.card_sum] at h₁ h₂
  omega

private def projectVertex : Fin (N + 1) → Fin N := Fin.lastCases f.1.1 id

private theorem project_old (i : Fin N) : projectVertex f i.castSucc = i := by
  simp [projectVertex]

private theorem project_new : projectVertex f (Fin.last N) = f.1.1 := by
  simp [projectVertex]

private theorem project_walk {T : Set (Line C)} {S : Set (Line (appendInsertion C f))}
    (ho : ∀ i, oldLine f i ∉ S → i ≠ .inl f → i ∉ T)
    (hn : newLine f ∉ S → (.inl f : Line C) ∉ T)
    {u v : Fin (N + 1)} (h : ReflTransGen (Joined (appendInsertion C f) S) u v) :
    ReflTransGen (Joined C T) (projectVertex f u) (projectVertex f v) := by
  have step (i : Line (appendInsertion C f)) (hi : i ∉ S) :
      ReflTransGen (Joined C T) (projectVertex f i.ends.1) (projectVertex f i.ends.2) := by
    obtain ⟨x, rfl⟩ := (lineAppend f).surjective i
    rcases x with g | u
    · rw [lineAppend_old] at hi ⊢
      by_cases hg : g = .inl f
      · subst g
        simp only [oldLine_ends_marked, project_old, project_new]
        exact .refl
      · rw [oldLine_ends_other f g hg, project_old, project_old]
        exact edge_step g (ho g hi hg)
    · have hu : u = () := Subsingleton.elim _ _
      subst u
      rw [lineAppend_new] at hi ⊢
      rw [newLine_ends, project_old, project_new]
      exact edge_step (.inl f) (hn hi)
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨i, hi, hend | hend⟩ := h
    · exact ih.trans (by simpa only [hend] using step i hi)
    · exact ih.trans (by simpa only [hend] using reverse_walk (step i hi))

/-- Removing the bivalent inserted vertex from a connected subdivided graph
preserves connectedness and the absence of bridges in the reduced graph. -/
theorem appendInsertion_remove_graph (hc : IsOnePI (appendInsertion C f)) :
    VerticesConnected C ∧ ∀ i : Line C, ¬ IsBridge i := by
  constructor
  · intro u v
    have h := project_walk f (T := ∅) (S := ∅)
      (fun _ _ _ => by simp) (fun _ => by simp) (hc.2.1 u.castSucc v.castSucc)
    simpa only [project_old] using h
  · intro i hi
    apply hi
    by_cases hm : i = .inl f
    · subst i
      have h : ReflTransGen (Joined (appendInsertion C f) {newLine f})
          (newLine f).ends.1 (newLine f).ends.2 := not_not.mp (hc.2.2 _)
      rw [newLine_ends] at h
      have hp := project_walk f (T := {(.inl f : Line C)}) (S := {newLine f})
        (fun _ _ h => h) (fun h => (h (Set.mem_singleton _)).elim) h
      simpa only [project_old, project_new, Line.ends] using hp
    · have h : ReflTransGen (Joined (appendInsertion C f) {oldLine f i})
          (oldLine f i).ends.1 (oldLine f i).ends.2 := not_not.mp (hc.2.2 _)
      rw [oldLine_ends_other f i hm] at h
      have hp := project_walk f (T := {i}) (S := {oldLine f i})
        (fun j hj _ h => hj (by rw [Set.mem_singleton_iff.mp h]; exact Set.mem_singleton _))
        (fun _ => Ne.symm hm) h
      simpa only [project_old] using hp

end

end QED.Textbook.Insertion

end
