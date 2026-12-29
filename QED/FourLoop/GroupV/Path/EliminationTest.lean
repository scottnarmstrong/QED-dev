/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Sector

/-!
# The order of a sector and its elimination

`EliminationTest` collects the tests that the relations of a sector determine its labels: the
relations are put into blocks, each block has as many relations as new labels, and the matrix of a
block is invertible modulo a prime. The data files prove this structure for each sector.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Replay

/-- The entries of the table for the labels in a list of terms, followed by `K`. -/
noncomputable def termEntries (T : ℕ → Label) (l : ShortTerms) : List Label → List Label :=
  ShortTerms.rec (motive := fun _ => List Label → List Label) (fun K => K)
    (fun L _ ih K => T L.id :: ih K) (fun _ L _ ih K => T L.id :: ih K) l

/-- The labels in a list of terms, followed by `K`. -/
noncomputable def termKeys (l : ShortTerms) : List Label → List Label :=
  ShortTerms.rec (motive := fun _ => List Label → List Label) (fun K => K)
    (fun L _ ih K => L :: ih K) (fun _ L _ ih K => L :: ih K) l

/-- The entries of the table for the labels in the relations, in their order, one list for each part
of the relations. -/
noncomputable def relationEntries (T : ℕ → Label) (R : List (List Relation)) : List (List Label) :=
  List.rec [] (fun P _ s => List.rec [] (fun x _ u => termEntries T x.p (termEntries T x.n u)) P ::
    s) R

/-- The labels in the relations, in their order, one list for each part of the relations. -/
noncomputable def relationKeys (R : List (List Relation)) : List (List Label) :=
  List.rec [] (fun P _ s => List.rec [] (fun x _ u => termKeys x.p (termKeys x.n u)) P :: s) R

/-- `termEntries` as a mapped list. -/
theorem termEntries_eq (T : ℕ → Label) : ∀ (l : ShortTerms) (K : List Label),
    termEntries T l K = (l.list.map fun u => T u.2.id) ++ K
  | .z, _ => rfl
  | .o L l, K => congrArg (T L.id :: ·) (termEntries_eq T l K)
  | .c _ L l, K => congrArg (T L.id :: ·) (termEntries_eq T l K)

/-- `termKeys` as a mapped list. -/
theorem termKeys_eq : ∀ (l : ShortTerms) (K : List Label),
    termKeys l K = (l.list.map fun u => u.2) ++ K
  | .z, _ => rfl
  | .o L l, K => congrArg (L :: ·) (termKeys_eq l K)
  | .c _ L l, K => congrArg (L :: ·) (termKeys_eq l K)

/-- `relationEntries` in terms of lists. -/
theorem relationEntries_eq (T : ℕ → Label) (R : List (List Relation)) :
    relationEntries T R = R.map fun P =>
      (P.flatMap fun x => x.list.map fun u => u.2.2).map fun L => T L.id := by
  induction R with
  | nil => rfl
  | cons P R ih =>
    refine List.cons_eq_cons.2 ⟨?_, ih⟩
    induction P with
    | nil => rfl
    | cons x P ih2 =>
      refine (congrArg (fun u => termEntries T x.p (termEntries T x.n u)) ih2).trans ?_
      simp [termEntries_eq, Relation.list, Function.comp_def]

/-- `relationKeys` in terms of lists. -/
theorem relationKeys_eq (R : List (List Relation)) :
    relationKeys R = R.map fun P => P.flatMap fun x => x.list.map fun u => u.2.2 := by
  induction R with
  | nil => rfl
  | cons P R ih =>
    refine List.cons_eq_cons.2 ⟨?_, ih⟩
    induction P with
    | nil => rfl
    | cons x P ih2 =>
      refine (congrArg (fun u => termKeys x.p (termKeys x.n u)) ih2).trans ?_
      simp [termKeys_eq, Relation.list, Function.comp_def]

/-- Each label of the relations is the entry of the table at its number, so two labels with the same
number are equal. The assumption is one equality of lists for each part of the relations. -/
theorem relationKeys_mem {T : ℕ → Label} {R : List (List Relation)}
    (h : relationEntries T R = relationKeys R) :
    ∀ x ∈ R.flatten, ∀ u ∈ x.list, T u.2.2.id = u.2.2 := by
  intro x hx u hu
  obtain ⟨P, hP, hx⟩ := List.mem_flatten.1 hx
  rw [relationEntries_eq, relationKeys_eq] at h
  exact List.map_inj_left.1 ((List.map_inj_left.1 h P hP).trans (List.map_id _).symm) _
    (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨u, hu, rfl⟩⟩)

/-- **The relations determine the labels of the sector.** The sector has the labels with the numbers
below `N`, the other labels in its relations have the numbers from `N` on and below `M`. `T` is the
table of the labels, `R` the list of the relations, and `B` the same relations in blocks, with the
operations of the elimination. -/
structure EliminationTest (N M : ℕ) (T : ℕ → Label) (R : List (List Relation))
    (B : List RelationBlock) : Prop where
  /-- Each block has as many relations as new labels, all other labels in it belong to earlier
  blocks or to other sectors, and its matrix is invertible modulo the prime `2 ^ 31 - 1` for
  `z = 2 ^ 17` and `d - 4 = 2 ^ 23`. -/
  order : sectorInOrder 17 23 N M B 0 = true
  /-- Labels with the same number are the same. -/
  labels : relationEntries T R = relationKeys R
  /-- The blocks have the relations of the list, in the same order. -/
  relations : (B.flatMap fun b => b.2.map Prod.fst) = R.flatten
  /-- The numbers of the other labels follow the numbers of the own labels. -/
  le : N ≤ M

end QED.FourLoop.GroupV.Path

end
