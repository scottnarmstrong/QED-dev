/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceTwo

/-!
# The traces with inner photon in several passes

The traces of an arrangement `E` are computed in passes. Each pass has a value of `vert`, some of
the 27 words, and its own lists of labels.

* `LabelsIn`: a condition for each entry of some lists, before equal labels are added;
* `twoSum`: the sum of the traces of some words, for one value of `vert`;
* `Pass`, `Pass.Ok`: a pass, and what its checks prove;
* `Cover`: each word is in exactly one pass for each value of `vert`; this can be decided;
* `isTwo_of_passes`: **the passes prove `IsTwo` for every real dimension**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table
open QED.FourLoop.TraceKernel (Tab Tabs)

namespace QED.FourLoop.TraceModel

/-! ### Conditions for the labels -/

/-- Each entry of the lists has a label with the property `p`. -/
def LabelsIn (p : ℕ → Prop) (l : List Tab) : Prop := ∀ t ∈ l, ∀ e ∈ entries t, p e.1

theorem support_entries {κ : ℕ} (l : List (ℕ × List ℤ))
    (h : κ ∈ (l.map fun e => Finsupp.single e.1 (poly e.2)).sum.support) : ∃ e ∈ l, e.1 = κ := by
  classical
  induction l with
  | nil => simp at h
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons] at h
    rcases mem_union.1 (Finsupp.support_add h) with h | h
    · exact ⟨e, List.mem_cons_self, (mem_singleton.1 (Finsupp.support_single_subset h)).symm⟩
    · obtain ⟨e', he', h'⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

theorem LabelsIn.support {p : ℕ → Prop} {l : List Tab} (h : LabelsIn p l) :
    ∀ κ ∈ ((l.map labels).sum).support, p κ := by
  classical
  induction l with
  | nil => exact fun κ hκ => by simp at hκ
  | cons t l ih =>
    intro κ hκ
    rw [List.map_cons, List.sum_cons] at hκ
    rcases mem_union.1 (Finsupp.support_add hκ) with h1 | h1
    · obtain ⟨e, he, rfl⟩ := support_entries _ h1
      exact h t List.mem_cons_self e he
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) κ h1

theorem LabelsIn.mono {p q : ℕ → Prop} {l : List Tab} (h : LabelsIn p l) (hpq : ∀ κ, p κ → q κ) :
    LabelsIn q l := fun t ht e he => hpq _ (h t ht e he)

theorem LabelsIn.subset {p : ℕ → Prop} {l l' : List Tab} (h : LabelsIn p l) (hl : l' ⊆ l) :
    LabelsIn p l' := fun t ht => h t (hl ht)

/-! ### Passes -/

/-- **The sum of the traces with inner photon** of the words in `S`, for the inner photon around one
outer photon (`v = true`) or around none, with the powers of the lines that are missing. -/
noncomputable def twoSum (E : Fin 3) (d : ℝ) (S : Finset (Fin 27)) (v : Bool) :
    MvPolynomial (Fin 14) ℝ :=
  ∑ w ∈ S, ∑ p ∈ places with p.vert = v, (p.sign : MvPolynomial (Fin 14) ℝ) *
    power E (fun i => X (Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i - 1))))) (bareWord E w p) *
      numer E w (.C d) (.C 1) (gramOf E 1 X) (bareWord E w p)

theorem twoSum_eq (E : Fin 3) (d : ℝ) (S : Finset (Fin 27)) (v : Bool) :
    twoSum E d S v = realHom d (2 ^ 11 * traceSum E S {p ∈ places | p.vert = v}) :=
  (real_traceSum d E S (filter_subset _ _)).symm

/-- A pass: the inner photon is around one outer photon or around none; the words; the lists of
labels. -/
structure Pass where
  vert : Bool
  words : List (Fin 27)
  lists : Tabs

/-- **What the checks of a pass prove**: for every dimension the lists are the sum of the traces of
its words, and the labels can be reached from the largest powers. -/
structure Pass.Ok (E : Fin 3) (P : Pass) : Prop where
  sum : ∀ d : ℝ, twoSum E d P.words.toFinset P.vert = listPoly d (top E) (sumLabels P.lists)
  labels : LabelsIn (Under (top E)) (tabs P.lists)

theorem under_top {E : Fin 3} {κ : ℕ}
    (h : ∀ h : Fin 14, QED.Algebra.CompactCert.dgt κ h ≤ topT E h + 6) : Under (top E) κ := by
  have h1 : ∀ E h, topT E h ≤ top E h := by decide
  exact fun i => (h i).trans (Nat.add_le_add_right (h1 E i) 6)

/-- **A pass is correct** if the polynomial `T` of its list of steps is that of its lists. -/
theorem Pass.ok_of_poly {E : Fin 3} {P : Pass} {T : PolyZ}
    (hT : T * (2 * X (some (lineVar E 0))) * ∏ i, (2 * X (some (lineVar E i))) =
      2 ^ 11 * traceSum E P.words.toFinset {p ∈ places | p.vert = P.vert})
    {lo up b : ℕ} {B N : ℕ} {r : TraceKernel.Read} (hr : Layout E B N r lo up)
    (hl : InBox lo up b ((tabs P.lists).flatMap entries))
    (h : T = readPoly (fun h : Fin 14 => h.val) 84 (fun h => topT E h + 6)
      (sumLabels P.lists)) : P.Ok E where
  sum d := by
    rw [twoSum_eq, ← hT, map_mul, map_mul, map_prod, realHom_line, mul_assoc]
    simp only [realHom_line]
    have h1 := hl.support hr
    rw [← sumLabels_eq] at h1
    rw [h, ← real_readPoly d E h1, leftOut]
  labels t ht e he := under_top fun i =>
    (hl.lab e (List.mem_flatMap.2 ⟨t, ht, he⟩) i).2.trans (hr.up_le i)

/-- Each word is in exactly one pass for each value of `vert`. -/
def Cover (ps : List Pass) : Prop :=
  ∀ v, ((ps.filter fun P => P.vert == v).flatMap Pass.words).Perm (List.finRange 27)

instance (ps : List Pass) : Decidable (Cover ps) := by unfold Cover; infer_instance

theorem sum_cover {M : Type*} [AddCommMonoid M] (f : Fin 27 → M) (l : List Pass)
    (h : (l.flatMap Pass.words).Perm (List.finRange 27)) :
    (l.map fun P => ∑ w ∈ P.words.toFinset, f w).sum = ∑ w, f w := by
  have h1 : (l.flatMap Pass.words).Nodup := h.nodup_iff.2 (List.nodup_finRange 27)
  have h2 : ∑ w, f w = ((l.flatMap Pass.words).map f).sum := by
    rw [(h.map f).sum_eq, ← List.sum_toFinset f (List.nodup_finRange 27), List.toFinset_finRange]
  rw [h2]
  clear h h2
  induction l with
  | nil => rfl
  | cons P l ih =>
    rw [List.flatMap_cons] at h1
    obtain ⟨h3, h4, _⟩ := List.nodup_append.1 h1
    rw [List.map_cons, List.sum_cons, ih h4, List.sum_toFinset f h3, List.flatMap_cons,
      List.map_append, List.sum_append]

theorem sum_filter_vert {M : Type*} [AddCommMonoid M] (f : Pass → M) (l : List Pass) :
    ((l.filter fun P => P.vert == true).map f).sum +
      ((l.filter fun P => P.vert == false).map f).sum = (l.map f).sum := by
  induction l with
  | nil => exact add_zero _
  | cons P l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rcases h : P.vert with _ | _
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]),
        List.map_cons, List.sum_cons, add_left_comm]
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h]),
        List.map_cons, List.sum_cons, add_assoc]

/-- The polynomial of a list as an additive map. -/
noncomputable def listHom (d : ℝ) (T : Fin 14 → ℕ) :
    (ℕ →₀ Polynomial ℤ) →+ MvPolynomial (Fin 14) ℝ where
  toFun := listPoly d T
  map_zero' := Finsupp.sum_zero_index
  map_add' := fun L L' => by
    classical
    exact Finsupp.sum_add_index' (by simp) fun κ P Q => by rw [map_add, C_add, add_mul]

/-- **The passes prove `IsTwo`** for every real dimension: the traces with inner photon are the sum
of the lists of all passes. -/
theorem isTwo_of_passes {E : Fin 3} {ps : List Pass} (h : ∀ P ∈ ps, P.Ok E) (hc : Cover ps)
    (d : ℝ) : IsTwo E d (ps.map fun P => sumLabels P.lists).sum := by
  have h1 (v : Bool) : ((ps.filter fun P => P.vert == v).map fun P =>
      listPoly d (top E) (sumLabels P.lists)).sum = twoSum E d univ v := by
    rw [twoSum, ← sum_cover _ _ (hc v)]
    refine congrArg _ (List.map_congr_left fun P hP => ?_)
    obtain ⟨h2, h3⟩ := List.mem_filter.1 hP
    rw [← (h P h2).sum d, twoSum, eq_of_beq h3]
  have h2 : listPoly d (top E) (ps.map fun P => sumLabels P.lists).sum =
      (ps.map fun P => listPoly d (top E) (sumLabels P.lists)).sum := by
    change listHom d (top E) _ = _
    rw [map_list_sum, List.map_map]
    rfl
  rw [IsTwo, h2, ← sum_filter_vert, h1, h1, twoSum, twoSum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter_add_sum_filter_not places fun p => p.vert = true]
  simp only [Bool.not_eq_true]

end QED.FourLoop.TraceModel

end
