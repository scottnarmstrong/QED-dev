/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationSeeds

/-!
# Relation Linear Forms

How to compare and evaluate lists of linear terms in a relation.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- The shift, index and dimension flag that identify a linear term. -/
abbrev Key := List ℤ × ℕ × Bool

/-- The key of a linear term. -/
def entryKey (u : Ent) : Key := (u.1, u.2.1, u.2.2.1)

/-- The sum of coefficients of the terms with the given key. -/
def keyTotal (l : List Ent) (k : Key) := ((l.map fun u => if entryKey u = k then u.2.2.2 else
    0)).sum

/-- The function `total` is the total coefficient of the key. -/
theorem total_eq (l : List Ent) (k : Key) : total l k.1 k.2.1 k.2.2 = keyTotal l k := by
  let pred := fun u : Ent => u.1 == k.1 && u.2.1 == k.2.1 && u.2.2.1 == k.2.2
  have he (u : Ent) : pred u = true ↔ entryKey u = k := by
    obtain ⟨sh, j, e⟩ := k
    simp only [pred, Bool.and_eq_true, beq_iff_eq, entryKey, Prod.mk.injEq, and_assoc]
  change ((l.filter pred).map (fun u => u.2.2.2)).sum = ((l.map fun u => if entryKey u = k then
      u.2.2.2 else 0)).sum
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases h : pred u = true
    · rw [List.filter_cons_of_pos h, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ite_eq_left ((he u).mp h), ih]
    · rw [List.filter_cons_of_neg h, List.map_cons, List.sum_cons,
        ite_eq_right (mt (he u).mpr h), zero_add, ih]

/-- Evaluates a list of terms using a complex value assigned to each key. -/
noncomputable def evalEntries (l : List Ent) (F : Key → ℂ) : ℂ :=
  (l.map fun u => (u.2.2.2 : ℂ) * F (entryKey u)).sum

private theorem evalEntries_group (l : List Ent) (S : Finset Key) (F : Key → ℂ)
    (h : ∀ u ∈ l, entryKey u ∈ S) :
    evalEntries l F = ∑ j ∈ S, (keyTotal l j : ℂ) * F j := by
  induction l with
  | nil => simp [evalEntries, keyTotal]
  | cons u l ih =>
    have hm := h u (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    change (u.2.2.2 : ℂ) * F (entryKey u) + evalEntries l F = _
    rw [ih]
    simp only [keyTotal, List.map_cons, List.sum_cons, Int.cast_add, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem _ hm]
    · rw [ite_eq_left rfl]
    · intro j hj hne
      simp [hne.symm]

/-- If the test `sameL` passes, then `A` times the value of the first list of entries is `B`
times that of the second. -/
theorem sameL_eval {A B : ℤ} {l m : List Ent} (h : sameL A B l m = true)
    (F : Key → ℂ) : (A : ℂ) * evalEntries l F = (B : ℂ) * evalEntries m F := by
  classical
  simp only [sameL, List.all_eq_true, beq_iff_eq] at h
  let S := ((l ++ m).map entryKey).toFinset
  have hm (u : Ent) (hu : u ∈ l ++ m) : entryKey u ∈ S :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hu)
  rw [evalEntries_group l S F (fun u hu => hm u (List.mem_append_left _ hu)),
    evalEntries_group m S F (fun u hu => hm u (List.mem_append_right _ hu)),
    mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  have he := h u hu
  change A * total l (entryKey u).1 (entryKey u).2.1 (entryKey u).2.2 =
    B * total m (entryKey u).1 (entryKey u).2.1 (entryKey u).2.2 at he
  rw [total_eq, total_eq] at he
  rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, he]

/-- Evaluates a key at the given exponents and dimension difference. -/
noncomputable def keyVal (n : Fin 14 → ℤ) (e : ℂ) (V : List ℤ → ℂ) (key : Key) : ℂ :=
  (comp n key.2.1 : ℂ) * (if key.2.2 then e else 1) * V key.1

/-- The linear factors of the terms of a relation refer only to the variables `0`, `1` and `2`. -/
theorem relTerms_lin {P : Prob} {k : ℕ} {q : Scal} {o i j : ℕ} {u : Term}
    (hu : u ∈ P.relTerms k q o i j) {p : ℕ × ℕ × ℤ} (hp : p ∈ u.lin) : p.1 ≤ 2 := by
  unfold Prob.relTerms clean at hu
  obtain ⟨u', hu', rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
  have hp' := (List.mem_filter.mp hp).1
  simp only [Prob.relRaw, List.mem_cons] at hu'
  rcases hu' with rfl | hu'
  · rcases List.mem_append.mp hp' with h | h
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> omega
      · exact False.elim (List.not_mem_nil h)
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      omega
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hu'
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> omega
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst p
      omega

/-- Evaluating the flattened terms gives the sum in the relation formula. -/
theorem eval_entT {ts : List Term}
    (hts : ∀ u ∈ ts, ∀ p ∈ u.lin, p.1 ≤ 2)
    (n : Fin 14 → ℤ) (e : ℂ) (V : List ℤ → ℂ) :
    evalEntries (entT ts) (keyVal n e V) =
      (ts.map fun u => u.coeff e (1 : ℂ) 0 n * V u.sh).sum := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    simp only [entT, List.flatMap_cons, evalEntries, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih (fun u hu => hts u (by simp [hu]))]
    apply congrArg (· + _)
    unfold Term.coeff
    rw [← List.sum_map_mul_right, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have h := hts u (by simp) p hp
    simp only [Function.comp_apply, keyVal, entryKey]
    generalize p.1 = x at *
    interval_cases x <;> simp [var] <;> ring

end QED.FourLoop.GroupV.Relations.RelationRowProof
