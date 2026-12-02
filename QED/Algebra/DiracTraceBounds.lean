/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTraceContractions

/-! # Index bounds for output edges of Gram contractions -/

public section

namespace QED.Algebra.DiracTrace

private theorem split_edges_bound (i : ℕ) (es : List (ℕ × ℕ)) (n : ℕ)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∀ a ∈ (splitTraceEdges i es).1, a < n) ∧
      (∀ e ∈ (splitTraceEdges i es).2, e.1 < n ∧ e.2 < n) := by
  induction es with
  | nil => simp [splitTraceEdges]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have hab := h (a,b) (List.mem_cons_self ..)
    have htail := ih fun e he => h e (List.mem_cons_of_mem _ he)
    by_cases ha : a = i
    · simpa [splitTraceEdges, ha, List.forall_mem_cons, hab.2] using htail
    · by_cases hb : b = i
      · simpa [splitTraceEdges, ha, hb, List.forall_mem_cons, hab.1] using htail
      · simpa [splitTraceEdges, ha, hb, List.forall_mem_cons, hab] using htail

private theorem eliminate_index_bound (i : ℕ) (es : List (ℕ × ℕ)) (n : ℕ)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (c : ℤ) (out : List (ℕ × ℕ))
    (h : eliminateTraceIndex i es = some (c, out)) :
    ∀ e ∈ out, e.1 < n ∧ e.2 < n := by
  obtain ⟨near, far⟩ := split_edges_bound i es n hb
  rcases hs : splitTraceEdges i es with ⟨l,r⟩
  cases l with
  | nil => simp [eliminateTraceIndex, hs] at h
  | cons j l =>
    cases l with
    | nil =>
      by_cases hj : j = i
      · simp [eliminateTraceIndex, hs, hj] at h
        rw [← h.2]
        simpa [hs] using far
      · simp [eliminateTraceIndex, hs, hj] at h
    | cons k l =>
      cases l with
      | nil =>
        by_cases hjk : j ≠ i ∧ k ≠ i
        · have hh : some (1, (j,k) :: r) = some (c,out) := by
            simpa [eliminateTraceIndex, hs, hjk] using h
          simp only [Option.some.injEq, Prod.mk.injEq] at hh
          rw [← hh.2]
          simp only [hs, List.forall_mem_cons, List.not_mem_nil, false_implies,
            implies_true, and_true] at near
          exact List.forall_mem_cons.mpr ⟨near, by simpa [hs] using far⟩
        · simp [eliminateTraceIndex, hs, hjk] at h
      | cons x l => simp [eliminateTraceIndex, hs] at h

/-- Elimination only removes or joins existing endpoints. -/
theorem eliminateTraceIndices_indexBound (is : List ℕ) (es : List (ℕ × ℕ)) (n : ℕ)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {t : TracePairing ℕ}
    (h : eliminateTraceIndices is es = some t) :
    ∀ e ∈ t.2, e.1 < n ∧ e.2 < n := by
  induction is generalizing es t with
  | nil =>
    simp only [eliminateTraceIndices, Option.some.injEq] at h
    subst t
    exact hb
  | cons i is ih =>
    cases he : eliminateTraceIndex i es with
    | none => simp [eliminateTraceIndices, he] at h
    | some res =>
      obtain ⟨c, out⟩ := res
      have hb' := eliminate_index_bound i es n hb c out he
      cases hd : eliminateTraceIndices is out with
      | none => simp [eliminateTraceIndices, he, hd] at h
      | some res' =>
        obtain ⟨d, out'⟩ := res'
        unfold eliminateTraceIndices at h
        rw [he] at h
        change (do let (b, es) ← eliminateTraceIndices is out; some (c * b, es)) = some t at h
        rw [hd] at h
        change some (c * d, out') = some t at h
        simp only [Option.some.injEq] at h
        subst t
        exact ih out hb' (t := (d, out')) hd

end QED.Algebra.DiracTrace

end
