/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovEncoding
import Mathlib.Algebra.BigOperators.Ring.List

/-! # Soundness of collecting a block of contracted trace products -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

private theorem eval_mapM_some {α β : Type*}
    (xs : List α) (f : α → Option β) (ev : β → ℂ) (term : α → ℂ)
    (ht : ∀ a ∈ xs, ∀ b, f a = some b → ev b = term a)
    (ys : List β) (h : xs.mapM f = some ys) :
    (ys.map ev).sum = (xs.map term).sum := by
  induction xs generalizing ys with
  | nil => simp at h; simp [h]
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hs : xs.mapM f with
      | none => simp [List.mapM_cons, ha, hs] at h
      | some bs =>
        simp [List.mapM_cons, ha, hs] at h
        rw [← h, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          ht a (List.mem_cons_self ..) b ha]
        rw [ih (fun a ha => ht a (List.mem_cons_of_mem _ ha)) bs hs]

/-- Metric-weighted contraction of an encoded product of two pairings. -/
@[expose] noncomputable def sdTraceEvalProduct (v : ℕ → Fin 4 → ℂ)
    (a b : List ℤ × Poly) : ℂ :=
  Poly.eval 0 a.2 * Poly.eval 0 b.2 *
    evalTraceContractions v [6, 7, 8, 9, 10] (sdTraceDecodeEdges (a.1 ++ b.1))

private theorem eval_compiled_pair (v : ℕ → Fin 4 → ℂ) (a b t : List ℤ × Poly)
    (h : sdTraceContractedPair a b = some t)
    (hb : ∀ (c : ℤ) (es : List (ℕ × ℕ)),
      eliminateTraceIndices [10, 9, 8, 7, 6] (sdTraceDecodeEdges (a.1 ++ b.1)) = some (c, es) →
        ∀ e ∈ es, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0 [t] = sdTraceEvalProduct v a b := by
  cases hopt : eliminateTraceIndices [10, 9, 8, 7, 6] (sdTraceDecodeEdges (a.1 ++ b.1)) with
  | none => simp [sdTraceContractedPair, hopt] at h
  | some pair =>
    obtain ⟨c, es⟩ := pair
    simp [sdTraceContractedPair, hopt] at h
    rw [← h, sdTraceEvalProduct]
    exact sdTraceContractedPair_eval v a b c es hopt (hb c es hopt)

private theorem eval_compiled_row (v : ℕ → Fin 4 → ℂ) (a : List ℤ × Poly) (r row : LinComb)
    (h : r.mapM (sdTraceContractedPair a) = some row)
    (hb : ∀ b ∈ r, ∀ (c : ℤ) (es : List (ℕ × ℕ)),
      eliminateTraceIndices [10, 9, 8, 7, 6] (sdTraceDecodeEdges (a.1 ++ b.1)) = some (c, es) →
        ∀ e ∈ es, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0 (LinComb.sumTree 12 (row.map fun t => [t])) =
      (r.map (sdTraceEvalProduct v a)).sum := by
  rw [LinComb.eval_sumTree, List.map_map]
  exact eval_mapM_some _ _ _ _ (fun b hbr t ht => eval_compiled_pair v a b t ht (hb b hbr)) _ h

/-- A successful block of products represents the sum of its metric contractions. -/
theorem sdTraceContractedBlock_eval (v : ℕ → Fin 4 → ℂ) (l r out : LinComb)
    (h : sdTraceContractedBlock l r = some out)
    (hb : ∀ a ∈ l, ∀ b ∈ r, ∀ (c : ℤ) (es : List (ℕ × ℕ)),
      eliminateTraceIndices [10, 9, 8, 7, 6] (sdTraceDecodeEdges (a.1 ++ b.1)) = some (c, es) →
        ∀ e ∈ es, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0 out =
      (l.map fun a => (r.map (sdTraceEvalProduct v a)).sum).sum := by
  let f := fun a => (r.mapM (sdTraceContractedPair a)).map
    (fun row => LinComb.sumTree 12 (row.map fun t => [t]))
  have hform : sdTraceContractedBlock l r = (l.mapM f).map (LinComb.sumTree 12) := by
    simp only [sdTraceContractedBlock, f, Option.map_eq_bind, Function.comp_def]; rfl
  rw [hform] at h
  cases hf : l.mapM f with
  | none => simp [hf] at h
  | some rows =>
    simp [hf] at h
    rw [← h, LinComb.eval_sumTree]
    apply eval_mapM_some _ f
    · intro a ha row hrow
      cases hpair : r.mapM (sdTraceContractedPair a) with
      | none => simp [f, hpair] at hrow
      | some rs =>
        have erow : LinComb.sumTree 12 (rs.map fun t => [t]) = row := by
          simpa [f, hpair] using hrow
        rw [← erow]
        exact eval_compiled_row v a r rs hpair (hb a ha)
    · exact hf

end QED.ThreeLoopD.SetDTrace

end
