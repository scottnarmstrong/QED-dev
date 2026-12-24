/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrPoles
public import QED.ThreeLoopE.SetEI1BValues
public import QED.Polylog.MovingWordConst
import Mathlib.Tactic.FieldSimp

/-!
# The values `i1BValN9` as rows of words of the common table

`n91_bridge`, `n93_bridge`, `n97_bridge`: the values are `i1IdSum` of the rows `i1IdRowN91`,
`i1IdRowN93` (with the opposite sign), `i1IdRowN97`, outside the roots of the common table. All
letters are free of `u`, so the words are values at infinity (`i1IdH_const`).
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- **A word without `u`** is the word of its limit letters. -/
theorem i1IdH_const {w v : List ℕ}
    (hw : equal (i1IdT.fib w.length w) [([[], v], [1])] = true) :
    i1IdH (i1IdL h D k m) h D k m u w = mwordInf (v.map (i1IdLim h D k)) := by
  rw [i1IdH, value_eq_of_equal hw]
  simp [value, poly, keyValue]

/-- The words of the rows `N(9;1)`, `N(9;3)`, `N(9;7)` that are not logarithms. -/
theorem n9_br_words (h D k m u : ℝ) :
    i1IdH (i1IdL h D k m) h D k m u [1] = 0 ∧ i1IdH (i1IdL h D k m) h D k m u [1, 1] = 0 ∧
      i1IdH (i1IdL h D k m) h D k m u [23, 1] = mwordInf [lkTb h D, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [i1IdH_const (v := [1]) (by decide +kernel)]
    exact mwordInf_c1
  · rw [i1IdH_const (v := [1, 1]) (by decide +kernel)]
    exact mwordInf_c11
  · rw [i1IdH_const (v := [17, 1]) (by decide +kernel)]
    rfl

/-- **The value of `N(9;1)` as rows of the common table.** -/
theorem n91_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValN9 0 h D k u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowN91 := by
  have hS : 0 < h + D + k := by linarith
  have hE : 0 < h + u * (D + k) := by positivity
  obtain ⟨w1, w2, w3⟩ := n9_br_words h D k m u
  have a1 : log (lkTb h D) = -i1IdH (i1IdL h D k m) h D k m u [23] :=
    i1Id_log hh hH hG hk hu huL (j := 23) (by simp)
  have a2 : log (n9Data h D k 0).1 = -i1IdH (i1IdL h D k m) h D k m u [25] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [n9Data, i1IdLet, add_assoc]
  have a3 : log (h / k / (n9Data h D k 0).2.1) = -i1IdH (i1IdL h D k m) h D k m u [26] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [n9Data, i1IdLet, ← add_assoc]
    field_simp
  have a4 : h / k - (n9Data h D k 0).2.1 = -((D + k) / k) := by
    simp only [n9Data]; ring
  have a5 : (n9Data h D k 0).2.2 = 1 := rfl
  simp only [i1BValN9, a1, a2, a3, a4, a5]
  simp only [i1IdSum, i1IdVal, i1IdRowN91, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons, List.foldr_nil,
    w1, w2, w3, i1IdCoef, i1IdC17, i1IdC18, i1IdC19, i1IdC20, (i1Id_den_forms h D k u).1,
    ← add_assoc h D k, show u * (D + k) + h = h + u * (D + k) by ring]
  push_cast
  field_simp
  ring

/-- **The value of `N(9;7)` as rows of the common table.** -/
theorem n97_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValN9 2 h D k u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowN97 := by
  have hS : 0 < h + D + k := by linarith
  have hE : 0 < h + u * (D + k) := by positivity
  obtain ⟨-, f2, -⟩ := i1Id_forms h D k
  obtain ⟨w1, w2, w3⟩ := n9_br_words h D k m u
  have a1 : log (lkTb h D) = -i1IdH (i1IdL h D k m) h D k m u [23] :=
    i1Id_log hh hH hG hk hu huL (j := 23) (by simp)
  have a2 : log (n9Data h D k 2).1 = -i1IdH (i1IdL h D k m) h D k m u [24] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [n9Data, i1IdLet, ← add_assoc h D k, f2, mul_pow]
  have a3 : log (h / k / (n9Data h D k 2).2.1) = -i1IdH (i1IdL h D k m) h D k m u [27] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [n9Data, i1IdLet, f2]
    field_simp
  have a4 : h / k - (n9Data h D k 2).2.1 = -((h + D) * (D + k) / k ^ 2) := by
    simp only [n9Data]; field_simp; ring
  have a5 : (n9Data h D k 2).2.2 = 3 := rfl
  simp only [i1BValN9, a1, a2, a3, a4, a5]
  simp only [i1IdSum, i1IdVal, i1IdRowN97, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons, List.foldr_nil,
    w1, w2, w3, i1IdCoef, i1IdC17, i1IdC18, i1IdC21, i1IdC22, (i1Id_den_forms h D k u).1,
    ← add_assoc h D k, show u * (D + k) + h = h + u * (D + k) by ring]
  push_cast
  field_simp
  ring

/-- **The value of `N(9;3)` as rows of the common table**, with the sign of the term. -/
theorem n93_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    -i1BValN9 1 h D k u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowN93 := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + D + k := by linarith
  have hE : 0 < h + u * (D + k) := by positivity
  obtain ⟨f1, -, -⟩ := i1Id_forms h D k
  obtain ⟨w1, w2, w3⟩ := n9_br_words h D k m u
  have a1 : log (lkTb h D) = -i1IdH (i1IdL h D k m) h D k m u [23] :=
    i1Id_log hh hH hG hk hu huL (j := 23) (by simp)
  have a2 : log (n9Data h D k 1).1 = -i1IdH (i1IdL h D k m) h D k m u [28] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [n9Data, i1IdLet, f1]
  have a3 : log (h / k / (n9Data h D k 1).2.1) = -i1IdH (i1IdL h D k m) h D k m u [29] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [n9Data, i1IdLet, f1, ← add_assoc h D k]
    field_simp
  have a4 : h / k - (n9Data h D k 1).2.1 = -((h + D) * (D + k) / (k * (h + D + k))) := by
    simp only [n9Data, ← add_assoc h D k]; field_simp; unfold lkQ; ring
  have a5 : (n9Data h D k 1).2.2 = 2 := rfl
  simp only [i1BValN9, a1, a2, a3, a4, a5]
  simp only [i1IdSum, i1IdVal, i1IdRowN93, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons, List.foldr_nil,
    w1, w2, w3, i1IdCoef, i1IdC17, i1IdC18, i1IdC23, i1IdC24, (i1Id_den_forms h D k u).1,
    ← add_assoc h D k, show u * (D + k) + h = h + u * (D + k) by ring]
  push_cast
  field_simp
  ring

end QED.ThreeLoopE

end
