/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrPoles
public import QED.ThreeLoopE.SetEI1BrRoot6
public import QED.ThreeLoopE.SetEI1BValues
import Mathlib.Tactic.FieldSimp

/-!
# The value `i1BValN136` as rows of words of the common table

`n136_bridge`: the value is `i1IdSum` of the rows `i1IdRowN136`, outside the roots of the common
table. The words are those of `n136V_eq`; the poles of the prefactors are the coefficients of the
rows (`n136_br_pole1`, `n136_br_pole2`).
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

theorem n136_br_pole1 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) : n136Pole1 u h D k =
      [(-i1IdCoef h D k u 40, 1), (-i1IdCoef h D k u 41, 2),
        (-i1IdCoef h D k u 42, 4)] := by
  have hS : 0 < h + D + k := by linarith
  have hQ := lkQ_pos hh hH hG
  obtain ⟨n3, n6, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  obtain ⟨E3, h3⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  obtain ⟨E6, h6⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  rw [← h3] at n3
  rw [← h6] at n6
  simp only [n136Pole1, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [i1IdCoef, i1IdC40, i1IdC41, i1IdC42, i1Id_den_forms h D k u,
      ← add_assoc h D k, ← h3, ← h6] <;>
    field_simp
  ring

theorem n136_br_pole2 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) : n136Pole2 u h D k =
      [(-i1IdCoef h D k u 43, 1), (-i1IdCoef h D k u 44, 2)] := by
  have hS : 0 < h + D + k := by linarith
  have hQ := lkQ_pos hh hH hG
  obtain ⟨n3, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  obtain ⟨E3, h3⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← h3] at n3
  simp only [n136Pole2, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_⟩ <;>
    simp only [i1IdCoef, i1IdC43, i1IdC44, i1Id_den_forms h D k u,
      ← add_assoc h D k, ← h3] <;>
    field_simp <;> ring

/-- **The value of `N(13;6)` as rows of the common table**, outside the roots. -/
theorem n136_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hD : D ≠ 0) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValN136 h D k m u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowN136 := by
  have hV := fun w hw => n136V_eq hh hH hG hk hm hm2 hu huL (w := w) hw
  simp only [n136BrWords, List.forall_mem_cons, List.map_cons, List.map_nil, n136BrLet,
    List.not_mem_nil, false_implies, implies_true, and_true] at hV
  have c4 : log ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u) /
      ((D + k) ^ 2 * k ^ 2)) = -i1IdH (i1IdL h D k m) h D k m u [4] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp), (i1IdLet_forms h D k u).1]
    congr 1; ring
  simp only [i1BValN136, n136_br_pole1 hh hH hG hk hD hu huL,
    n136_br_pole2 hh hH hG hk hD hu huL, n136Log1, n136Log2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hV, c4]
  simp only [i1IdSum, i1IdVal, i1IdRowN136, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons, List.foldr_nil]
  push_cast
  ring

end QED.ThreeLoopE
