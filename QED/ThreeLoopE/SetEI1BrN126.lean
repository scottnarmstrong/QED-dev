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
# The value `i1BValN126` as rows of words of the common table

`n126_bridge`: the value is `i1IdSum` of the rows `i1IdRowN126`, outside the roots of the common
table. The words are those of `n126V_eq`; the poles of the prefactors are the coefficients of the
rows (`n126_br_pole1`, `n126_br_pole2`).
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

theorem n126_br_pole1 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) : n126Pole1 u h D k =
      [(-i1IdCoef h D k u 26, 0), (-i1IdCoef h D k u 25, 1)] := by
  have hS : 0 < h + D + k := by linarith
  have hQ := lkQ_pos hh hH hG
  simp only [n126Pole1, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_⟩ <;>
    simp only [i1IdCoef, i1IdC26, i1IdC25, i1Id_den_forms h D k u,
      ← add_assoc h D k] <;>
    field_simp <;> ring

theorem n126_br_pole2 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) : n126Pole2 u h D k =
      [(-i1IdCoef h D k u 30, 0), (-i1IdCoef h D k u 31, 1),
        (-i1IdCoef h D k u 32, 5)] := by
  have hS : 0 < h + D + k := by linarith
  have hQ := lkQ_pos hh hH hG
  obtain ⟨n3, n6, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  obtain ⟨E3, h3⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  obtain ⟨E6, h6⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  rw [← h3] at n3
  rw [← h6] at n6
  simp only [n126Pole2, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [i1IdCoef, i1IdC30, i1IdC31, i1IdC32, i1Id_den_forms h D k u,
      ← add_assoc h D k, ← h3, ← h6] <;>
    field_simp
  ring

/-- **The value of `N(12;6)` as rows of the common table**, outside the roots. -/
theorem n126_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hD : D ≠ 0) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValN126 h D k m u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowN126 := by
  have hV := fun w hw => n126V_eq hh hH hG hk hm hm2 hu huL (w := w) hw
  simp only [n126BrWords, List.forall_mem_cons, List.map_cons, List.map_nil, n126BrLet,
    List.not_mem_nil, false_implies, implies_true, and_true] at hV
  have c4 : log ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u) /
      ((D + k) ^ 2 * k ^ 2)) = -i1IdH (i1IdL h D k m) h D k m u [4] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp), (i1IdLet_forms h D k u).1]
    congr 1; ring
  have c13 : log (k * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) *
      ((h + D) * (D + k) + h * k) * u)) = -i1IdH (i1IdL h D k m) h D k m u [13] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp), (i1IdLet_forms h D k u).2.2.2.2.2.1]
    congr 1; ring
  obtain ⟨z1, z2⟩ := i1IdH_zeros (i1IdL h D k m) h D k m u
  simp only [i1BValN126, n126_br_pole1 hh hH hG hk hu,
    n126_br_pole2 hh hH hG hk hD hu huL, n126Log1, n126Log2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hV, c4, c13, z1, z2]
  simp only [i1IdSum, i1IdVal, i1IdRowN126, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons, List.foldr_nil]
  push_cast
  ring

end QED.ThreeLoopE
