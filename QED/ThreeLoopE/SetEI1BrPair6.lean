/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrPair6Rows
public import QED.ThreeLoopE.SetEI1BrPoles
public import QED.ThreeLoopE.SetEI1BrRoot6
import Mathlib.Tactic.FieldSimp

/-!
# The term `T(12,13;6)` as rows of words of the common table

`g6_bridge`: the value `i1BValG6` is `i1IdSum` of the rows `i1IdRowD12136`, outside the roots of the
common table. The rows are sums of words by `SetEI1BrPair6Rows`; the poles of the prefactors are the
coefficients of the rows (`g6_poles`).
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordTable QED.Polylog.MwordSum
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The words in `u` of the term, glued at the roots `g6Z`. -/
noncomputable def g6G (h D k m u : ℝ) (v : List ℕ) : ℝ :=
  mwordGlues 0 ((g6Z h D k m).sort (· ≤ ·)) (v.map (g6Root h D k m)) u

/-- The roots of the term are roots of the common table. -/
theorem g6Z_mem (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) {z : ℝ} (hz : z ∈ g6Z h D k m) : z ∈ i1IdL h D k m := by
  simp only [g6Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  exact i1IdL_mem.2 ⟨i1Id_g6_root hh hH hG hm hm2 (by tauto), hz.2⟩

theorem g6G_mult (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) : Mult (g6G h D k m u) :=
  (g6_sys hh hH hG hk hm hm2).mult hu fun hz => huL (g6Z_mem hh hH hG hm hm2 hz)

/-- A word of the term. -/
theorem g6E_value (w : List ℕ) :
    (g6E w).value 0 (i1IdLim h D k) (g6G h D k m u) = g6V h D k m u w := by
  refine (value_ren (Λ := g6Lim h D k) (Y := g6G h D k m u) (fun p _ => by rw [List.map_id])
    fun _ _ _ _ i _ => ?_).trans rfl
  obtain ⟨l2, l3, l12⟩ := i1IdLim_g6 h D k
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => first | rfl | exact l2 | exact l3 | exact l12

/-- A word in `u` of a row. -/
theorem g6G_ker (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {v : List ℕ}
    (hv : (v.all fun j => g6KerL.contains j) = true) :
    i1IdY (i1IdL h D k m) h D k m u v = g6G h D k m u (v.map g6Ker) := by
  obtain ⟨k2, k3, k6, k8, k9, k16⟩ := i1IdKer_rat h D k m
  have k14 := i1IdKer_lk6N hh hH hG hm hm2
  have k15 := i1IdKer_lk6P hh hH hG hm hm2
  have e : v.map (i1IdKer h D k m) = (v.map g6Ker).map (g6Root h D k m) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have h1 : j ∈ g6KerL := by simpa using List.all_eq_true.1 hv j hj
    simp only [g6KerL, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact k2 | exact k3 | exact k6 | exact k8 | exact k9 | exact k14 | exact k15 |
        exact k16
  rw [i1IdY, e]
  exact (g6_sys hh hH hG hk hm hm2).glues_more (i1IdL_pair h D k m)
    (fun z hz => g6Z_mem hh hH hG hm hm2 hz) hu huL _

section Rows

/-- A moving word of a row. -/
theorem g6H_value (hY : ∀ v, (v.all fun j => g6KerL.contains j) = true →
    i1IdY (i1IdL h D k m) h D k m u v = g6G h D k m u (v.map g6Ker)) {w : List ℕ}
    (hw : i1Sup g6KerL (i1IdT.fib w.length w) = true) :
    (g6H w).value 0 (i1IdLim h D k) (g6G h D k m u) = i1IdH (i1IdL h D k m) h D k m u w :=
  value_ren (fun p hp => (hY _ (List.all_eq_true.1 hw p hp)).symm) fun _ _ _ _ _ _ => rfl

/-- A word of a row in letters without `u`. -/
theorem g6At_value (hM : Mult (g6G h D k m u)) {w : List ℕ} (hw : g6CW.contains w = true) :
    value 0 (i1IdLim h D k) (g6G h D k m u) (g6At w) = i1IdH (i1IdL h D k m) h D k m u w := by
  rw [i1IdH, value_eq_of_equal (List.all_eq_true.1 g6_atoms w (by simpa using hw))]
  simp [g6At, keyValue, hM.one]

/-- The formal sum of a row has the value of the row. -/
theorem g6Row_val (hM : Mult (g6G h D k m u)) (hY : ∀ v, (v.all fun j => g6KerL.contains j) = true →
    i1IdY (i1IdL h D k m) h D k m u v = g6G h D k m u (v.map g6Ker)) {I : Input}
    (hI : g6Ok I = true) : (g6Row I).value 0 (i1IdLim h D k) (g6G h D k m u) =
      i1IdVal (i1IdL h D k m) h D k m u I := by
  rw [g6Row, i1Flat_value, i1IdVal]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have h1 := List.all_eq_true.1 hI q hq
  rw [Bool.and_eq_true] at h1
  have h2 (W : List (List ℕ)) (hW : ∀ w ∈ W, g6CW.contains w = true) :
      (W.foldr (fun w S => mul (g6At w) S) [([q.2.2.map g6Ker], q.1)]).value 0 (i1IdLim h D k)
        (g6G h D k m u) = (W.map (i1IdH (i1IdL h D k m) h D k m u)).prod * (poly 0 q.1 *
          i1IdY (i1IdL h D k m) h D k m u q.2.2) := by
    induction W with
    | nil => simp [keyValue, hY _ h1.1]
    | cons w W ih =>
      rw [List.foldr_cons, mul_value _ _ hM, ih fun w hw => hW w (List.mem_cons_of_mem _ hw),
        g6At_value hM (hW w List.mem_cons_self), List.map_cons, List.prod_cons, mul_assoc]
  rw [h2 _ (List.all_eq_true.1 h1.2)]; ring

/-- A row is the sum with which it was compared. -/
theorem g6Row_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hM : Mult (g6G h D k m u)) (hY : ∀ v, (v.all fun j => g6KerL.contains j) = true →
    i1IdY (i1IdL h D k m) h D k m u v = g6G h D k m u (v.map g6Ker)) {I : Input} {S : MwordSum}
    (hS : g6Chk I S = true) :
    i1IdVal (i1IdL h D k m) h D k m u I = S.value 0 (i1IdLim h D k) (g6G h D k m u) := by
  rw [g6Chk, Bool.and_eq_true] at hS
  have hf := g6CR_value hh hH hG hk
  rw [← g6Row_val hM hY hS.1, ← i1Red_value hf (g6Row I), ← i1Red_value hf S,
    value_eq_of_equal hS.2]

/-- The coefficients of the words of the term as formal sums. -/
theorem g6KS_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (huL : u ∉ i1IdL h D k m) (hM : Mult (g6G h D k m u))
    (hY : ∀ v, (v.all fun j => g6KerL.contains j) = true →
      i1IdY (i1IdL h D k m) h D k m u v = g6G h D k m u (v.map g6Ker)) :
    ∀ w ∈ g6Words, value 0 (i1IdLim h D k) (g6G h D k m u) (g6KS w) = g6K u h D k w := by
  have h4 := i1Id_log hh hH hG hk hu huL (j := 4) (by simp)
  have h13 := i1Id_log hh hH hG hk hu huL (j := 13) (by simp)
  have hd := i1Id_dilog hh hH hG hk hu huL (j := 13) (by simp)
  have eA : g6A u h D k = i1IdLet h D k u 4 := by
    simp only [g6A, i1IdLet]; congr 1 <;> ring
  have eQ : g6CQ u h D k = i1IdLet h D k u 13 := by
    simp only [g6CQ, i1IdLet, lkQ]; congr 1 <;> ring
  rw [← g6H_value hY (by decide +kernel)] at h4 h13 hd
  simp only [g6Words, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [g6KS, g6K, g6Coef, eA, eQ, h4, h13, hd, value_append, mul_value _ _ hM,
    i1Neg_value, neg_neg, neg_mul_neg] <;>
    first | ring1 | simp [value, keyValue, poly, hM.one]

/-- The words with a further first letter. -/
theorem g6A1_value (hM : Mult (g6G h D k m u)) (hK : ∀ w ∈ g6Words,
    value 0 (i1IdLim h D k) (g6G h D k m u) (g6KS w) = g6K u h D k w) (l : ℕ) :
    value 0 (i1IdLim h D k) (g6G h D k m u) (g6A1 l) =
      (g6Words.map fun w => g6K u h D k w * g6V h D k m u (l :: w)).sum := by
  rw [g6A1, i1Dot_value hM]
  exact congrArg List.sum (List.map_congr_left fun w hw => by rw [hK w hw, g6E_value])

/-- The differences for the double pole. -/
theorem g6B1_value (hM : Mult (g6G h D k m u)) (hK : ∀ w ∈ g6Words,
    value 0 (i1IdLim h D k) (g6G h D k m u) (g6KS w) = g6K u h D k w) {x : ℕ}
    (hx : ∀ w ∈ g6Hd x, w ∈ g6Words) : value 0 (i1IdLim h D k) (g6G h D k m u) (g6B1 x) =
      ((g6Hd x).map fun w => g6K u h D k w *
        (g6V h D k m u w - g6V h D k m u (2 :: w.tail))).sum := by
  rw [g6B1, i1Dot_value hM]
  exact congrArg List.sum (List.map_congr_left fun w hw => by
    rw [hK w (hx w hw), value_append, i1Neg_value, g6E_value, g6E_value, sub_eq_add_neg])

end Rows

/-- The value of the term, sorted by its rational coefficients. -/
theorem g6_groups : i1BValG6 h D k m u =
    lkPf u h D k 0 * (g6Words.map fun w => g6K u h D k w * g6V h D k m u (1 :: w)).sum +
    lkPf u h D k 1 * (g6Words.map fun w => g6K u h D k w * g6V h D k m u (3 :: w)).sum -
    (lkPf u h D k 0 + lkPf u h D k 1) *
      (g6Words.map fun w => g6K u h D k w * g6V h D k m u (2 :: w)).sum +
    lkPf u h D k 2 / lkTb h D * g6K u h D k [] +
    ([0, 1, 4, 5, 6].map fun x => lkPf u h D k 2 / (lkTb h D - (g6Rat h D k x).val u) *
      ((g6Hd x).map fun w => g6K u h D k w *
        (g6V h D k m u w - g6V h D k m u (2 :: w.tail))).sum).sum := by
  simp only [i1BValG6, g6Words, g6Hd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, reduceCtorEq, ite_false, List.headD_cons, List.tail_cons, div_eq_mul_inv]
  ring

/-- The rational coefficients of the term in those of the rows. -/
theorem g6_poles (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    lkPf u h D k 0 = -i1IdC50 h D k u ∧
    lkPf u h D k 1 = i1IdC46 h D k u + i1IdC49 h D k u + i1IdC50 h D k u ∧
    lkPf u h D k 2 / lkTb h D = i1IdC21 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g6Rat h D k 0).val u) = i1IdC21 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g6Rat h D k 1).val u) = -i1IdC46 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g6Rat h D k 4).val u) = i1IdC39 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g6Rat h D k 5).val u) =
      i1IdC58 h D k u + i1IdC17 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g6Rat h D k 6).val u) =
      i1IdC45 h D k u + i1IdC47 h D k u := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨n1, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  have hS : 0 < h + D + k := by linarith
  have p1 : 0 < h + D + u * k := by positivity
  have p2 : 0 < h + u * (D + k) := by positivity
  have p3 : 0 < h * (h + D) + u * lkQ h D k := by positivity
  have p4 : 0 < k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k) := by positivity
  have d1 : u * D + u * k + h = h + u * (D + k) := by ring
  have d2 : u * k + h + D = h + D + u * k := by ring
  have d4 : u * h * D + u * h * k + u * D ^ 2 + u * D * k - h * k =
    u * ((h + D) * (D + k)) - h * k := by ring
  have d5 : h + (D + k) = h + D + k := by ring
  have b0 : lkTb h D - (g6Rat h D k 0).val u = (h + D) / h := by sl_unfold [g6Rat, lkTb]
  have b1 : lkTb h D - (g6Rat h D k 1).val u = D / h := by
    sl_unfold [g6Rat, lkTb]; field_simp; ring
  have b4 : lkTb h D - (g6Rat h D k 4).val u =
      (u * ((h + D) * (D + k)) - h * k) / (h * (h + u * (D + k))) := by
    sl_unfold [g6Rat, lkTb]; field_simp; ring
  have b5 : lkTb h D - (g6Rat h D k 5).val u = k * (u * ((h + D) * (D + k)) - h * k) /
      (h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k))) := by
    have e : h * (k ^ 2 + (h + D) * k + (h + D) * (D + k)) + u * (h * (D + k) * k) =
      h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) := by ring
    sl_unfold [g6Rat, lkTb]; rw [e]; field_simp; ring
  have b6 : lkTb h D - (g6Rat h D k 6).val u = (h + D) * (u * ((h + D) * (D + k)) - h * k) /
      (h * (h * (h + D) + u * lkQ h D k)) := by
    sl_unfold [g6Rat, lkTb]; field_simp; simp only [lkQ]; ring
  rw [b0, b1, b4, b5, b6]
  simp only [lkPf, lkKap, lkTb, i1IdC50, i1IdC46, i1IdC49, i1IdC21, i1IdC39, i1IdC58, i1IdC17,
    i1IdC45, i1IdC47, d1, d2, d4, d5]
  obtain ⟨E, hE⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← hE] at n1 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> (try simp only [hE, lkQ]) <;> ring

/-- **The value of `T(12,13;6)` as rows of the common table**, outside the roots. -/
theorem g6_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hD : D ≠ 0) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValG6 h D k m u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowD12136 := by
  have hM := g6G_mult hh hH hG hk hm hm2 hu huL
  have hY := fun v => g6G_ker (v := v) hh hH hG hk hm hm2 hu huL
  have hK := g6KS_value hh hH hG hk hu huL hM hY
  have hA := g6A1_value hM hK
  have hR := fun I S => g6Row_value (I := I) (S := S) hh hH hG hk hM hY
  obtain ⟨e0, e1, eb, f0, f1, f4, f5, f6⟩ := g6_poles hh hH hG hk hD hu huL
  have r49 := (Bool.and_eq_true _ _ ▸ g6_row49 : _ ∧ _).1
  have h47 : i1IdRowD12136_5_0 = i1IdRowD12136_1_0 := rfl
  have h17 : i1IdRowD12136_6_0 = i1IdRowD12136_2_0 := rfl
  simp only [i1IdSum, i1IdRowD12136, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h47, h17, hR _ _ g6_row39, hR _ _ g6_row45, hR _ _ g6_row58, hR _ _ g6_row46, hR _ _ g6_row21,
    hR _ _ g6_row49, hR _ _ g6_row50, value_append, g6Row_val hM hY r49, i1Neg_value, hA,
    hK [] (by decide),
    g6B1_value (x := 0) hM hK (by decide), g6B1_value (x := 1) hM hK (by decide),
    g6B1_value (x := 4) hM hK (by decide), g6B1_value (x := 5) hM hK (by decide),
    g6B1_value (x := 6) hM hK (by decide)]
  rw [g6_groups]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, eb, f0, f1, f4, f5,
    f6, i1IdCoef]
  ring

end QED.ThreeLoopE
