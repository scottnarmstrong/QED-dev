/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrG2Data
public import QED.ThreeLoopE.SetEI1BrLetters

/-!
# The value of `T(10,12;2)` as rows of words

The value `i1BValG2` of the term with the pole `δ` is the sum of the rows `i1IdRowD10122`
(`g2_bridge`), outside the roots of the common table.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable QED.Polylog.MwordSum
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The words in `u` of the term, glued at the roots `g2Z`. -/
noncomputable def g2G (h D k u : ℝ) (v : List ℕ) : ℝ :=
  mwordGlues 0 ((g2Z h D k).sort (· ≤ ·)) (v.map (g2Root h D k)) u

theorem g2G_mult (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ g2Z h D k) : Mult (g2G h D k u) :=
  (g2_sys hh hH hG hk hD).mult hu hZ

/-- A word of the term. -/
theorem g2E_value (w : List ℕ) :
    (g2E w).value 0 (i1IdLim h D k) (g2G h D k u) = g2V h D k u w := by
  refine (value_ren (Λ := g2Lim h D k) (Y := g2G h D k u) (fun p _ => by rw [List.map_id])
    fun _ _ _ _ i _ => ?_).trans rfl
  match i with
  | 0 | 1 | 4 => rfl
  | 2 => simp only [g2Lim, g2LimI, i1IdLim]; congr 1; ring
  | 3 => simp only [g2Lim, g2LimI, i1IdLim, lkQ]; congr 1 <;> ring
  | _ + 5 => simp only [g2Lim, g2LimI, i1IdLim, lkQ]; congr 1; ring

/-- A word of a row, glued at the roots `L`. -/
theorem g2G_ker (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    {L : List ℝ} (hL : (0 :: L).Pairwise (· < ·)) (hs : ∀ z ∈ g2Z h D k, z ∈ L) (m : ℝ)
    (hu : 0 < u) (huL : u ∉ L) {v : List ℕ} (hv : (v.all fun j => g2KerL.contains j) = true) :
    i1IdY L h D k m u v = g2G h D k u (v.map g2Ker) := by
  have e : v.map (i1IdKer h D k m) = (v.map g2Ker).map (g2Root h D k) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have h1 : j ∈ g2KerL := by simpa using List.all_eq_true.1 hv j hj
    have q1 : h ^ 2 + 2 * h * D + 2 * h * k + D ^ 2 + D * k = lkQ h D k := by rw [lkQ]; ring
    simp only [g2KerL, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> simp only [Function.comp_apply, i1IdKer, g2Ker, g2Root, q1] <;>
      first | done | ring1
  rw [i1IdY, e, g2G, (g2_sys hh hH hG hk hD).glues_more hL hs hu huL]

section Rows

variable {L : List ℝ}

/-- A moving word of a row. -/
theorem g2H_value (hY : ∀ v, (v.all fun j => g2KerL.contains j) = true →
    i1IdY L h D k m u v = g2G h D k u (v.map g2Ker)) {w : List ℕ}
    (hw : i1Sup g2KerL (i1IdT.fib w.length w) = true) :
    (g2H w).value 0 (i1IdLim h D k) (g2G h D k u) = i1IdH L h D k m u w :=
  value_ren (fun p hp => (hY _ (List.all_eq_true.1 hw p hp)).symm) fun _ _ _ _ _ _ => rfl

/-- A word of a row in letters without `u`. -/
theorem g2At_value (hM : Mult (g2G h D k u)) (hY : ∀ v, (v.all fun j => g2KerL.contains j) = true →
    i1IdY L h D k m u v = g2G h D k u (v.map g2Ker)) {w : List ℕ} (hw : g2CW.contains w = true) :
    value 0 (i1IdLim h D k) (g2G h D k u) (g2At w) = i1IdH L h D k m u w := by
  rw [i1IdH, value_eq_of_equal (List.all_eq_true.1 g2_atoms w (by simpa using hw))]
  simp [g2At, keyValue, hM.one, hY [] rfl]

/-- A row. -/
theorem g2Row_value (hM : Mult (g2G h D k u)) (hY : ∀ v, (v.all fun j => g2KerL.contains j) = true →
    i1IdY L h D k m u v = g2G h D k u (v.map g2Ker)) {I : Input} {S : MwordSum}
    (hS : (g2Ok I && equal (g2Row I) S) = true) :
    i1IdVal L h D k m u I = S.value 0 (i1IdLim h D k) (g2G h D k u) := by
  rw [Bool.and_eq_true] at hS
  rw [← value_eq_of_equal hS.2, g2Row, i1Flat_value, i1IdVal]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have h1 := List.all_eq_true.1 hS.1 q hq
  rw [Bool.and_eq_true] at h1
  have h2 (W : List (List ℕ)) (hW : ∀ w ∈ W, g2CW.contains w = true) :
      (W.foldr (fun w S => mul (g2At w) S) [([q.2.2.map g2Ker], q.1)]).value 0 (i1IdLim h D k)
        (g2G h D k u) = (W.map (i1IdH L h D k m u)).prod * (poly 0 q.1 *
          i1IdY L h D k m u q.2.2) := by
    induction W with
    | nil => simp [keyValue, hY _ h1.1]
    | cons w W ih =>
      rw [List.foldr_cons, mul_value _ _ hM, ih fun w hw => hW w (List.mem_cons_of_mem _ hw),
        g2At_value hM hY (hW w List.mem_cons_self), List.map_cons, List.prod_cons, mul_assoc]
  rw [h2 _ (List.all_eq_true.1 h1.2)]; ring

/-- The coefficients of the words of the term as formal sums. -/
theorem g2KS_value (hM : Mult (g2G h D k u)) (hY : ∀ v, (v.all fun j => g2KerL.contains j) = true →
    i1IdY L h D k m u v = g2G h D k u (v.map g2Ker))
    (h9 : log (i1IdLet h D k u 9) = -i1IdH L h D k m u [9])
    (h12 : log (i1IdLet h D k u 12) = -i1IdH L h D k m u [12])
    (hd : dilogI (1 - i1IdLet h D k u 12) = -i1IdH L h D k m u [1, 12]) :
    ∀ w ∈ g2Words, value 0 (i1IdLim h D k) (g2G h D k u) (g2KS w) = g2K u h D k w := by
  have q1 : h ^ 2 + 2 * h * D + 2 * h * k + D ^ 2 + D * k = lkQ h D k := by rw [lkQ]; ring
  have eA : g2A u h D k = i1IdLet h D k u 9 := by
    simp only [g2A, i1IdLet, q1]; congr 1 <;> ring
  have eQ : g2CQ u h D k = i1IdLet h D k u 12 := by
    simp only [g2CQ, i1IdLet, q1, lkQ]; congr 1 <;> ring
  rw [← g2H_value hY (by decide +kernel)] at h9 h12 hd
  simp only [g2Words, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [g2KS, g2K, g2Coef, eA, eQ, h9, h12, hd, value_append, mul_value _ _ hM,
    i1Neg_value, neg_neg, neg_mul_neg, sub_neg_eq_add] <;>
    simp [value, keyValue, poly, hM.one]

/-- The words with a further first letter. -/
theorem g2A1_value (hM : Mult (g2G h D k u)) (hK : ∀ w ∈ g2Words,
    value 0 (i1IdLim h D k) (g2G h D k u) (g2KS w) = g2K u h D k w) (l : ℕ) :
    value 0 (i1IdLim h D k) (g2G h D k u) (g2A1 l) =
      (g2Words.map fun w => g2K u h D k w * g2V h D k u (l :: w)).sum := by
  rw [g2A1, i1Dot_value hM]
  exact congrArg List.sum (List.map_congr_left fun w hw => by rw [hK w hw, g2E_value])

/-- The differences for the double pole. -/
theorem g2B1_value (hM : Mult (g2G h D k u)) (hK : ∀ w ∈ g2Words,
    value 0 (i1IdLim h D k) (g2G h D k u) (g2KS w) = g2K u h D k w) {x : ℕ}
    (hx : ∀ w ∈ g2Hd x, w ∈ g2Words) : value 0 (i1IdLim h D k) (g2G h D k u) (g2B1 x) =
      ((g2Hd x).map fun w => g2K u h D k w *
        (g2V h D k u w - g2V h D k u (4 :: w.tail))).sum := by
  rw [g2B1, i1Dot_value hM]
  exact congrArg List.sum (List.map_congr_left fun w hw => by
    rw [hK w (hx w hw), value_append, i1Neg_value, g2E_value, g2E_value, sub_eq_add_neg])

end Rows

/-- The value of the term, sorted by its rational coefficients. -/
theorem g2_groups : i1BValG2 h D k u =
    lkPf u h D k 0 * (g2Words.map fun w => g2K u h D k w * g2V h D k u (1 :: w)).sum +
    lkPf u h D k 1 * (g2Words.map fun w => g2K u h D k w * g2V h D k u (5 :: w)).sum -
    (lkPf u h D k 0 + lkPf u h D k 1) *
      (g2Words.map fun w => g2K u h D k w * g2V h D k u (4 :: w)).sum +
    lkPf u h D k 2 / lkTb h D * g2K u h D k [] +
    ([0, 1, 2, 3, 6, 8].map fun x => lkPf u h D k 2 / (lkTb h D - (g2Rat h D k x).val u) *
      ((g2Hd x).map fun w => g2K u h D k w *
        (g2V h D k u w - g2V h D k u (4 :: w.tail))).sum).sum := by
  simp only [i1BValG2, g2Words, g2Hd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, reduceCtorEq, ite_false, List.headD_cons, List.tail_cons, div_eq_mul_inv]
  ring

/-- The rational coefficients of the term in those of the rows. -/
theorem g2_poles (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ g2Z h D k) :
    lkPf u h D k 0 = -i1IdC50 h D k u ∧
    lkPf u h D k 1 = i1IdC46 h D k u + i1IdC49 h D k u + i1IdC50 h D k u ∧
    lkPf u h D k 2 / lkTb h D = i1IdC21 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g2Rat h D k 0).val u) = i1IdC21 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g2Rat h D k 1).val u) = -i1IdC46 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g2Rat h D k 2).val u) = i1IdC20 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g2Rat h D k 3).val u) = i1IdC48 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g2Rat h D k 6).val u) = i1IdC51 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g2Rat h D k 8).val u) =
      i1IdC45 h D k u + i1IdC47 h D k u := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ h * k / ((h +
    D) * (D + k)) ∧ u ≠ h * k / (D * (D + k)) ∧ u ≠ h * k / (D * (h + (D + k))) ∧ u ≠ h * k * ((h +
    D) + h) / (D * lkQ h D k) := by
    simpa [g2Z, hu] using hZ
  have n1 : u * (D * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have n2 : u * ((h + D) * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have hS : 0 < h + D + k := by linarith
  have p1 : 0 < h + D + u * k := by positivity
  have p2 : 0 < h + u * (D + k) := by positivity
  have p3 : 0 < h * (h + D) + u * lkQ h D k := by positivity
  have d1 : u * D + u * k + h = h + u * (D + k) := by ring
  have d2 : u * k + h + D = h + D + u * k := by ring
  have d3 : u * D ^ 2 + u * D * k - h * k = u * (D * (D + k)) - h * k := by ring
  have d4 : u * h * D + u * h * k + u * D ^ 2 + u * D * k - h * k =
    u * ((h + D) * (D + k)) - h * k := by ring
  have d5 : h + (D + k) = h + D + k := by ring
  have b0 : lkTb h D - (g2Rat h D k 0).val u = (h + D) / h := by sl_unfold [g2Rat, lkTb]
  have b1 : lkTb h D - (g2Rat h D k 1).val u = D / h := by
    sl_unfold [g2Rat, lkTb]; field_simp; ring
  have b2 : lkTb h D - (g2Rat h D k 2).val u = -(k / h) := by
    sl_unfold [g2Rat, lkTb]; field_simp; ring
  have b3 : lkTb h D - (g2Rat h D k 3).val u = -(k / (h + D + k)) := by
    sl_unfold [g2Rat, lkTb]; rw [d5]; field_simp; simp only [lkQ]; ring
  have b6 : lkTb h D - (g2Rat h D k 6).val u =
      (u * (D * (D + k)) - h * k) / (h * (h + u * (D + k))) := by
    sl_unfold [g2Rat, lkTb]; field_simp; ring
  have b8 : lkTb h D - (g2Rat h D k 8).val u = (h + D) * (u * ((h + D) * (D + k)) - h * k) /
      (h * (h * (h + D) + u * lkQ h D k)) := by
    sl_unfold [g2Rat, lkTb]; field_simp; simp only [lkQ]; ring
  rw [b0, b1, b2, b3, b6, b8]
  simp only [lkPf, lkKap, lkTb, i1IdC50, i1IdC46, i1IdC49, i1IdC21, i1IdC20, i1IdC48, i1IdC51,
    i1IdC45, i1IdC47, d1, d2, d3, d4, d5]
  obtain ⟨E, hE⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = u * (D * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← hE] at n2 ⊢
  rw [← hF] at n1 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> (try simp only [hE, lkQ]) <;> ring

/-- The roots of the term are roots of the common table. -/
theorem g2Z_sub {z : ℝ} (hz : z ∈ g2Z h D k) : z ∈ i1IdL h D k m := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  refine i1IdL_mem.2 ⟨?_, h2⟩
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨8, by norm_num, by simp only [i1IdKer]; ring⟩
  · exact ⟨6, by norm_num, by simp only [i1IdKer]; ring⟩
  · exact ⟨3, by norm_num, by simp only [i1IdKer]; ring⟩
  · exact ⟨12, by norm_num, by simp only [i1IdKer]; ring⟩
  · exact ⟨10, by norm_num, by simp only [i1IdKer]; ring⟩
  · exact ⟨11, by norm_num, by simp only [i1IdKer, lkQ]; ring⟩

/-- **The value of `T(10,12;2)` as rows of the common table**, outside the roots. -/
theorem g2_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValG2 h D k u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowD10122 := by
  have hZ : u ∉ g2Z h D k := fun h => huL (g2Z_sub h)
  have hM := g2G_mult hh hH hG hk hD hu hZ
  have hY := fun v => g2G_ker (v := v) hh hH hG hk hD (i1IdL_pair h D k m) (fun _ => g2Z_sub)
    m hu huL
  have hK := g2KS_value hM hY (i1Id_log hh hH hG hk hu huL (by simp))
    (i1Id_log hh hH hG hk hu huL (by simp)) (i1Id_dilog hh hH hG hk hu huL (by simp))
  have hA := g2A1_value hM hK
  obtain ⟨e0, e1, eb, f0, f1, f2, f3, f6, f8⟩ := g2_poles hh hH hG hk hD hu hZ
  have r6 := g2Row_value hM hY g2_row49
  have r1 := g2Row_value hM hY g2_row46
  have r7 := g2Row_value hM hY g2_row50
  have r49 := (value_eq_of_equal (s := 0) (Λ := i1IdLim h D k) (Y := g2G h D k u)
    (Bool.and_eq_true_iff.1 g2_row49).2)
  simp only [g2In49, g2In46, g2In50] at r6 r1 r7 r49
  simp only [i1IdSum, i1IdRowD10122, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    g2Row_value hM hY g2_row45, g2Row_value hM hY g2_row21,
    g2Row_value hM hY g2_row47, g2Row_value hM hY g2_row48, g2Row_value hM hY g2_row20,
    r6, r1, r7, r49, g2Row_value hM hY g2_row51,
    value_append, i1Neg_value, hA, hK [] (by decide),
    g2B1_value (x := 0) hM hK (by decide), g2B1_value (x := 1) hM hK (by decide),
    g2B1_value (x := 2) hM hK (by decide), g2B1_value (x := 3) hM hK (by decide),
    g2B1_value (x := 6) hM hK (by decide), g2B1_value (x := 8) hM hK (by decide)]
  rw [g2_groups]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, eb, f0, f1, f2, f3,
    f6, f8, i1IdCoef]
  ring

end QED.ThreeLoopE
