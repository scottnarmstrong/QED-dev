/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.All
public import QED.FourLoop.LoopD.NumD.Solution.RowMatch0
public import QED.FourLoop.LoopD.NumD.Solution.RowMatch1
public import QED.FourLoop.LoopD.NumD.Solution.RowMatch2
public import QED.FourLoop.LoopD.NumD.Combined

/-!
# The equations of the functions of the group IV(d)

* `solBad`: the points `x` that are left out, a finite set;
* `sol_all`: **the stored equation of every function holds at `d = 4`** outside `solBad`. Only the
  functions and their derivatives occur.
-/

public section

open QED.Algebra.RowCert (sideVal)
open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

namespace QED.FourLoop.LoopD.NumD

variable {bad : Finset ℝ}

/-- The points that are left out. -/
@[expose] noncomputable def solBad : Finset ℝ := Solution.points

/-- The column of a function that is a single label has its value. -/
private theorem value_fun {j : ℕ} (h : Solution.funOk j = true) (d x : ℝ) :
    Solution.W d x (Solution.D.col j) = extVal S N d x j := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have hj : j < N := by
    rw [sameLab] at h2
    split_ifs at h2 with h3 h4
    exact h4
  have hl : (⟨j, hj⟩ : Fin N) ≠ lim := fun h3 => by
    have h4 : j = 298 := congrArg Fin.val h3
    subst h4
    exact absurd h1 (by decide)
  obtain ⟨h3, h4⟩ := sameLab_spec h2
  rw [Solution.W, GroupData.joinVal, ite_eq_left h3]
  refine (h4 _ N d x).trans ?_
  rw [extVal_of_lt _ _ _ _ hj, extVal_of_lt _ _ _ _ hj, S_ne hl]

/-- The column of the derivative `i` of the table. -/
private theorem value_slope {i : ℕ} (hi : i < System3.N)
    (hb : Solution.T.back (1418 + i) = System.K + i) (d x : ℝ) : Solution.W d x (1418 + i) =
      slopeVal (System3.label ((⟨i, hi⟩ : Fin System3.N).castLE (by decide))) d x := by
  rw [Solution.W, hb, GroupData.joinVal, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  exact extVal_slope _ (by decide) d x ⟨i, hi⟩

private theorem back_slope : ∀ i < 309, Solution.T.back (1418 + i) = System.K + i := by
  decide +kernel

private theorem labels_same : ∀ i : Fin N, i ≠ lim →
    System3.label (i.castLE (by decide)) = label i := by
  decide +kernel

private theorem value_der (i : Fin N) (hi : i ≠ lim) (d x : ℝ) :
    Solution.W d x (1418 + i) = extVal S N d x (N + i) := by
  have h1 : (i : ℕ) < 309 := i.2.trans (by decide)
  rw [value_slope h1 (back_slope i h1), extVal_slope S le_rfl]
  have h2 := labels_same i hi
  have h3 : slopeVal (System3.label (i.castLE (by decide))) d x =
      (sideVal (lab d x) x ((d : ℂ) - 4) (Families.slopeSide (S i))).re := by
    rw [h2, S_ne hi]
    rfl
  exact h3

/-- The derivatives of the parts of the sum, with their coefficients. -/
private def parts : List (ℕ × ℤ) :=
  [(298, -1), (299, -2), (300, -2), (301, 1), (302, 4), (303, 3), (304, 3), (305, -6), (306, -3),
    (307, -6), (308, 5)]

private theorem parts_label : parts.map (fun q =>
    (if h : q.1 < System3.K then System3.label ⟨q.1, h⟩ else 0, q.2)) = sumList := by
  decide +kernel

private theorem parts_form : Solution.E.q1.form.take 11 =
    parts.map fun q => (1418 + q.1, Packed.scaleL q.2 (Row.eqLead lim)) := by
  decide +kernel

private theorem parts_sum (d x : ℝ) :
    Form.sum (fun l => evp l x) (Solution.W d x)
      (Solution.E.q1.form.take 11) = evp (Row.eqLead lim) x * extVal S N d x (N + 298) := by
  have h1 : extVal S N d x (N + 298) = partVal sumList d x :=
    extVal_slope_sum le_rfl (j := 298) (by decide) (by
      change (S lim).Perm _
      rw [S_lim]) d x
  rw [parts_form, h1, ← parts_label, partVal, Form.sum, List.map_map, List.map_map,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have h2 : q.1 < 309 := by
    have h3 : ∀ q ∈ parts, q.1 < 309 := by decide
    exact h3 q hq
  have h4 : q.1 < System3.K := h2.trans (by decide)
  simp only [Function.comp_apply, dite_eq_left h4]
  rw [value_slope h2 (back_slope _ h2), Packed.evp_scaleL]
  change _ * slopeVal (System3.label ⟨q.1, h4⟩) d x = _
  ring

private theorem coef_vanishes {i : ℕ} (hi : i < N) (hl : (⟨i, hi⟩ : Fin N) ≠ lim)
    {q : GroupData.Der} (h : q.form.Vanishes bad Solution.W)
    (ht : and (Nat.beq q.c (Nat.add 1418 i)) (Solution.coefTest i q.a q.s) = true) :
    (rowForm (N + i) (Row.eqLead ⟨i, hi⟩) (Row.eqCoef ⟨i, hi⟩)).Vanishes bad (extVal S N) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
  rw [Solution.coefTest, dite_eq_left hi] at h2
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
  refine row_of_der h (of_decide_eq_true h2) h3 (fun a ha d x => value_fun ha d x) fun d x => ?_
  rw [Nat.eq_of_beq_eq_true h1]
  exact value_der ⟨i, hi⟩ hl d x

private theorem rows_test : ∀ i < 297, Solution.rowTest i = true := by
  refine Range.all ?_
  refine range_of_test (b := 33) Solution.rows_test0 rfl ?_
  refine range_of_test (b := 66) Solution.rows_test1 rfl ?_
  refine range_of_test (b := 99) Solution.rows_test2 rfl ?_
  refine range_of_test (b := 132) Solution.rows_test3 rfl ?_
  refine range_of_test (b := 165) Solution.rows_test4 rfl ?_
  refine range_of_test (b := 198) Solution.rows_test5 rfl ?_
  refine range_of_test (b := 231) Solution.rows_test6 rfl ?_
  refine range_of_test (b := 264) Solution.rows_test7 rfl ?_
  refine range_of_test (b := 297) Solution.rows_test8 rfl ?_
  exact GroupData.range_nil 297

/-- **The system at `d = 4`**: the stored equation of every function holds. -/
theorem sol_all (hb : solBad ⊆ bad) (i : Fin N) :
    (rowForm (N + i) (Row.eqLead i) (Row.eqCoef i)).Vanishes bad (extVal S N) := by
  obtain ⟨i, hi⟩ := i
  rcases Nat.lt_trichotomy i 297 with h | rfl | h
  · exact coef_vanishes hi (fun h1 => absurd (congrArg Fin.val h1) (h.trans (by decide)).ne)
      (Solution.ders hb i (h.trans (by decide))) (rows_test i h)
  · have h : (297 : ℕ) ≠ 298 := by decide
    exact coef_vanishes hi (fun h1 => absurd (congrArg Fin.val h1) h)
      (Solution.der297 hb) Solution.row297_test
  · obtain rfl : i = 298 := by
      have h1 : i < 299 := hi
      omega
    refine row_of_forms (α := Solution.D.col) (p := Solution.funOk)
      (o := Solution.E.q1.form.take 11) (s := Solution.E.q1.form.drop 11) ?_
      Solution.row298_test (fun a ha d x => value_fun ha d x) (fun d x => parts_sum d x)
    rw [List.take_append_drop]
    exact Solution.der298 hb

end QED.FourLoop.LoopD.NumD

end
