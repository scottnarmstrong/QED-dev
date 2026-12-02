/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePoles
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplRegTerms
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplNorm

/-!
# Set (d), master I₁₂: endpoint formulas for the face primitive

At each endpoint, the logarithmic polynomial of the regular rational
terms and the corresponding pole correction give the endpoint value.
-/

public section

open Set Real Filter
open scoped Topology

namespace QED.ThreeLoopD

/-- Select the terms with scalar factors regular at zero. -/
@[expose] def i12HSBadLeftRegular (ts : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  ts.filter fun m => decide (0 ≤ m.xPower)

/-- Select the terms with scalar factors singular at zero. -/
@[expose] def i12HSBadLeftSingular (ts : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  ts.filter fun m => !decide (0 ≤ m.xPower)

/-- Select the terms with scalar factors regular at one. -/
@[expose] def i12HSBadRightRegular (ts : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  ts.filter fun m => decide (0 ≤ m.oneSubPower)

/-- Select the terms with scalar factors singular at one. -/
@[expose] def i12HSBadRightSingular (ts : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  ts.filter fun m => !decide (0 ≤ m.oneSubPower)

private theorem i12HSBad_hpl_split (p : I12HSBadHplTerm → Bool)
    (ts : List I12HSBadHplTerm) (x : ℝ) :
    i12HSBadHplEval ts x =
      i12HSBadHplEval (ts.filter p) x + i12HSBadHplEval (ts.filter fun m => !p m) x := by
  induction ts with
  | nil => simp [i12HSBadHplEval]
  | cons m ts ih =>
    cases h : p m <;>
      simp only [List.filter_cons, h, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false,
        i12HSBadHplEval, List.map_cons, List.sum_cons] at ih ⊢ <;>
      rw [ih] <;> ac_rfl

theorem i12HSBad_left_endpoint (ts : List I12HSBadHplTerm)
    (ps : List I12HSBadFacePoleTerm) (v : ℝ)
    (hp : ∀ m ∈ ps, 2 ≤ m.firstPower + m.secondPower)
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, i12HSBadHplEval (i12HSBadLeftSingular ts) x =
      i12HSBadHplEval (ps.flatMap (·.terms false)) x)
    (hv : ∀ x : ℝ, i12HSBadHplLeftReg (i12HSBadLeftRegular ts) x = v) :
    Tendsto (i12HSBadHplEval ts) (𝓝[>] 0) (𝓝 v) := by
  have Hr := i12HSBad_hpl_left_regular_error (i12HSBadLeftRegular ts)
    (fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2)
  have Hp := i12HSBad_face_poles_left_limit ps hp
  have H := (Hr.add Hp).add_const v
  rw [add_zero, zero_add] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [i12HSBad_hpl_split (fun m => decide (0 ≤ m.xPower)) ts x, ← i12HSBadLeftRegular,
    ← i12HSBadLeftSingular, he x hx, i12HSBad_face_poles_left_eval ps hx, hv]
  abel

theorem i12HSBad_right_endpoint (ts : List I12HSBadHplTerm)
    (ps : List I12HSBadFacePoleTerm) (v : ℝ)
    (hp : ∀ m ∈ ps, 0 < m.firstPower + m.secondPower)
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, i12HSBadHplEval (i12HSBadRightSingular ts) x =
      i12HSBadHplEval (ps.flatMap (·.terms true)) x)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, i12HSBadHplRightReg (i12HSBadRightRegular ts) x +
      (ps.map (·.linear x)).sum = v) :
    Tendsto (i12HSBadHplEval ts) (𝓝[<] 1) (𝓝 v) := by
  have Hr := i12HSBad_hpl_right_regular_error (i12HSBadRightRegular ts)
    (fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2)
  have Hp := i12HSBad_face_poles_right_error ps hp
  have H := (Hr.add Hp).add_const v
  rw [add_zero, zero_add] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [i12HSBad_hpl_split (fun m => decide (0 ≤ m.oneSubPower)) ts x, ← i12HSBadRightRegular,
    ← i12HSBadRightSingular, he x hx, i12HSBad_face_poles_right_eval ps hx, ← hv x hx]
  abel

end QED.ThreeLoopD
