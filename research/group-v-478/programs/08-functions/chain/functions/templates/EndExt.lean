/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.LabelExt
public import @@NS@@.EndLimits
public import @@NS@@.Functions
public import QED.Algebra.RowCert.Main

/-!
# All functions of @@NAME@@ are holomorphic near the dimension four

A function is a combination of labels of the hosts whose coefficients are polynomials in `z` and
`d - 4`. A combination passes the test if its labels are among the @@WPLAIN@@ functions without a
numerator, or if it is one of the @@WNUM@@ identities for the functions with a numerator.

* `extTest`: the test, a comparison of stored numbers;
* `ext_of_extTest`: **a combination that passes the test** has a holomorphic extension near
  `(4, z₀)`, for each `z₀ < 1`.
-/

@[expose] public section

open Filter Topology QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open QED.Algebra.RowCert (Side Poly)
open QED.FourLoop.SetThree.Num (toFour)

namespace @@NS@@

variable {l : Filter ℝ} [l.NeBot]

@@if squares@@
/-- The labels of the identities belong to the families, and the digits of their numerators are at
most `6`. -/
theorem endRows_digits : (endRows.all fun r => Nat.blt (r.2.1 / 16 ^ 14) @@NFAM@@ &&
    (List.range 14).all fun a => Nat.blt a 11 || Nat.ble (dgt r.2.1 a) 6) = true := by
  decide +kernel

/-- **The labels with a numerator** are holomorphic near `d = 4`. -/
theorem ext_endLabel {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) (hl : l ≤ toFour)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => probAll.packVal 14 x.1 x.2 r.2.1 := by
  have h0 := List.all_eq_true.1 endRows_digits r hr
  rw [Bool.and_eq_true, Nat.blt_eq] at h0
  refine ext_of_limit (belowAll ⟨_, h0.1⟩)
    ((by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).K = 14) ⟨_, h0.1⟩) rfl (fun a h1 h2 => ?_)
    (hl.trans toFour_le) hi (gt_mem_nhds hz) ?_
  · have h3 := List.all_eq_true.1 h0.2 a (List.mem_range.2 h1)
    rw [(by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).N = 11) ⟨_, h0.1⟩] at h2
    rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h3
    exact h3.resolve_left (by omega)
  · filter_upwards [gt_mem_nhds hz] with z hz
    obtain ⟨L, h⟩ := tendsto_at hz.le (tendsto_endRow hr hz.le)
    exact ⟨_, h.mono_left hl⟩

@@else@@
/-- The digits of the numerators of the labels with a numerator are at most `6`. -/
theorem numLabels_digits : (numLabels.all fun u => (List.range 14).all fun a =>
    Nat.blt a 11 || Nat.ble (dgt u.1.1 a) 6) = true := by decide +kernel

/-- **The labels with a numerator** are holomorphic near `d = 4`. -/
theorem ext_numLabel {u : (ℕ × Lab) × Flat} (hu : u ∈ numLabels) (hl : l ≤ toFour)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => probAll.packVal 14 x.1 x.2 u.1.1 := by
  have h0 := List.all_eq_true.1 numLabels_ok u hu
  rw [fastOk, Bool.and_eq_true, Nat.blt_eq] at h0
  refine ext_of_limit (belowAll ⟨_, h0.1⟩)
    ((by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).K = 14) ⟨_, h0.1⟩) rfl (fun a h1 h2 => ?_)
    (hl.trans toFour_le) hi (gt_mem_nhds hz) ?_
  · have h3 := List.all_eq_true.1 (List.all_eq_true.1 numLabels_digits u hu) a (List.mem_range.2 h1)
    rw [(by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).N = 11) ⟨_, h0.1⟩] at h2
    rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h3
    exact h3.resolve_left (by omega)
  · filter_upwards [gt_mem_nhds hz] with z hz
    obtain ⟨L, h⟩ := tendsto_at hz.le (tendsto_numLabel hu hz.le)
    exact ⟨_, h.mono_left hl⟩

@@fi@@
/-- **The identities of the functions with a numerator** are holomorphic near `d = 4`. -/
theorem ext_endRow {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) (hl : l ≤ toFour)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => (r.2.2.map fun u =>
      (u.2.2 : ℂ) * (x.2 : ℂ) ^ u.2.1 * prob.packVal 14 x.1 x.2 u.1).sum := by
@@if squares@@
  have h2 := ext_endLabel hr hl hi hz
@@else@@
  obtain ⟨u, hu, h1⟩ := exists_numLabel hr
  have h2 := ext_numLabel hu hl hi hz
  rw [h1] at h2
@@fi@@
  refine h2.congr ?_
  have h3 : ∀ᶠ d : ℝ in l, 0 < d :=
    Filter.Eventually.filter_mono (hl.trans toFour_le) (lt_mem_nhds (by norm_num))
  filter_upwards [tendsto_fst.eventually (hi.and h3), tendsto_snd.eventually (gt_mem_nhds hz)]
    with x h4 h5
  exact endRows_eq hr h4.1 h4.2 h5.le

/-- The terms of a combination of labels. -/
def flatSide (S : Side) : List (ℕ × ℕ × ℕ × ℤ) :=
  S.flatMap fun u => u.2.map fun t => (u.1, t)

/-- What the test compares a combination with: the places of its labels among the functions without
a numerator, or the place of an identity. -/
inductive ExtRef where
  /-- the places of the labels in `functions` -/
  | plain (is : List ℕ)
  /-- the place in `endRows` -/
  | num (j : ℕ)

/-- **The test of a combination.** -/
def extTest (S : Side) : ExtRef → Bool
  | .plain is => S.length = is.length &&
      (S.zip is).all fun u => Nat.blt u.2 @@NPLAIN@@ && Nat.beq u.1.1 (functions.getD u.2 (0, 0, [])).1
  | .num j => Nat.blt j @@NNUM@@ && (flatSide S).isPerm
      ((endRows.getD j (0, 0, [])).2.2.map fun u => (u.1, u.2.1, 0, u.2.2))

/-- The sum over a side is the sum over its list of terms. -/
theorem sum_flatSide (S : Side) (x y : ℂ) (V : ℕ → ℂ) :
    (S.map fun u => Poly.eval x y u.2 * V u.1).sum =
    ((flatSide S).map fun t => (t.2.2.2 : ℂ) * (x ^ t.2.1 * y ^ t.2.2.1) * V t.1).sum := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    rw [List.map_cons, List.sum_cons, ih, show flatSide (u :: S) =
      (u.2.map fun t => (u.1, t)) ++ flatSide S from rfl, List.map_append, List.sum_append]
    refine congrArg (· + _) ?_
    rw [Poly.eval, ← List.sum_map_mul_right, List.map_map]
    rfl

omit [l.NeBot] in
/-- A polynomial in the external square and in `d - 4` has the extension given by its values. -/
theorem ext_polyEval (p : Poly) (z₀ : ℝ) :
    Ext l z₀ 0 fun x => Poly.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) p := by
  refine Ext.list_sum p (f := fun u x => (u.2.2 : ℂ) * ((x.2 : ℂ) ^ u.1 * ((x.1 : ℂ) - 4) ^ u.2.1))
    fun u _ => ?_
  refine (Ext.const (u.2.2 : ℂ)).mul_left (.mul_left (.right (g := fun t => t ^ u.1) ?_)
    (.left (g := fun d => (d - 4) ^ u.2.1) ?_))
  · exact .of_forall fun t => by fun_prop
  · exact .of_forall fun t => by fun_prop

/-- **A combination that passes the test** is holomorphic near `(4, z₀)`, for each `z₀ < 1`. -/
theorem ext_of_extTest {S : Side} {c : ExtRef} (h : extTest S c = true) (hl : l ≤ toFour)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => (S.map fun u =>
      Poly.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) u.2 * prob.packVal 14 x.1 x.2 u.1).sum := by
  match c, h with
  | .plain is, h =>
    simp only [extTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine Ext.list_sum S (f := fun u x =>
      Poly.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) u.2 * prob.packVal 14 x.1 x.2 u.1) fun u hu => ?_
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hu
    have h1 := h.2 (S[i], is[i]) (by
      rw [← List.getElem_zip (h := by simp [hi', ← h.1])]
      exact List.getElem_mem _)
    rw [Nat.blt_eq] at h1
    have h2 : is[i] < functions.length := by rw [length_functions]; exact h1.1
    have h3 : S[i].1 = functions[is[i]].1 := by
      have h4 := Nat.eq_of_beq_eq_true h1.2
      rwa [List.getD_eq_getElem _ _ h2] at h4
    have h5 := List.all_eq_true.1 functions_ok _ (List.getElem_mem h2)
    rw [functionOk, Bool.and_eq_true, Nat.blt_eq] at h5
    rw [h3]
    exact (ext_polyEval _ z₀).mul_left (ext_mix h5.1 h5.2 (hl.trans toFour_le) hi hz)
  | .num j, h =>
    rw [extTest, Bool.and_eq_true, Nat.blt_eq] at h
    have h1 : j < endRows.length := h.1.trans_eq (by decide +kernel)
    have h2 := List.isPerm_iff.1 h.2
    rw [List.getD_eq_getElem _ _ h1] at h2
    refine (ext_endRow (List.getElem_mem h1) hl hi hz).congr (.of_forall fun x => ?_)
    refine Eq.trans ?_ (sum_flatSide S _ _ fun κ => prob.packVal 14 x.1 x.2 κ).symm
    rw [(h2.map _).sum_eq, List.map_map]
    simp [Function.comp_def]

end @@NS@@

end
