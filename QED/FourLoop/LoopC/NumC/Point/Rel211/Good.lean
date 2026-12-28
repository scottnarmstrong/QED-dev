/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.StoredSystem
public import QED.FourLoop.LoopB.PointCert
public import QED.FourLoop.LoopC.NumC.Point.Rel211.Rows
public import QED.FourLoop.LoopC.NumC.Point.Rel211.Labels

/-!
# The certificate for the function 211 at `x = 1` is accepted

* `tests`: all tests of the tables;
* `good`: the certificate proves the reduction of the combination `goal`;
* `tendsto_zero`: **the combination `terms` of labels tends to zero at `x = 1`** for `d → 4`.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB QED.FourLoop.TraceModel
open QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

namespace QED.FourLoop.LoopC.NumC.Point.Rel211

theorem terms0 : TermsPart one.nT one.T.p0 (nat_lit 5) (nat_lit 0) :=
  .of_run (by decide +kernel)

theorem terms_ok : termsOk one.T one.nT = true :=
  TermsPart.termsOk
    (.nd (j' := nat_lit 524288) (.nd (j' := nat_lit 262144) (.nd (j' := nat_lit 131072) (.nd (j'
      := nat_lit 65536) (.nd (j' := nat_lit 32768) (.nd (j' := nat_lit 16384) (.nd (j' :=
      nat_lit 8192) terms0 (.nil (by decide +kernel)) (by decide +kernel)) (.nil
      (by decide +kernel)) (by decide +kernel)) (.nil (by decide +kernel)) (by decide +kernel))
      (.nil (by decide +kernel)) (by decide +kernel)) (.nil (by decide +kernel))
      (by decide +kernel)) (.nil (by decide +kernel)) (by decide +kernel)) (.nil
      (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)

/-- The cuts of the labels. -/
noncomputable def cuts : List (ℕ × ℕ) := [
  (one.B1, one.W1), (one.B2, one.W2)]

theorem tests : LabelTests pieces S partsOneThree mvPoint false one.R one.R.d
    one.T one.T.d one.L one.L.d one.d one.dS one.n one.rows one.nT one.nR one.nO one.Wt
    one.B0 cuts where
  noTerm := blockAt_constBlock (α := ByLabel.Term) .none
  rowPart := (.nd (j' := 32768) rows0 rows1 (by decide +kernel))
  rowSize := by decide +kernel
  count := by decide +kernel
  blocks := by decide +kernel
  terms := terms_ok
  srcs := by decide +kernel
  first := by decide +kernel
  funs := by decide +kernel
  labels := ⟨labels0, labels1, trivial⟩
  cut := by decide +kernel

/-- **The certificate proves the reduction.** -/
theorem good : pieces.Good S where
  reduces := tests.reduces_oneThree rfl chPoint_ok mvPoint_ok
  home := by decide +kernel
  labs := by decide +kernel
  low := by decide +kernel
  order := by decide +kernel

/-- The coefficient of `(d - 4) ^ 6` in the multiplier of the combination is not zero. -/
theorem lead : evp (coefL box one.g0 6) 1 ≠ 0 := by
  have h : (coefL box one.g0 6).sum ≠ 0 := by decide +kernel
  rw [evp_one]
  exact Int.cast_ne_zero.2 h

/-- The coefficients of the functions vanish at `d = 4`. -/
theorem funs_zero : ∀ j, (pieces.cert S).entTest j 0 0 0 [1] [[]] = true := by
  decide +kernel

/-- The functions converge at `d = 4`. -/
theorem funs_conv : ∀ j : Fin 98, convSet.has (funs.getD j 0) = true := by
  decide +kernel

/-- **The combination of labels tends to zero at `x = 1`.** -/
theorem tendsto_zero : Filter.Tendsto (fun d : ℝ => (sideVal (lab d 1) 1
    ((d : ℂ) - 4) (terms.map fun q => (q.1, [(0, 0, q.2)]))).re) SetThree.Num.toFour (nhds 0) :=
  (good.ok split).tendsto_zero_one (tabOneThree_moves chPoint_ok mvPoint_ok) good.low lead
    funs_zero (fun _ => rfl) fun j => convSet_all.convLab _ (funs_conv j)

end QED.FourLoop.LoopC.NumC.Point.Rel211

end
