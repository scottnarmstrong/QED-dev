/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutC0.Arith1
public import QED.FourLoop.SetThree.Num.CutC0.Arith2
public import QED.FourLoop.SetThree.Num.CutC0.Arith3
public import QED.FourLoop.SetThree.Num.CutC0.Matrix
public import QED.FourLoop.SetThree.Num.CutC0.Checks
public import QED.FourLoop.SetThree.Num.Exist
public import QED.Algebra.CompactCert.Cut

/-!
# The reduction of the family `f3c` with the photon `0` massive, modulo `(d - 4) ^ 9`

`reduction`: a combination of values of labels of the sector `6`, times the polynomial `q`, is a
combination of the values of the masters, up to `(d - 4) ^ 9` times an explicit combination of
values. It holds for all irrational `d > 0` and all `t > 0`. The variables of all polynomials are
the squared mass `t` and `d - 4`. The values carry the sign `(-1) ^ (sum of the powers)`
(`secVal`).
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.CutC0

/-- The second and the third part of the arithmetic check together. -/
theorem arith : arithOkC box.cut codes first anch layers (.node 5888 rest₂ rest₃) 23525 (fun v =>
    packOk 9 0 (rows.get fun k => k) v masters target.length) = true := by
  have h := arithOkC_join (m := 5888) arith₂ arith₃
  simpa only [Bool.true_and] using h

/-- The checks of the certificate. -/
theorem checks : CutChecks box 2 9 rels zeros codes rows first anch layers rest q 30
    target masters.length 23525 194926 fun v =>
      packOk 9 0 (rows.get fun k => k) v masters target.length :=
  ⟨small, arithOkC_join arith₁ arith, link, count_cols, count_rows, labels_ok⟩

/-- The values of the sector satisfy the relations of the rows. -/
theorem solves {d t : ℝ} (hd : 0 < d) (hd' : Irr d) (ht : 0 < t) (z : ℂ) :
    Solves rels zeros rows (target.length + masters.length) 23525 (secVal prob d t 6) (t : ℂ)
      ((d : ℂ) - 4) z :=
  solves_sector_cut hd hd' ht.le ((fams 6 (by norm_num)).fine hd' ht) rfl (by norm_num) small_shift
    moves_ok syms_ok rows_ok zeros_ok z

/-- **The reduction modulo `(d - 4) ^ 9`.** The multipliers `v` do not depend on `d` and `t`. -/
theorem reduction : ∃ v : ℕ → ℕ, ∀ d t : ℝ, 0 < d → Irr d → 0 < t →
    q.eval (t : ℂ) (d - 4) 1 * (target.map fun u => u.2.eval (t : ℂ) (d - 4) 1 *
        secVal prob d t 6 (vec 9 u.1)).sum -
      (masters.map fun u => box.val u.2 (t : ℂ) (d - 4) 1 *
        secVal prob d t 6 (vec 9 u.1)).sum =
      ((d : ℂ) - 4) ^ 9 * cutRem box 9 codes (colsOf layers rest).toList q target v
        (secVal prob d t 6) (t : ℂ) (d - 4) 1 := by
  obtain ⟨v, h⟩ := checks.reduction_packed
  exact ⟨v, fun d t hd hd' ht => h _ _ _ _ (solves hd hd' ht 1)⟩

end QED.FourLoop.SetThree.Num.CutC0
