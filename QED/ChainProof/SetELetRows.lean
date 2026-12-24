/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetRowShB
public import QED.ChainProof.SetELetRowShG
public import QED.ChainProof.SetELetRowShJH
public import QED.ChainProof.SetELetF3bAos
public import QED.ChainProof.SetELetF3gAos
public import QED.ChainProof.SetELetF3bD
public import QED.ChainProof.SetELetF3gD
public import QED.ChainProof.SetELetFamH
public import QED.ThreeLoopE.SetECtDensOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rows of the self-energy block

`rowR`: the functions of two photons in the letters `A` and `D` of f3b, f3g, f3j and f3h.

* `F3b.rows`, `F3g.rows`, `F3j.rows`, `F3h.rows`: the values of these letters are the lists `rowB`,
  `rowG`, `rowJ`, `rowH` of `rowR`, with `fFix` as the soft one-loop function.
* `relRows_of`: **conditional** `RelRows rowR`. The field `form` is proved. Open are the hypotheses
  `RowMassA`, `RowMassB` (the mass insertions) and `RowSoftA`, `RowSoftB` (the soft rows), each for
  the part f2a or f2b, after the mean over the names of the two photons.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.OneBlock QED.ThreeLoopE.OneFix
open QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3i.LetC
open QED.ThreeLoopE.SetEF3j (LetA.jMN)
open QED.ThreeLoopE.Engine (j2aPq j2bPq)
open QED.ChainProof.SetECrossMaj.LetJ2 (j2aDV j2bDV)

namespace QED.ChainProof.SetECrossMaj

/-- **The two-photon functions of the rows.** -/
noncomputable def rowR : RowVals where
  V₀a := rowV₀a
  V₀b := rowV₀b
  mb d x y := -32 * (d - 2) * (d - 1) * massC mom F3b.AosG0 d x y
  mg d x y := -32 * (d - 2) * (d - 1) * massC mom F3g.AosG0 d x y
  mj d x y := -2 * massC [(1, 0), (1, 1)] LetA.jMN d x y
  mh d x y := -4 * F3h.cx₂ F3h.hM d x y
  eb d x y := -128 * (d - 2) * (d - 1) * massC mom F3b.DG0 d x y
  eg d x y := -128 * (d - 2) * (d - 1) * massC mom F3g.DG0 d x y
  ej d x y := -512 * (d - 1) * (d - 2) * F3j.scalC d x y
  eh d x y := 2 * F3h.cx₂ F3h.hD d x y

/-! ### The open relations -/

/-- The mass insertions of f3b and f3g are the part f2a of `ctV1Two`. -/
def RowMassA : Prop := ForPh₂ fun d x y =>
  rowR.mb d x y + 1 / 2 * rowR.mg d x y + (rowR.mb d y x + 1 / 2 * rowR.mg d y x) =
    ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem) d x y + ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem) d y x

/-- The mass insertions of f3j and f3h are the part f2b of `ctV1Two`. -/
def RowMassB : Prop := ForPh₂ fun d x y =>
  1 / 4 * rowR.mj d x y + 1 / 6 * rowR.mh d x y +
      (1 / 4 * rowR.mj d y x + 1 / 6 * rowR.mh d y x) =
    ctTwoB 4 3 (f2bV1pTarget ++ ctF2bV1pRem) d x y +
      ctTwoB 4 3 (f2bV1pTarget ++ ctF2bV1pRem) d y x

/-- The soft rows of f3b and f3g are the part f2a of the letter `D` of `j₂`. -/
def RowSoftA : Prop := ForPh₂ fun d x y =>
  rowR.eb d x y + 1 / 2 * rowR.eg d x y + (rowR.eb d y x + 1 / 2 * rowR.eg d y x) =
    projP d * (-16 * massC j2aPq j2aDV d x y + -16 * massC j2aPq j2aDV d y x)

/-- The soft rows of f3j and f3h are the part f2b of the letter `D` of `j₂`. -/
def RowSoftB : Prop := ForPh₂ fun d x y =>
  1 / 4 * rowR.ej d x y + 1 / 6 * rowR.eh d x y +
      (1 / 4 * rowR.ej d y x + 1 / 6 * rowR.eh d y x) =
    projP d * (-16 * massC j2bPq j2bDV d x y + -16 * massC j2bPq j2bDV d y x)

/-- **The relations of the rows** from their four open parts. -/
theorem relRows_of (h₁ : RowMassA) (h₂ : RowMassB) (h₃ : RowSoftA) (h₄ : RowSoftB) :
    RelRows rowR := fun d h4 h5 =>
  { form := fun x y _ _ => by
      change rowV₀a d x y + rowV₀b d x y + (rowV₀a d y x + rowV₀b d y x) = _
      rw [rowV₀_add, rowV₀_add]
    mass := fun x y hx hy => by
      have a := h₁ d h4 h5 x y hx hy
      have b := h₂ d h4 h5 x y hx hy
      simp only [ctV1Two]
      linear_combination a + b
    soft := fun x y hx hy => by
      have a := h₃ d h4 h5 x y hx hy
      have b := h₄ d h4 h5 x y hx hy
      simp only [lowJD]
      linear_combination a + b }

/-! ### The letters in rows -/

/-- The mass function in the notation of the counterterm density. -/
theorem cx_m1Fix {d x : ℝ} (hd : 0 < d) (hx : 0 < x) : cx m1Fix d x = 2 * ctS₁ d x := by
  rw [ctS₁_eq hd hx, cx, Complex.ofReal_re]
  push_cast
  ring

variable {d : ℝ} {a : Fin 3 → ℝ}

/-- **The letters `A` and `D` of f3b** in rows. -/
theorem F3b.rows (h4 : 4 < d) (h5 : d < 5) (ha : ∀ i, 0 < a i) :
    lsum [.two (fun d => 256 * (d - 1) / d) (cx expSh) (massC mom F3b.AN),
      .two (fun d => 16 * (d - 2) * (d - 1)) (cx m1Fix) (massC mom F3b.AosG0),
      .two (fun d => -256 * (d - 1) ^ 2 / d) (cx expSh) (massC mom F3b.AfwG0),
      .two (fun d => -128 * (d - 2) * (d - 1)) (cx fFix) (massC mom F3b.DG0)] d a =
      lsum (rowR.rowB (cx fFix)) d a := by
  have h := F3b.row_sharp h4 h5 ha
  have m := cx_m1Fix (d := d) (by linarith) (ha 0)
  simp only [lsum, LVal.val, RowVals.rowB, rowR, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, m] at h ⊢
  linear_combination h

/-- **The letters `A` and `D` of f3g** in rows. -/
theorem F3g.rows (h4 : 4 < d) (h5 : d < 5) (ha : ∀ i, 0 < a i) :
    lsum [.two (fun d => 256 * (d - 1) / d) (cx expSh) (massC mom F3g.AN),
      .two (fun d => 16 * (d - 2) * (d - 1)) (cx m1Fix) (massC mom F3g.AosG0),
      .two (fun d => -256 * (d - 1) ^ 2 / d) (cx expSh) (massC mom F3g.AfwG0),
      .two (fun d => -128 * (d - 2) * (d - 1)) (cx fFix) (massC mom F3g.DG0)] d a =
      lsum (rowR.rowG (cx fFix)) d a := by
  have h := F3g.row_sharp h4 h5 ha
  have m := cx_m1Fix (d := d) (by linarith) (ha 0)
  simp only [lsum, LVal.val, RowVals.rowG, rowR, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, m] at h ⊢
  linear_combination h

/-- **The letters `A` and `D` of f3j** in rows. -/
theorem F3j.rows (h4 : 4 < d) (h5 : d < 5) (ha : ∀ i, 0 < a i) :
    lsum [.two (fun _ => 1) (cx m1Fix) (massC [(1, 0), (1, 1)] LetA.jMN),
      .two (fun d => 16 * (d - 1) * (d - 2) ^ 2 / d) (cx expSh) F3j.a2bBare,
      .two (fun d => -512 * (d - 1) * (d - 2)) (cx fFix) F3j.scalC] d a =
      lsum (rowR.rowJ (cx fFix)) d a := by
  have h := F3j.row_sharp h4 h5 ha
  have m := cx_m1Fix (d := d) (by linarith) (ha 0)
  simp only [lsum, LVal.val, RowVals.rowJ, rowR, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, m] at h ⊢
  linear_combination h

/-- **The terms `1` to `4` of f3h** in rows. -/
theorem F3h.rows (h4 : 4 < d) (ha : ∀ i, 0 < a i) :
    lsum (F3h.val1 ++
      [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))] ++
      F3h.val1 ++
      [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))])
      d a = lsum (rowR.rowH (cx fFix)) d a := by
  have h := F3h.row_sharp₂ (d := d) ha
  have m := cx_m1Fix (d := d) (by linarith) (ha 0)
  simp only [lsum, LVal.val, RowVals.rowH, rowR, F3h.val1, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m] at h ⊢
  linear_combination h

end QED.ChainProof.SetECrossMaj
