/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterForm
public import QED.ThreeLoopE.SetEThmRA2a
public import QED.ThreeLoopE.SetEThmRA2b
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The subtraction letters of `a₂`

The terms with one-loop blocks of the data of `a₂`: `1`, `2` of f2a and `1` to `6` of f2b,
    each integrated
over the electrons at positive photon parameters, in the one-loop functions of `OneBlock`. Generated
by `plans/m3/low2/gen2.py`; the kernel checks the splits and the reductions.
-/

@[expose] public section

open MeasureTheory QED.DimReg.DilVal
open QED.ThreeLoopE J2aFix OneFix Engine OneBlock OneLetter

namespace QED.ChainProof.SetECrossMaj.LetA2

/-- Evaluates the certified reduction of a numerator. -/
local macro "letter_val" : tactic => `(tactic|
  (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, CPoly.eval, Mono.eval, cst, massVals]
   try field_simp
   try ring1))

/-- A numerator of a block. -/
def n0 : CPoly :=
  [([0, 0, 1, 2], -64), ([0, 0, 2, 3], -64), ([1, 0, 1, 2], 32), ([1, 0, 2, 3], 96), ([2, 0, 1,
  2], 96), ([2, 0, 2, 3], 64), ([3, 0, 1, 2], -32), ([3, 0, 2, 3], -128), ([4, 0, 1, 2], -32),
  ([5, 0, 2, 3], 32)]

/-- A numerator of a block. -/
def n1 : CPoly :=
  [([0, 0, 1, 1, 1], 1)]

/-- A numerator of a block. -/
def n2 : CPoly :=
  [([0, 0, 1, 1, 1], 64), ([1, 0, 1, 1, 1], -32), ([2, 0, 1, 1, 1], -96), ([3, 0, 1, 1, 1], 32),
  ([4, 0, 1, 1, 1], 32)]

/-- A numerator of a block. -/
def n3 : CPoly :=
  [([0, 0, 1, 2], -1), ([0, 0, 2, 3], -1), ([1, 0, 2, 3], 1)]

/-- A numerator of a block. -/
def n4 : CPoly :=
  [([0, 0, 2, 4], -96), ([1, 0, 1, 2], 48), ([1, 0, 2, 3], -16), ([1, 0, 2, 4], 32), ([1, 0, 3,
  5], 16), ([2, 0, 2, 3], -16)]

/-- A numerator of a block. -/
def n5 : CPoly :=
  [([0, 0, 1, 1], -1), ([0, 0, 1, 2], -2), ([0, 0, 2, 2], 1), ([0, 0, 2, 3], 3), ([0, 0, 3, 4],
  -1), ([1, 0, 2, 3], -2), ([1, 0, 3, 4], 1), ([2, 0, 2, 2], -1)]

/-- A numerator of a block. -/
def n6 : CPoly :=
  [([0, 0, 1, 2], -48), ([0, 0, 1, 3], -32), ([0, 0, 2, 3], 48), ([0, 0, 2, 4], 112), ([0, 0, 3,
  5], -48), ([1, 0, 1, 2], 48), ([1, 0, 1, 3], 32), ([1, 0, 2, 3], -16), ([1, 0, 2, 4], -144),
  ([1, 0, 3, 5], 64), ([2, 0, 2, 3], -48), ([2, 0, 2, 4], 32), ([2, 0, 3, 5], -16), ([3, 0, 2, 3],
  16)]

/-- A numerator of a block. -/
def n7 : CPoly :=
  [([0, 0, 0, 1], -2), ([0, 0, 0, 2], 1), ([1, 0, 0, 2], 1)]

/-- A numerator of a block. -/
def n8 : CPoly :=
  [([0, 0, 1, 2], 16), ([0, 0, 2, 3], 16), ([0, 0, 2, 4], -32), ([0, 0, 3, 4], -32), ([0, 0, 3,
  5], -16), ([0, 0, 4, 6], 16), ([1, 0, 1, 2], -16), ([1, 0, 2, 3], -64), ([1, 0, 2, 4], 32), ([1,
  0, 3, 4], 48), ([1, 0, 3, 5], 48), ([1, 0, 4, 6], -32), ([2, 0, 2, 3], 48), ([2, 0, 3, 5], -32),
  ([2, 0, 4, 6], 16), ([3, 0, 3, 4], -16)]

/-- A numerator of a block. -/
def n9 : CPoly :=
  [([0, 0, 0, 1], 3), ([0, 0, 0, 2], -2), ([1, 0, 0, 1], 1), ([1, 0, 0, 2], -2)]

/-- A numerator of a block. -/
def n10 : CPoly :=
  [([0, 0, 1, 3], 32), ([0, 0, 2, 4], -16), ([1, 0, 1, 2], 16)]

/-- A numerator of a block. -/
def n11 : CPoly :=
  [([0, 0, 1, 1], 2), ([0, 0, 1, 2], 2), ([0, 0, 2, 2], -1), ([0, 0, 3, 4], 1), ([1, 0, 1, 1],
  -2), ([1, 0, 3, 4], -1), ([2, 0, 2, 2], 1)]

/-- A numerator of a block. -/
def n12 : CPoly :=
  [([0, 0, 1, 3], -32), ([0, 0, 2, 4], 16), ([1, 0, 1, 2], -16), ([1, 0, 1, 3], 32), ([1, 0, 2,
  4], -16), ([2, 0, 1, 2], 16)]

/-- A numerator of a block. -/
def n13 : CPoly :=
  [([0, 0, 0, 1], 2), ([0, 0, 0, 2], -1), ([1, 0, 0, 2], -1)]

/-- A numerator of a block. -/
def n14 : CPoly :=
  [([0, 0, 1, 2], -32), ([0, 0, 2, 3], -32), ([1, 0, 2, 3], 32)]

/-- A numerator of a block. -/
def n15 : CPoly :=
  [([0, 0, 1, 1], 1), ([0, 0, 1, 2], 2), ([0, 0, 2, 3], -1), ([1, 0, 1, 1], -2), ([1, 0, 2, 3],
  1), ([2, 0, 1, 1], 1)]

/-- The data with the power of one line lowered. -/
def a2bD : ThmR.Data := { ThmR.A2b.data with nu := [1, 1, 2, 2] }

/-- The term `5` without its factor `1 / α 2`. -/
def a2b5X : ThmR.Term := { ThmR.A2b.data.tm 5 with
  num := (ThmR.A2b.data.tm 5).num.map fun m => (m.1, m.2.filter fun p => p.1 != 6) }

/-- A numerator of a block. -/
def n16 : CPoly :=
  [([0, 0, 1, 2], -32), ([0, 0, 2, 3], -32), ([1, 0, 1, 2], 64), ([1, 0, 2, 3], 96), ([2, 0, 1,
  2], -32), ([2, 0, 2, 3], -96), ([3, 0, 2, 3], 32)]

/-- A numerator of a block. -/
def n17 : CPoly :=
  [([0, 0, 0, 1], -1)]

/-- The term `6` without its factor `1 / α 2`. -/
def a2b6X : ThmR.Term := { ThmR.A2b.data.tm 6 with
  num := (ThmR.A2b.data.tm 6).num.map fun m => (m.1, m.2.filter fun p => p.1 != 6) }

private theorem n0_red : combOk (massTab 1) massBasis₁
    [[], [], [], [], [([], -16), ([1], 8), ([2], 24), ([3], -8), ([4], -8)]]
    n0 [([], 1)]
    []
    [] = true := by decide +kernel

private theorem n0_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n0 =
    -1 * (d + 2) * (d + 4) * (d - 2) ^ 2 / 2 * fFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [mass_one h4 hb n0_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n1_red : combOk (sharpTab 2) [shP₂]
    [[([], 1)]]
    n1 [([1], -2), ([2], -1), ([3], 2), ([4], 1)]
    [(0, [([1, 0, 1, 0, 1], 1), ([3, 0, 1, 0, 1], -1)]), (1, [([1, 0, 1], 1), ([2, 0, 1], -1)])]
    [] = true := by decide +kernel

private theorem n1_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal false 2 d b n1 =
    16 / ((d - 2) * d * (d + 2) * (d + 4)) * shFix d b := by
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have k1 : d - 2 ≠ 0 := (by linarith : (0 : ℝ) < d - 2).ne'
  have k2 : d + 2 ≠ 0 := (by linarith : (0 : ℝ) < d + 2).ne'
  have k3 : d + 4 ≠ 0 := (by linarith : (0 : ℝ) < d + 4).ne'
  have hK : CPoly.eval [([1], -2), ([2], -1), ([3], 2), ([4], 1)] (cst d b) =
      (1 / 16 : ℝ) * (d - 2) * (d) * (d + 2) * (d + 4) := by letter_val
  rw [sharp_two h4 hb n1_red (by rw [hK]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) k1) k0) k2) k3)), hK]
  letter_val

private theorem a2a1_check : OneLetter.check ThmR.A2a.data (ThmR.A2a.data.tm 1) 2 3
    [⟨0, [2], true⟩, ⟨1, [3, 4], false⟩] [[0], []]
    [(5, [([0, 0, 0, 0, 0, 0, 0, 1], 1)]), (6, [([0, 0, 0, 1, 0, 0, 1], 1)])]
    [[n0, n1]] [1] = true := by decide +kernel

/-- **The term `1` of `A2a.data`** integrated over the electrons. -/
theorem a2a1_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.A2a.data.letter (ThmR.A2a.data.tm 1) d (Fin.append
        a y)) (orth _) ∧
      ∫ y in orth (Fin 3), ThmR.A2a.data.letter (ThmR.A2a.data.tm 1) d (Fin.append a y) =
        ((-8 * (d - 2) / d * (fFix d (a 0) * expSh d (a 1)) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2a1_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(a 1 + (0))) *
    (oneVal true 1 d (a 0) n0 * (oneVal false 2 d (a 1) n1 * 1) + (0)) = _
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have k1 : d - 2 ≠ 0 := (by linarith : (0 : ℝ) < d - 2).ne'
  have k2 : d + 2 ≠ 0 := (by linarith : (0 : ℝ) < d + 2).ne'
  have k3 : d + 4 ≠ 0 := (by linarith : (0 : ℝ) < d + 4).ne'
  rw [n0_val h4 h5 (ha 0), n1_val h4 h5 (ha 1)]
  simp only [expSh, add_zero]
  field_simp
  ring

private theorem n2_red : combOk (sharpTab 2) [shP₂]
    [[([], -32), ([1], 32)]]
    n2 [([1], 1)]
    [(0, [([1, 0, 1, 0, 1], -32), ([2, 0, 1, 0, 1], 32), ([3, 0, 1, 0, 1], 32), ([4, 0, 1, 0, 1],
    -32)]), (1, [([1, 0, 1], -32), ([2, 0, 1], 64), ([3, 0, 1], -32)])]
    [] = true := by decide +kernel

private theorem n2_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal false 2 d b n2 =
    32 * (d - 2) / d * shFix d b := by
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have hK : CPoly.eval [([1], 1)] (cst d b) =
      (1 / 2 : ℝ) * (d) := by letter_val
  rw [sharp_two h4 hb n2_red (by rw [hK]; exact (mul_ne_zero (by norm_num) k0)), hK]
  letter_val

private theorem n3_red : combOk (massTab 1) massBasis₁
    [[], [], [], [], [([], -1)]]
    n3 [([], 4)]
    []
    [] = true := by decide +kernel

private theorem n3_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n3 =
    -1 / 4 * fFix d b := by
  have hK : CPoly.eval [([], 4)] (cst d b) =
      (4 : ℝ) := by letter_val
  rw [mass_one h4 hb n3_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem a2a2_check : OneLetter.check ThmR.A2a.data (ThmR.A2a.data.tm 2) 2 3
    [⟨0, [2, 3], false⟩, ⟨1, [4], true⟩] [[1], []]
    [(7, [([0, 0, 0, 0, 0, 0, 1], 1)]), (8, [([0, 0, 0, 0, 0, 1, 0, 1], 1)])]
    [[n2, n3]] [0] = true := by decide +kernel

/-- **The term `2` of `A2a.data`** integrated over the electrons. -/
theorem a2a2_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.A2a.data.letter (ThmR.A2a.data.tm 2) d (Fin.append
        a y)) (orth _) ∧
      ∫ y in orth (Fin 3), ThmR.A2a.data.letter (ThmR.A2a.data.tm 2) d (Fin.append a y) =
        ((-8 * (d - 2) / d * (expSh d (a 0) * fFix d (a 1)) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2a2_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(a 0 + (0))) *
    (oneVal false 2 d (a 0) n2 * (oneVal true 1 d (a 1) n3 * 1) + (0)) = _
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  rw [n2_val h4 h5 (ha 0), n3_val h4 h5 (ha 1)]
  simp only [expSh, add_zero]
  field_simp
  ring

private theorem n4_red : combOk (massTab 1) massBasis₁
    [[], [], [], [], [], [([], -96), ([1], 64)]]
    n4 [([], 1)]
    [(0, [([1, 0, 1, 2], 16)])]
    [] = true := by decide +kernel

private theorem n4_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n4 =
    32 * (d - 3) * fmFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [mass_one h4 hb n4_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n5_red : combOk (massTab 1) massBasis₁
    [[], [], [([], -1)]]
    n5 [([], 2)]
    [(0, [([], 2), ([0, 0, 1, 1], -2), ([1, 0, 1, 1], 2)])]
    [] = true := by decide +kernel

private theorem n5_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n5 =
    -1 / 4 * m1Fix d b := by
  have hK : CPoly.eval [([], 2)] (cst d b) =
      (2 : ℝ) := by letter_val
  rw [mass_one h4 hb n5_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem a2b1_check : OneLetter.check ThmR.A2b.data (ThmR.A2b.data.tm 1) 2 2
    [⟨0, [2], true⟩, ⟨1, [3], true⟩] [[0], [1]]
    [(2, [([0, 0, 0, 0, 1, 0, 1], 1)]), (3, [([0, 0, 0, 0, 0, 0, 1], 1)]), (4, [([0, 0, 0, 1, 0,
    1], 1)]), (5, [([0, 0, 0, 0, 0, 1], 1)])]
    [[n4, n5]] [] = true := by decide +kernel

/-- **The term `1` of `A2b.data`** integrated over the electrons. -/
theorem a2b1_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => ThmR.A2b.data.letter (ThmR.A2b.data.tm 1) d (Fin.append
        a y)) (orth _) ∧
      ∫ y in orth (Fin 2), ThmR.A2b.data.letter (ThmR.A2b.data.tm 1) d (Fin.append a y) =
        ((-8 * (d - 3) * (fmFix d (a 0) * m1Fix d (a 1)) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2b1_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(0)) *
    (oneVal true 1 d (a 0) n4 * (oneVal true 1 d (a 1) n5 * 1) + (0)) = _
  rw [n4_val h4 h5 (ha 0), n5_val h4 h5 (ha 1)]
  simp only [neg_zero, Real.exp_zero]
  field_simp
  ring

private theorem n6_red : combOk (massTab 1) massBasis₁
    [[([1], -96), ([2], 160), ([3], -64)], [], [([], 48), ([1], -160), ([2], 192), ([3], -96),
    ([4], 16)], [([], -48), ([1], 160), ([2], -144), ([3], 32)], [([], 48), ([1], -136), ([2],
    112), ([3], -24)]]
    n6 [([], 6), ([1], -11), ([2], 2)]
    [(0, [([0, 0, 0, 1], 96), ([0, 0, 1, 2], -288), ([1], -96), ([1, 0, 0, 1], -272), ([1, 0, 1,
    2], 912), ([2], 224), ([2, 0, 0, 1], 208), ([2, 0, 1, 2], -896), ([3], -160), ([3, 0, 0, 1],
    -32), ([3, 0, 1, 2], 304), ([4], 32), ([4, 0, 1, 2], -32)])]
    [] = true := by decide +kernel

private theorem n6_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n6 =
    -16 * (d - 3) * (d - 2) * d / (d ^ 2 - 11 * d + 12) * eikFix d b + (d - 6) * (d - 2) ^ 3 / (d
    ^ 2 - 11 * d + 12) * m1Fix d b + 8 * (d - 6) * (d - 2) * (d - 1) / (d ^ 2 - 11 * d + 12) *
    zFix d b + -2 * (d - 6) * (d - 2) * (3 * d - 4) / (d ^ 2 - 11 * d + 12) * fFix d b := by
  have k0 : d ^ 2 - 11 * d + 12 ≠ 0 := (by nlinarith : d ^ 2 - 11 * d + 12 < 0).ne
  have j0 : d * (d - 11) + 12 ≠ 0 := by
    intro h; apply k0; rw [← h]; ring
  have hK : CPoly.eval [([], 6), ([1], -11), ([2], 2)] (cst d b) =
      (1 / 2 : ℝ) * (d ^ 2 - 11 * d + 12) := by letter_val
  rw [mass_one h4 hb n6_red (by rw [hK]; exact (mul_ne_zero (by norm_num) k0)), hK]
  letter_val

private theorem n7_red : combOk (sharpTab 1) [shP₁]
    [[]]
    n7 [([], 1)]
    [(0, [([0, 0, 0, 1], -1)])]
    [] = true := by decide +kernel

private theorem n7_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal false 1 d b n7 =
    0 := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [sharp_one h4 hb n7_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n8_red : combOk (massTab 1) massBasis₁
    [[], [], [], [], [([], -8), ([1], 8)]]
    n8 [([], 1)]
    [(0, [([0, 0, 1, 2], 16), ([0, 0, 2, 3], 16), ([1, 0, 1, 2], -16), ([1, 0, 2, 3], -32), ([2,
    0, 2, 3], 16)])]
    [] = true := by decide +kernel

private theorem n8_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n8 =
    4 * (d - 2) * fFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [mass_one h4 hb n8_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n9_red : combOk (sharpTab 1) [shP₁]
    [[([], 1)]]
    n9 [([1], 1)]
    [(0, [([], 1), ([1], -1), ([1, 0, 0, 1], 2)])]
    [] = true := by decide +kernel

private theorem n9_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal false 1 d b n9 =
    2 / d * shFix d b := by
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have hK : CPoly.eval [([1], 1)] (cst d b) =
      (1 / 2 : ℝ) * (d) := by letter_val
  rw [sharp_one h4 hb n9_red (by rw [hK]; exact (mul_ne_zero (by norm_num) k0)), hK]
  letter_val

private theorem a2b2_check : OneLetter.check ThmR.A2b.data (ThmR.A2b.data.tm 2) 2 2
    [⟨0, [2], true⟩, ⟨1, [3], false⟩] [[0], []]
    [(2, [([0, 0, 0, 0, 1, 0, 1], 1)]), (3, [([0, 0, 0, 0, 0, 0, 1], 1)]), (4, [([0, 0, 0, 1, 0,
    1], 1)]), (5, [([0, 0, 0, 0, 0, 1], 1)])]
    [[n6, n7], [n8, n9]] [1] = true := by decide +kernel

/-- **The term `2` of `A2b.data`** integrated over the electrons. -/
theorem a2b2_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => ThmR.A2b.data.letter (ThmR.A2b.data.tm 2) d (Fin.append
        a y)) (orth _) ∧
      ∫ y in orth (Fin 2), ThmR.A2b.data.letter (ThmR.A2b.data.tm 2) d (Fin.append a y) =
        ((8 * (d - 2) / d * (fFix d (a 0) * expSh d (a 1)) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2b2_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(a 1 + (0))) *
    (oneVal true 1 d (a 0) n6 * (oneVal false 1 d (a 1) n7 * 1) + (oneVal true 1 d (a 0) n8 *
    (oneVal false 1 d (a 1) n9 * 1) + (0))) = _
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have k1 : d ^ 2 - 11 * d + 12 ≠ 0 := (by nlinarith : d ^ 2 - 11 * d + 12 < 0).ne
  have j1 : d * (d - 11) + 12 ≠ 0 := by
    intro h; apply k1; rw [← h]; ring
  rw [n6_val h4 h5 (ha 0), n7_val h4 h5 (ha 1), n8_val h4 h5 (ha 0), n9_val h4 h5 (ha 1)]
  simp only [expSh, add_zero]
  field_simp
  ring

private theorem n10_red : combOk (massTab 1) massBasis₁
    [[([], 32)]]
    n10 [([], 1)]
    [(0, [([0, 0, 0, 1], -16)])]
    [] = true := by decide +kernel

private theorem n10_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n10 =
    32 * eikFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [mass_one h4 hb n10_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n11_red : combOk (massTab 1) massBasis₁
    [[], [], [], [], [([], 1)]]
    n11 [([], 2)]
    [(0, [([0, 0, 1, 1], 2), ([1, 0, 1, 1], -2)])]
    [] = true := by decide +kernel

private theorem n11_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n11 =
    1 / 2 * fFix d b := by
  have hK : CPoly.eval [([], 2)] (cst d b) =
      (2 : ℝ) := by letter_val
  rw [mass_one h4 hb n11_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem a2b3_check : OneLetter.check ThmR.A2b.data (ThmR.A2b.data.tm 3) 2 2
    [⟨0, [2], true⟩, ⟨1, [3], true⟩] [[0], [1]]
    [(2, [([0, 0, 0, 0, 1, 0, 1], 1)]), (3, [([0, 0, 0, 0, 0, 0, 1], 1)]), (4, [([0, 0, 0, 1, 0,
    1], 1)]), (5, [([0, 0, 0, 0, 0, 1], 1)])]
    [[n10, n11]] [] = true := by decide +kernel

/-- **The term `3` of `A2b.data`** integrated over the electrons. -/
theorem a2b3_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => ThmR.A2b.data.letter (ThmR.A2b.data.tm 3) d (Fin.append
        a y)) (orth _) ∧
      ∫ y in orth (Fin 2), ThmR.A2b.data.letter (ThmR.A2b.data.tm 3) d (Fin.append a y) =
        ((16 * (eikFix d (a 0) * fFix d (a 1)) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2b3_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(0)) *
    (oneVal true 1 d (a 0) n10 * (oneVal true 1 d (a 1) n11 * 1) + (0)) = _
  rw [n10_val h4 h5 (ha 0), n11_val h4 h5 (ha 1)]
  simp only [neg_zero, Real.exp_zero]
  field_simp
  ring

private theorem n12_red : combOk (massTab 1) massBasis₁
    [[([], -32), ([1], 32)]]
    n12 [([], 1)]
    [(0, [([0, 0, 0, 1], 16), ([1, 0, 0, 1], -16)])]
    [] = true := by decide +kernel

private theorem n12_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n12 =
    16 * (d - 2) * eikFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [mass_one h4 hb n12_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n13_red : combOk (sharpTab 1) [shP₁]
    [[]]
    n13 [([], 1)]
    [(0, [([0, 0, 0, 1], 1)])]
    [] = true := by decide +kernel

private theorem n13_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal false 1 d b n13 =
    0 := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [sharp_one h4 hb n13_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem a2b4_check : OneLetter.check ThmR.A2b.data (ThmR.A2b.data.tm 4) 2 2
    [⟨0, [2], true⟩, ⟨1, [3], false⟩] [[0], []]
    [(2, [([0, 0, 0, 0, 1, 0, 1], 1)]), (3, [([0, 0, 0, 0, 0, 0, 1], 1)]), (4, [([0, 0, 0, 1, 0,
    1], 1)]), (5, [([0, 0, 0, 0, 0, 1], 1)])]
    [[n12, n13]] [1] = true := by decide +kernel

/-- **The term `4` of `A2b.data`** integrated over the electrons. -/
theorem a2b4_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => ThmR.A2b.data.letter (ThmR.A2b.data.tm 4) d (Fin.append
        a y)) (orth _) ∧
      ∫ y in orth (Fin 2), ThmR.A2b.data.letter (ThmR.A2b.data.tm 4) d (Fin.append a y) =
        ((0 : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2b4_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(a 1 + (0))) *
    (oneVal true 1 d (a 0) n12 * (oneVal false 1 d (a 1) n13 * 1) + (0)) = _
  rw [n12_val h4 h5 (ha 0), n13_val h4 h5 (ha 1)]
  simp only [add_zero]
  field_simp
  ring

private theorem n14_red : combOk (massTab 1) massBasis₁
    [[], [], [], [], [([], -8)]]
    n14 [([], 1)]
    []
    [] = true := by decide +kernel

private theorem n14_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n14 =
    -8 * fFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [mass_one h4 hb n14_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n15_red : combOk (massTab 1) massBasis₁
    [[([], 4)], [], [], [([], -1)]]
    n15 [([], 2)]
    [(0, [([], 2), ([1], -2)])]
    [] = true := by decide +kernel

private theorem n15_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n15 =
    2 * eikFix d b + -1 / 2 * zFix d b := by
  have hK : CPoly.eval [([], 2)] (cst d b) =
      (2 : ℝ) := by letter_val
  rw [mass_one h4 hb n15_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem a2b5_check : OneLetter.check a2bD a2b5X 2 2
    [⟨0, [2], true⟩, ⟨1, [3], true⟩] [[0], [1]]
    [(2, [([0, 0, 0, 0, 1, 0, 1], 1)]), (3, [([0, 0, 0, 0, 0, 0, 1], 1)]), (4, [([0, 0, 0, 1, 0,
    1], 1)])]
    [[n14, n15]] [] = true := by decide +kernel

/-- **The term `5` of `A2b.data`** integrated over the electrons. -/
theorem a2b5_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => a2bD.letter a2b5X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 2), a2bD.letter a2b5X d (Fin.append a y) =
        ((-16 * (fFix d (a 0) * eikFix d (a 1)) + 4 * (fFix d (a 0) * zFix d (a 1)) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2b5_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(0)) *
    (oneVal true 1 d (a 0) n14 * (oneVal true 1 d (a 1) n15 * 1) + (0)) = _
  rw [n14_val h4 h5 (ha 0), n15_val h4 h5 (ha 1)]
  simp only [neg_zero, Real.exp_zero]
  field_simp
  ring

private theorem n16_red : combOk (massTab 1) massBasis₁
    [[], [], [], [], [([], -8), ([1], 16), ([2], -8)]]
    n16 [([], 1)]
    []
    [] = true := by decide +kernel

private theorem n16_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal true 1 d b n16 =
    -2 * (d - 2) ^ 2 * fFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) =
      (1 : ℝ) := by letter_val
  rw [mass_one h4 hb n16_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

private theorem n17_red : combOk (sharpTab 1) [shP₁]
    [[([], -1)]]
    n17 [([1], -1), ([2], 1)]
    [(0, [([], -1), ([1], 1)])]
    [] = true := by decide +kernel

private theorem n17_val {d b : ℝ} (h4 : 4 < d) (_ : d < 5) (hb : 0 < b) : oneVal false 1 d b n17 =
    -4 / ((d - 2) * d) * shFix d b := by
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have k1 : d - 2 ≠ 0 := (by linarith : (0 : ℝ) < d - 2).ne'
  have hK : CPoly.eval [([1], -1), ([2], 1)] (cst d b) =
      (1 / 4 : ℝ) * (d - 2) * (d) := by letter_val
  rw [sharp_one h4 hb n17_red (by rw [hK]; exact (mul_ne_zero (mul_ne_zero (by norm_num) k1)
      k0)), hK]
  letter_val

private theorem a2b6_check : OneLetter.check a2bD a2b6X 2 2
    [⟨0, [2], true⟩, ⟨1, [3], false⟩] [[0], []]
    [(3, [([0, 0, 0, 0, 0, 0, 1], 1)]), (4, [([0, 0, 0, 1, 0, 1], 1)])]
    [[n16, n17]] [1] = true := by decide +kernel

/-- **The term `6` of `A2b.data`** integrated over the electrons. -/
theorem a2b6_val {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 2 → ℝ => a2bD.letter a2b6X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin 2), a2bD.letter a2b6X d (Fin.append a y) =
        ((8 * (d - 2) / d * (fFix d (a 0) * expSh d (a 1)) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := letter_one a2b6_check h4 ha
  refine ⟨i, e.trans (congrArg _ ?_)⟩
  change Real.exp (-(a 1 + (0))) *
    (oneVal true 1 d (a 0) n16 * (oneVal false 1 d (a 1) n17 * 1) + (0)) = _
  have k0 : d ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have k1 : d - 2 ≠ 0 := (by linarith : (0 : ℝ) < d - 2).ne'
  rw [n16_val h4 h5 (ha 0), n17_val h4 h5 (ha 1)]
  simp only [expSh, add_zero]
  field_simp
  ring

end QED.ChainProof.SetECrossMaj.LetA2
