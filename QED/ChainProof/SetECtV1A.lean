/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtV1NA
import QED.ChainProof.SetECtV1AChk
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The f2a part of the counterterm function `V₁` as a value of the massive block

`ctTwoA_V1`: the lines are `(1, 0)`, `(1, 1)`, `(0, 1)` with the powers `3, 3, 3`. The numerator
`v1aN` contains the powers of the electron parameters. The integral converges for every numerator
and every nonnegative dimension (`massTwoBlock`).
-/

@[expose] public section

open MeasureTheory QED.DimReg.DilVal QED.Algebra.IBPCert
open QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum
open QED.ThreeLoopE.SetECert QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

private theorem okV1a : (v1aT.all fun t => t.2.all fun p => Nat.blt p.1 5) = true := by
  decide +kernel

/-! ### The integrand -/

private theorem intV1a (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : Fin 3 → ℝ}
    (hw : w ∈ orth (Fin 3)) : ((4 : ℤ) : ℂ) * ctInt ctLine2a ctExt2a [1, 1, 0, 3, 3, 3]
      (ctPad2 (f2aV1pTarget ++ ctF2aV1pRem)) d (Fin.append ![a, b, 1] w) =
      (v1aN.eval (fun j => mtAtom [(1, 0), (1, 1), (0, 1)] a b (d / 2) j w) *
        massTwoW [(1, 0), (1, 1), (0, 1)] a b (d / 2) w : ℝ) := by
  have e : (Fin.append ![a, b, 1] w : Fin (3 + 3) → ℝ) = ![a, b, 1, w 0, w 1, w 2] := by
    funext i; fin_cases i <;> rfl
  have h0 : loop00 (vtxU [(1, 0), (1, 1), (0, 1)]) a w = a + (w 0 + w 1) := by
    change a + ∑ i : Fin 3, _ = _
    simp [Fin.sum_univ_three, vtxU]
  have h1 : loop01 (vtxU [(1, 0), (1, 1), (0, 1)]) (vtxV [(1, 0), (1, 1), (0, 1)]) w = w 1 := by
    change ∑ i : Fin 3, _ = _
    simp [Fin.sum_univ_three, vtxU, vtxV]
  have h2 : loop11 (vtxV [(1, 0), (1, 1), (0, 1)]) b w = b + (w 1 + w 2) := by
    change b + ∑ i : Fin 3, _ = _
    simp [Fin.sum_univ_three, vtxV]
  have h3 : ∑ i, w i * vtxU [(1, 0), (1, 1), (0, 1)] i = w 0 + w 1 := by
    simp [Fin.sum_univ_three, vtxU]
  have h4 : ∑ i, w i * vtxV [(1, 0), (1, 1), (0, 1)] i = w 1 + w 2 := by
    simp [Fin.sum_univ_three, vtxV]
  rw [e]
  refine ctInt_mass_of (q := [(1, 0), (1, 1), (0, 1)]) (x := w)
    (fun h9 hz => nChkT_sound chkV1a h9 hz) okV1a (fun i => by fin_cases i <;> rfl) rfl
    (loopU_pos ha hb (mem_orth.1 hw)) ?_ ?_ ?_
  · rw [h0, h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gMat, ctLine2a, extT, Fin.sum_univ_succ]
  · refine Eq.trans ?_ (congrArg₂ (fun p r : ℝ => ![p, r, 0]) h3 h4).symm
    ext i
    fin_cases i <;> simp [gVec, ctLine2a, ctExt2a, extT, Fin.sum_univ_succ]
  · have h5 : (Mono.eval [2, 2, 2] fun j =>
        mtAtom [(1, 0), (1, 1), (0, 1)] a b (d / 2) j w) = w 0 ^ 2 * (w 1 ^ 2 * w 2 ^ 2) := by
      simp [Mono.eval_cons, Mono.eval_nil, mtAtom]
    rw [h5]
    simp [Fin.prod_univ_succ]

/-! ### The value -/

/-- **The f2a part of `V₁`.** The factor is `1 / (4 Γ(3) ^ 3)`. -/
theorem ctTwoA_V1 (d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem) d x y =
      1 / 32 * massC [(1, 0), (1, 1), (0, 1)] v1aN d x y := by
  have h : ctFac [3, 3, 3] = 1 / 8 := by
    simp [ctFac]
    norm_num
  have h1 : 4 * eInt (q := 3) (ctInt ctLine2a ctExt2a [1, 1, 0, 3, 3, 3]
      (ctPad2 (f2aV1pTarget ++ ctF2aV1pRem)) d) ![x, y, 1] =
        massC [(1, 0), (1, 1), (0, 1)] v1aN d x y := by
    rw [eInt, ← integral_const_mul]
    exact (setIntegral_congr_fun measurableSet_orth fun w hw => by
      have e := intV1a d hx hy hw
      rw [Int.cast_ofNat] at e
      exact e).trans integral_ofReal
  rw [ctTwoA, h, ← h1]
  ring

end QED.ChainProof.SetECrossMaj
