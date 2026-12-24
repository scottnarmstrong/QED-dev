/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtMass
public import QED.ChainProof.SetECtV1Num
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The f2b part of the counterterm function `V₁` as a value of the massive block

`ctTwoB_V1`: the lines are `(1, 0)`, `(1, 1)` with the powers `4`, `3`. The numerator `v1bN` contains
the powers of the electron parameters. The integral converges for every numerator and every
nonnegative dimension (`massTwoBlock`).
-/

@[expose] public section

open MeasureTheory QED.DimReg.DilVal QED.Algebra.IBPCert
open QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum
open QED.ThreeLoopE.SetECert QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- The numerator of `V₁`, f2b, with the electron powers. -/
def v1bN : CPoly := gPoly [3, 2] v1bT

/-! ### The kernel checks -/

private theorem chkV1b : nChk ctLine2b ctExt2b sgT [1, 1, 0, 4, 3, 0, 0, 0, 0]
    (ctPad2 (f2bV1pTarget ++ ctF2bV1pRem)) F2aBare.blk F2aBare.atm 1 v1bT = true := by
  decide +kernel

/-- **Control**: with one changed coefficient the check fails. -/
private theorem controlV1b : nChk ctLine2b ctExt2b sgT [1, 1, 0, 4, 3, 0, 0, 0, 0]
    (ctPad2 (f2bV1pTarget ++ ctF2bV1pRem)) F2aBare.blk F2aBare.atm 1 (([1], []) :: v1bT) =
      false := by
  decide +kernel

private theorem okV1b : (v1bT.all fun t => t.2.all fun p => Nat.blt p.1 5) = true := by
  decide +kernel

/-! ### The integrands -/

private theorem intV1b (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : Fin 2 → ℝ}
    (hw : w ∈ orth (Fin 2)) : ((1 : ℤ) : ℂ) * ctInt ctLine2b ctExt2b [1, 1, 0, 4, 3]
      (ctPad2 (f2bV1pTarget ++ ctF2bV1pRem)) d (Fin.append ![a, b, 1] w) =
      (v1bN.eval (fun j => mtAtom [(1, 0), (1, 1)] a b (d / 2) j w) *
        massTwoW [(1, 0), (1, 1)] a b (d / 2) w : ℝ) := by
  have e : (Fin.append ![a, b, 1] w : Fin (3 + 2) → ℝ) = ![a, b, 1, w 0, w 1] := by
    funext i; fin_cases i <;> rfl
  have h0 : loop00 (vtxU [(1, 0), (1, 1)]) a w = a + (w 0 + w 1) := by
    change a + ∑ i : Fin 2, _ = _
    simp [Fin.sum_univ_two, vtxU]
  have h1 : loop01 (vtxU [(1, 0), (1, 1)]) (vtxV [(1, 0), (1, 1)]) w = w 1 := by
    change ∑ i : Fin 2, _ = _
    simp [Fin.sum_univ_two, vtxU, vtxV]
  have h2 : loop11 (vtxV [(1, 0), (1, 1)]) b w = b + w 1 := by
    change b + ∑ i : Fin 2, _ = _
    simp [Fin.sum_univ_two, vtxV]
  have h3 : ∑ i, w i * vtxU [(1, 0), (1, 1)] i = w 0 + w 1 := by
    simp [Fin.sum_univ_two, vtxU]
  have h4 : ∑ i, w i * vtxV [(1, 0), (1, 1)] i = w 1 := by
    simp [Fin.sum_univ_two, vtxV]
  rw [e]
  refine ctInt_mass (q := [(1, 0), (1, 1)]) (x := w) chkV1b okV1b (fun i => by
    fin_cases i <;> rfl) rfl (loopU_pos ha hb (mem_orth.1 hw)) ?_ ?_ ?_
  · rw [h0, h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gMat, ctLine2b, extT, Fin.sum_univ_succ]
  · refine Eq.trans ?_ (congrArg₂ (fun p r : ℝ => ![p, r, 0]) h3 h4).symm
    ext i
    fin_cases i <;> simp [gVec, ctLine2b, ctExt2b, extT, Fin.sum_univ_succ]
  · have h5 : (Mono.eval [3, 2] fun j => mtAtom [(1, 0), (1, 1)] a b (d / 2) j w) =
        w 0 ^ 3 * w 1 ^ 2 := by
      simp [Mono.eval_cons, Mono.eval_nil, mtAtom]
    rw [h5]
    simp [Fin.prod_univ_succ]

/-! ### The values -/

/-- **The f2b part of `V₁`.** The factor is `1 / (Γ(4) Γ(3))`. -/
theorem ctTwoB_V1 (d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ctTwoB 4 3 (f2bV1pTarget ++ ctF2bV1pRem) d x y =
      1 / 12 * massC [(1, 0), (1, 1)] v1bN d x y := by
  have h : ctFac [4, 3] = 1 / 12 := by
    simp [ctFac, Nat.factorial]
    norm_num
  have h1 : eInt (q := 2) (ctInt ctLine2b ctExt2b [1, 1, 0, 4, 3]
      (ctPad2 (f2bV1pTarget ++ ctF2bV1pRem)) d) ![x, y, 1] =
        massC [(1, 0), (1, 1)] v1bN d x y :=
    (setIntegral_congr_fun measurableSet_orth fun w hw => by
      have e := intV1b d hx hy hw
      rw [Int.cast_one, one_mul] at e
      exact e).trans integral_ofReal
  rw [ctTwoB, h, h1]

end QED.ChainProof.SetECrossMaj
