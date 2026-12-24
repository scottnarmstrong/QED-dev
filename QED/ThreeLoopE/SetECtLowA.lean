/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtLowChk
public import QED.ThreeLoopE.SetEF2aDens
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The two-loop factors of f2a in the counterterm density

The integrand `ctInt` of a factor `ctTwoA` of `ctDens` is the unsubtracted term of the data of
Theorem R: `ctY` for `y₂`, `ctJ` for `j₂`, `ctA` for `a₂`, at every point with positive parameters;
`intY`, `intJ`, `intA` are the same after integration over the electrons. The dimension is real.
-/

public section

open QED.Algebra.IBPCert QED.DimReg.LineCont QED.DimReg.F3cJet QED.ThreeLoopE.SetEGauss MvPolynomial
open QED.ChainProof.SetEThree
open QED.ThreeLoopE.F2bBare (pad pad9 sgn)
open QED.ThreeLoopE.SetECert QED.ChainProof.SetECrossDom QED.DimReg.DilVal MeasureTheory

namespace QED.ThreeLoopE.CtLow

variable {α : Fin 5 → ℝ}

theorem gMat_a (α : Fin 5 → ℝ) : gMat ctLine2a (extT ![α 0, α 1, 1, α 2, α 3, α 4]) =
    gMat F2aBare.line (pad α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, ctLine2a, F2aBare.line, extT, pad, Fin.sum_univ_succ]

theorem gVec_a (α : Fin 5 → ℝ) : gVec ctLine2a ctExt2a (extT ![α 0, α 1, 1, α 2, α 3, α 4]) =
    gVec F2aBare.line F2aBare.lineExt (pad α) := by
  ext i
  fin_cases i <;> simp [gVec, ctLine2a, ctExt2a, F2aBare.line, F2aBare.lineExt, extT, pad,
    Fin.sum_univ_succ]

/-- A combination of densities of labels as one integrand. -/
theorem sum_dens (h : ∀ i, 0 < α i) (d : ℝ) (ν : Fin 5 → ℤ) {T : LinComb}
    (hT : ∀ t ∈ T, t.1.length = 5) : (T.map fun t => Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) *
      f2aJet.dens (toVec 5 t.1) ν d α).sum =
    (∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * (gGauss F2aBare.line F2aBare.lineExt d
      (pad α) * aeval (gPt F2aBare.line F2aBare.lineExt d (pad α)) ((pad9 T).map fun t =>
        C (sgn t.1) * gDim t.2 *
          gOpPow F2aBare.line F2aBare.lineExt (gPow (F2aBare.pw ν) t.1)).sum) := by
  have h2 (t : List ℤ × Poly) (ht : t ∈ T) :
      Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) * f2aJet.dens (toVec 5 t.1) ν d α =
      ((∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) *
        gGauss F2aBare.line F2aBare.lineExt d (pad α)) *
        aeval (gPt F2aBare.line F2aBare.lineExt d (pad α))
          (C (sgn (t.1 ++ [0, 0, 0, 0])) * gDim t.2 *
            gOpPow F2aBare.line F2aBare.lineExt (gPow (F2aBare.pw ν) (t.1 ++ [0, 0, 0, 0]))) := by
    have h3 : sgn (t.1 ++ [0, 0, 0, 0]) = sgn t.1 := by simp [sgn]
    have h9 : gPt F2aBare.line F2aBare.lineExt d (pad α) 9 = d := rfl
    rw [F2aBare.dens_eq h d ν (hT t ht), h3, map_mul, map_mul, aeval_gDim, h9, aeval_C,
      algebraMap_int_eq, eq_intCast]
    ring
  rw [List.map_congr_left h2, List.sum_map_mul_left, map_list_sum, pad9, List.map_map, List.map_map,
    mul_assoc]
  rfl

/-- **The factor of `y₂`: the unsubtracted term of `Y2a.data`.** -/
theorem ctY (h : ∀ i, 0 < α i) (d : ℝ) :
    ThmR.Y2a.data.tval (ThmR.Y2a.data.tm 0) d (ThmR.ext α) =
      -2 * ctInt ctLine2a ctExt2a [1, 1, 0, 1, 1, 1] (ctPad2 (f2aS0Target ++ ctF2aS0Rem)) d
        ![α 0, α 1, 1, α 2, α 3, α 4] := by
  rw [F2aBare.bareY h d, sum_dens h d _ F2aBare.len_ok.1,
    ctInt_eq (gMat_a α) (gVec_a α) (by decide) chkY (by decide)
    F2aBare.chkY (d := d)
    (z := F2aBare.zpt d α) rfl (F2aBare.gPt_pad5 d h)]
  simp [Fin.prod_univ_succ, F2aBare.pw, mul_assoc]

/-- **The factor of `j₂`: the unsubtracted term of `J2a.data`.** -/
theorem ctJ (h : ∀ i, 0 < α i) (d : ℝ) :
    (α 2 * α 3 * α 4 : ℂ) * ThmR.J2a.data.tval (ThmR.J2a.data.tm 0) d (ThmR.ext α) =
      2 * ctInt ctLine2a ctExt2a [1, 1, 0, 2, 2, 2] (ctPad2 (f2aV0tTarget ++ ctF2aV0tRem)) d
        ![α 0, α 1, 1, α 2, α 3, α 4] := by
  rw [F2aBare.bareJ h d, sum_dens h d _ F2aBare.len_ok.2.1,
    ctInt_eq (gMat_a α) (gVec_a α) (by decide) chkJ (by decide)
    F2aBare.chkJ (d := d)
    (z := F2aBare.zpt d α) rfl (F2aBare.gPt_pad5 d h)]
  simp [Fin.prod_univ_succ, F2aBare.pw, mul_assoc]

/-- **The factor of `a₂`: the unsubtracted term of `A2a.data`.** -/
theorem ctA (h : ∀ i, 0 < α i) (d : ℝ) :
    8 * (d - 1 : ℂ) * (d - 2) * ((α 2 * α 3 * α 4 : ℂ) *
      ThmR.A2a.data.tval (ThmR.A2a.data.tm 0) d (ThmR.ext α)) =
      4 * ctInt ctLine2a ctExt2a [1, 1, 0, 2, 2, 2] (ctPad2 (f2aV0pTarget ++ ctF2aV0pRem)) d
        ![α 0, α 1, 1, α 2, α 3, α 4] := by
  rw [F2aBare.bareA h d, sum_dens h d _ F2aBare.len_ok.2.2.1,
    ctInt_eq (gMat_a α) (gVec_a α) (by decide) chkA (by decide)
    F2aBare.chkA (d := d)
    (z := F2aBare.zpt d α) rfl (F2aBare.gPt_pad5 d h)]
  simp [Fin.prod_univ_succ, F2aBare.pw, mul_assoc]

/-- `ctY` integrated over the electrons. -/
theorem intY (d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ w in orth (Fin 3),
      ThmR.Y2a.data.tval (ThmR.Y2a.data.tm 0) d (ThmR.ext ![x, y, w 0, w 1, w 2]) =
      -2 * ctTwoA 1 (f2aS0Target ++ ctF2aS0Rem) d x y := by
  have h1 : ctFac [1, 1, 1] = 1 := by simp [ctFac]
  rw [ctTwoA, h1, one_mul, eInt, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orth fun w hw => ?_
  have hw := mem_orth.1 hw
  have h2 : (Fin.append ![x, y, 1] w : Fin (3 + 3) → ℝ) = ![x, y, 1, w 0, w 1, w 2] := by
    funext i; fin_cases i <;> rfl
  have h3 : ∀ i, 0 < (![x, y, w 0, w 1, w 2] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> [exact hx; exact hy; exact hw 0; exact hw 1; exact hw 2]
  simp only [h2]
  exact ctY h3 d

/-- `ctJ` integrated over the electrons. -/
theorem intJ (d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ w in orth (Fin 3), (w 0 * w 1 * w 2 : ℂ) *
      ThmR.J2a.data.tval (ThmR.J2a.data.tm 0) d (ThmR.ext ![x, y, w 0, w 1, w 2]) =
      2 * ctTwoA 2 (f2aV0tTarget ++ ctF2aV0tRem) d x y := by
  have h1 : ctFac [2, 2, 2] = 1 := by simp [ctFac]
  rw [ctTwoA, h1, one_mul, eInt, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orth fun w hw => ?_
  have hw := mem_orth.1 hw
  have h2 : (Fin.append ![x, y, 1] w : Fin (3 + 3) → ℝ) = ![x, y, 1, w 0, w 1, w 2] := by
    funext i; fin_cases i <;> rfl
  have h3 : ∀ i, 0 < (![x, y, w 0, w 1, w 2] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> [exact hx; exact hy; exact hw 0; exact hw 1; exact hw 2]
  simp only [h2]
  exact ctJ h3 d

/-- `ctA` integrated over the electrons. -/
theorem intA (d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    8 * (d - 1 : ℂ) * (d - 2) * ∫ w in orth (Fin 3), (w 0 * w 1 * w 2 : ℂ) *
      ThmR.A2a.data.tval (ThmR.A2a.data.tm 0) d (ThmR.ext ![x, y, w 0, w 1, w 2]) =
      4 * ctTwoA 2 (f2aV0pTarget ++ ctF2aV0pRem) d x y := by
  have h1 : ctFac [2, 2, 2] = 1 := by simp [ctFac]
  rw [ctTwoA, h1, one_mul, eInt, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orth fun w hw => ?_
  have hw := mem_orth.1 hw
  have h2 : (Fin.append ![x, y, 1] w : Fin (3 + 3) → ℝ) = ![x, y, 1, w 0, w 1, w 2] := by
    funext i; fin_cases i <;> rfl
  have h3 : ∀ i, 0 < (![x, y, w 0, w 1, w 2] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> [exact hx; exact hy; exact hw 0; exact hw 1; exact hw 2]
  simp only [h2]
  exact ctA h3 d

end QED.ThreeLoopE.CtLow
