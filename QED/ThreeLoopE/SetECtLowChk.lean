/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDens
public import QED.ThreeLoopE.SetEF2aBare

/-!
# The two-loop factors of the counterterm density: the kernel checks

The checks of `SetEF2aBare` for the integrands `ctInt` of `SetECtDens`: other lines, and the third
loop in the photon position. `ctInt_eq` transfers an integrand to the lines of `SetEF2aBare`.
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum MvPolynomial
open QED.ChainProof.SetDModel QED.ChainProof.SetEThree
open QED.ThreeLoopE.F2bBare (pad9 sgn)
open QED.ThreeLoopE.SetECert

namespace QED.ThreeLoopE.CtLow

open F2aBare (tab ordJ ordA numN numB)

theorem chkY : nChk ctLine2a ctExt2a sgT [1, 1, 0, 1, 1, 1, 0, 0, 0]
    (ctPad2 (f2aS0Target ++ ctF2aS0Rem)) F2aBare.blk (tab ordJ) (-2) (ThmR.Y2a.data.tm 0).num =
      true := by decide +kernel

theorem chkJ : nChk ctLine2a ctExt2a sgT [1, 1, 0, 2, 2, 2, 0, 0, 0]
    (ctPad2 (f2aV0tTarget ++ ctF2aV0tRem)) F2aBare.blk (tab ordJ) 2 (ThmR.J2a.data.tm 0).num =
      true := by decide +kernel

theorem chkA : nChk ctLine2a ctExt2a sgT [1, 1, 0, 2, 2, 2, 0, 0, 0]
    (ctPad2 (f2aV0pTarget ++ ctF2aV0pRem)) F2aBare.blk (tab ordA) 4 (numN (ThmR.A2a.data.tm 0)) =
      true := by decide +kernel

theorem chkB : nChk ctLine2b ctExt2b sgT [1, 1, 0, 3, 2, 0, 0, 0, 0]
    (ctPad2 (f2bV0pTarget ++ ctF2bV0pRem)) F2bBare.blk F2bBare.atm 2 numB = true := by
  decide +kernel

theorem chkJB : nChk ctLine2b ctExt2b sgT [1, 1, 0, 3, 2, 0, 0, 0, 0]
    (ctPad2 (f2bV0tTarget ++ F2bBare.v0tCompletion ++ F2bBare.softD)) F2bBare.blk F2bBare.atm 1
    (ThmR.J2b.data.terms.getD 0 ⟨0, [], []⟩).num =
      true := by decide +kernel

/-- **Transfer.** Two label tables on lines with the same Gaussian form, whose checks have the same
numerator, have the same integrand. -/
theorem ctInt_eq {n : ℕ} {L L' : Fin 9 → Fin 3 → ℤ} {e e' : Fin 9 → ℤ} {β : Fin n → ℝ}
    {β' : Fin 9 → ℝ} (hM : gMat L (extT β) = gMat L' β') (hV : gVec L e (extT β) = gVec L' e' β')
    {ν ν' : List ℤ} {T T' : LinComb} {B : List DomPoly} {τ : List (ℕ × ℤ)} {s : ℤ} (hs : s ≠ 0)
    {N : List (List ℤ × List (ℕ × ℕ))} {ν₀ : List ℤ} (h : nChk L e sgT ν₀ T B τ s N = true)
    (h0 : ∀ i : Fin 9, ν.getD i 0 = ν₀.getD i 0)
    (h' : nChk L' e' sgn ν' T' B τ s N = true) {d : ℂ} {z : Fin 10 → ℂ} (h9 : z 9 = d)
    (hz : ∀ v : Fin 9, gPt L' e' d β' v.castSucc = SetEF3h.hVal z (eVal (B.getD v []))) :
    ctInt L e ν T d β = (∏ i, (β i : ℂ) ^ (ν.getD i 0 - 1).toNat) * (gGauss L' e' d β' *
      aeval (gPt L' e' d β')
        (T'.map fun t => C (sgn t.1) * gDim t.2 * gOpPow L' e' (gPow ν' t.1)).sum) := by
  have hP : gPt L e d (extT β) = gPt L' e' d β' := by simp only [gPt, gS, gC, gU, hM, hV]
  have hG : gGauss L e d (extT β) = gGauss L' e' d β' := by simp only [gGauss, gF, gU, hM, hV]
  have h1 := nChk_sound h' (x := gPt L' e' d β') (z := z) h9.symm hz
  have h2 := nChk_sound h (x := gPt L' e' d β') (z := z) h9.symm hz
  have h3 (t : List ℤ) : gPow ν t = gPow ν₀ t := funext fun i => by rw [gPow, gPow, h0]
  simp only [← h3] at h2
  rw [ctInt, ctNum, hP, hG, mul_left_cancel₀ (Int.cast_ne_zero.2 hs) (h2.trans h1.symm), mul_assoc]

end QED.ThreeLoopE.CtLow
