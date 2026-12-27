/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3iBareVal
import all QED.ThreeLoopE.SetEF3iBareVal

/-!
# The family `f3i` with a massive photon

`hasVal_bareI`: the bare density of `f3i`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3i`, in the sector `18 + p`.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3i Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

theorem fits_i : ∀ p : Fin 3,
    Fits (prob.sec (18 + p)).vars iLine iExt (f3iSplit9.g (Fin.castAdd 4 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3i` in the sector `18 + p`. -/
@[expose] def topI (p : Fin 3) : ℕ := (18 + p) * 16 ^ 9 + 0x668889777

theorem topI_sec : ∀ p : Fin 3, topI p / 16 ^ 9 = 18 + p := by decide +kernel

/-- The sector of the label `topI p` is the form of `f3i` with the massive photon `p`. -/
theorem sector_i {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (18 + p)) :
    (massForm iLine iExt (f3iSplit9.g (Fin.castAdd 4 p)) T).Valued f3iSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topI p) =
        (massForm iLine iExt (f3iSplit9.g (Fin.castAdd 4 p)) T).polyVal f3iSplit9.g d (-1)
          (toVec 9 iNuL) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_i p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topI p)
    (k := 18 + p) (topI_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topI 0) = toVec 9 iNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topI 1) = toVec 9 iNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topI 2) = toVec 9 iNuL := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3i` with the massive photon `p`. -/
@[expose] noncomputable def tgtI (p : Fin 3) : List Tgt :=
  massTgt (f3iSplit9.g (Fin.castAdd 4 p)) iNuL iLiftSign iLabels

/-- **The bare density of `f3i` with one massive photon.** -/
theorem hasVal_bareI {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (18 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 8 a)
      ((tgtI p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topI p)).sum := by
  obtain ⟨hv, hS⟩ := sector_i p hF
  have h1 := hasVal_massLabels (P := prob) (q := 4) f3iSplit9 f3i_gU
    f3i_gF (c := 4) (by decide) (by decide +kernel) (ν := iNu) (by decide)
    (νL := iNuL) (pow_castLE f3iSplit9 rfl (by decide))
    (labels := iLabels) (by decide +kernel) iLiftSign (f := iTerm .one false d)
    (fun α hα => by
      have hp : mellinZeroExtend f3iSplit9.g α = iPad α := by
        rw [extend_castLE f3iSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; exact iTerm_one d hα) h0 p hv hS
  have h2 : ∏ i, Complex.Gamma (iNu i) = 2 := by
    simp [Fin.prod_univ_succ, iNu, Nat.factorial]
  have h3 := h1.const_mul (1 / 2)
  rw [h2, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul] at h3
  refine h3.congr fun a _ => ?_
  change _ = _ * (1 / 2 * ∫ y in orth (Fin 4), iTerm .one false d (Fin.append a y))
  ring

end QED.FourLoop.SetThree.Num

end
