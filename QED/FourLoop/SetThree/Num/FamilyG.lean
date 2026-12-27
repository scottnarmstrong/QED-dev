/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3gBareVal
import all QED.ThreeLoopE.SetEF3gBareVal

/-!
# The family `f3g` with a massive photon

`hasVal_bareG`: the bare density of `f3g`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3g`, in the sector `12 + p`.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3g Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

theorem fits_g : ∀ p : Fin 3,
    Fits (prob.sec (12 + p)).vars fgLine fgExt (f3gSplit9.g (Fin.castAdd 4 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3g` in the sector `12 + p`. -/
@[expose] def topG (p : Fin 3) : ℕ := (12 + p) * 16 ^ 9 + 0x668898777

theorem topG_sec : ∀ p : Fin 3, topG p / 16 ^ 9 = 12 + p := by decide +kernel

/-- The sector of the label `topG p` is the form of `f3g` with the massive photon `p`. -/
theorem sector_g {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (12 + p)) :
    (massForm fgLine fgExt (f3gSplit9.g (Fin.castAdd 4 p)) T).Valued f3gSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topG p) =
        (massForm fgLine fgExt (f3gSplit9.g (Fin.castAdd 4 p)) T).polyVal f3gSplit9.g d (-1)
          (toVec 9 fgNuL) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_g p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topG p)
    (k := 12 + p) (topG_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topG 0) = toVec 9 fgNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topG 1) = toVec 9 fgNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topG 2) = toVec 9 fgNuL := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3g` with the massive photon `p`. -/
@[expose] noncomputable def tgtG (p : Fin 3) : List Tgt :=
  massTgt (f3gSplit9.g (Fin.castAdd 4 p)) fgNuL fgLiftSign fgLabels

/-- **The bare density of `f3g` with one massive photon.** -/
theorem hasVal_bareG {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (12 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 6 a)
      ((tgtG p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topG p)).sum := by
  obtain ⟨hv, hS⟩ := sector_g p hF
  have h1 := hasVal_massLabels (P := prob) (q := 4) f3gSplit9 f3g_gU
    f3g_gF (c := 3) (by decide) (by decide +kernel) (ν := fgNu) (by decide)
    (νL := fgNuL) (pow_castLE f3gSplit9 rfl (by decide))
    (labels := fgLabels) (by decide +kernel) fgLiftSign (f := fgTerm .one d)
    (fun α hα => by
      have hp : mellinZeroExtend f3gSplit9.g α = fgPad α := by
        rw [extend_castLE f3gSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; exact fgTerm_one d hα) h0 p hv hS
  have h2 : ∏ i, Complex.Gamma (fgNu i) = 2 := by
    simp [Fin.prod_univ_succ, fgNu, Nat.factorial]
  have h3 := h1.const_mul (1 / 2)
  rw [h2, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul] at h3
  refine h3.congr fun a _ => ?_
  change _ = _ * (1 / 2 * ∫ y in orth (Fin 4), fgTerm .one d (Fin.append a y))
  ring

end QED.FourLoop.SetThree.Num

end
