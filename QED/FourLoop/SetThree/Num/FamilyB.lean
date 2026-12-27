/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3bBareVal
import all QED.ThreeLoopE.SetEF3bBareVal

/-!
# The family `f3b` with a massive photon

`hasVal_bareB`: the bare density of `f3b`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3b`, in the sector `3 + p`.
The bare density number 4 of `bareRho` is the same function.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3b Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

private theorem append_pos {m n : ℕ} {a : Fin m → ℝ} {y : Fin n → ℝ} (ha : a ∈ orth (Fin m))
    (hy : y ∈ orth (Fin n)) (i : Fin (m + n)) : 0 < Fin.append a y i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact mem_orth.1 ha i
  · rw [Fin.append_right]; exact mem_orth.1 hy i

theorem fits_b : ∀ p : Fin 3,
    Fits (prob.sec (3 + p)).vars bLine bExt (f3bSplit9.g (Fin.castAdd 4 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3b` in the sector `3 + p`. -/
@[expose] def topB (p : Fin 3) : ℕ := (3 + p) * 16 ^ 9 + 0x668988777

theorem topB_sec : ∀ p : Fin 3, topB p / 16 ^ 9 = 3 + p := by decide +kernel

/-- The sector of the label `topB p` is the form of `f3b` with the massive photon `p`. -/
theorem sector_b {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (3 + p)) :
    (massForm bLine bExt (f3bSplit9.g (Fin.castAdd 4 p)) T).Valued f3bSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topB p) =
        (massForm bLine bExt (f3bSplit9.g (Fin.castAdd 4 p)) T).polyVal f3bSplit9.g d (-1)
          (toVec 9 bNuL) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_b p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topB p)
    (k := 3 + p) (topB_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topB 0) = toVec 9 bNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topB 1) = toVec 9 bNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topB 2) = toVec 9 bNuL := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3b` with the massive photon `p`. -/
@[expose] noncomputable def tgtB (p : Fin 3) : List Tgt :=
  massTgt (f3bSplit9.g (Fin.castAdd 4 p)) bNuL bLiftSign bLabels

/-- **The bare density of `f3b` with one massive photon.** -/
theorem hasVal_bareB {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (3 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 1 a)
      ((tgtB p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topB p)).sum := by
  obtain ⟨hv, hS⟩ := sector_b p hF
  have h1 := hasVal_massLabels (P := prob) (q := 4) f3bSplit9 f3b_gU
    f3b_gF (c := 3) (by decide) (by decide +kernel) (ν := bNu) (by decide)
    (νL := bNuL) (pow_castLE f3bSplit9 rfl (by decide))
    (labels := bLabels) (by decide +kernel) bLiftSign (f := bBare d)
    (fun α _ => by
      have hp : mellinZeroExtend f3bSplit9.g α = bPad α := by
        rw [extend_castLE f3bSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; rfl) h0 p hv hS
  have h2 : ∏ i, Complex.Gamma (bNu i) = 2 := by
    simp [Fin.prod_univ_succ, bNu, Nat.factorial]
  have h3 := h1.const_mul (1 / 2)
  rw [h2, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul] at h3
  refine h3.congr fun a ha => ?_
  have h4 : ∫ y in orth (Fin 4), bTerm .one false d (Fin.append a y) =
      ∫ y in orth (Fin 4), bBare d (Fin.append a y) :=
    setIntegral_congr_fun measurableSet_orth fun y hy => bTerm_one _ (append_pos ha hy)
  change _ = _ * (1 / 2 * ∫ y in orth (Fin 4), bTerm .one false d (Fin.append a y))
  rw [h4]
  ring

end QED.FourLoop.SetThree.Num

end
