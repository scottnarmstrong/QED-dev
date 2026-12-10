/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelMerged
public import QED.ChainProof.SetDModelFamilyDenominator
public import QED.Integration.LoopParamAlgebra
import QED.ChainProof.SetDModelSymanzikEval

/-!
# Canonical family determinant and remainder

The sparse U and F used in the merged density are evaluated using the
same rows, shifts, and masses as the fixed-contour loop Gaussian.
-/

public section

open Complex Matrix
open QED.Algebra.IBPCert QED.DimReg.Symanzik QED.DimReg.ThreeLoop
open QED.ThreeLoopD.SetDCert (lbl)
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDModel

private noncomputable def E (z : Fin 9 → ℝ) (l : LinComb) : ℂ :=
  LinComb.eval (sdModelSchwingerMonomial (fun i => (z i : ℂ))) (0 : ℂ) l

private def labelsOK (l : LinComb) : Bool :=
  l.all fun t => decide (t.1.length = 9) && t.1.all fun k => decide (0 ≤ k)

private theorem labelsOK_sound {l : LinComb} (h : labelsOK l = true) :
    ∀ t ∈ l, t.1.length = 9 ∧ ∀ k ∈ t.1, 0 ≤ k := by
  intro t ht
  have hh := List.all_eq_true.mp h t ht
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1, fun k hk =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 k hk)⟩

private theorem E_mul (z : Fin 9 → ℝ) {a b : LinComb}
    (ha : labelsOK a = true) (hb : labelsOK b = true) :
    E z (lcMul a b) = E z a * E z b :=
  sdModel_eval_schwinger_mul _ _ (labelsOK_sound ha) (labelsOK_sound hb)

private theorem E_add (z : Fin 9 → ℝ) (a b : LinComb) :
    E z (LinComb.add a b) = E z a + E z b := LinComb.eval_add _ _ a b

private theorem E_smul (z : Fin 9 → ℝ) (n : ℤ) (a : LinComb) :
    E z (LinComb.smul [n] a) = (n : ℂ) * E z a := by
  simp [E, LinComb.eval_smul, Poly.eval_cons]

private theorem E_sub (z : Fin 9 → ℝ) (a b : LinComb) :
    E z (lcSub a b) = E z a - E z b := by
  simp [lcSub, E_add, E_smul, sub_eq_add_neg]

private theorem quad_kinetic (i : Fin 9) (s t : Fin 3) :
    quadAt lbl i.val s.val t.val = sdModelFamilyRows i s * sdModelFamilyRows i t := by
  revert i s t
  decide +kernel

private theorem quad_energy (i : Fin 9) (s : Fin 3) :
    quadAt lbl i.val s.val 3 = sdModelFamilyRows i s * sdModelFamilyTime i := by
  revert i s
  decide +kernel

private theorem quad_time (i : Fin 9) :
    quadAt lbl i.val 3 3 = sdModelFamilyTime i * sdModelFamilyTime i := by
  revert i
  decide +kernel

private theorem mass_row (i : Fin 9) :
    lbl.const.getD i.val 0 = (sdModelFamilyMass i : ℤ) ^ 2 := by
  revert i
  decide +kernel

private theorem E_A (z : Fin 9 → ℝ) (s t : Fin 3) :
    E z (symA lbl s.val t.val) = (symanzikMatrix sdModelFamilyAlpha z s t : ℂ) := by
  rw [E, symA]
  change LinComb.eval _ _ (linForm 9 _) = _
  rw [sdModel_eval_schwinger_linear]
  simp only [symanzikMatrix, of_apply, ofReal_sum, ofReal_mul, sdModelFamilyAlpha, ofReal_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quad_kinetic, Int.cast_mul]
  ring

private noncomputable def energyVector (z : Fin 9 → ℝ) : Fin 3 → ℝ :=
  coefVec sdModelFamilyAlpha z (fun i => (sdModelFamilyTime i : ℝ))

private theorem E_B (z : Fin 9 → ℝ) (s : Fin 3) :
    E z (symB lbl s.val) = (energyVector z s : ℂ) := by
  rw [E, symB, symA]
  change LinComb.eval _ _ (linForm 9 (fun a => quadAt lbl a s.val 3)) = _
  rw [sdModel_eval_schwinger_linear]
  simp only [energyVector, coefVec, ofReal_sum, ofReal_mul, sdModelFamilyAlpha, ofReal_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quad_energy, Int.cast_mul]
  ring

private noncomputable def familyConstant (z : Fin 9 → ℝ) : ℝ :=
  ∑ i, z i * ((sdModelFamilyMass i : ℝ) ^ 2 - (sdModelFamilyTime i : ℝ) ^ 2)

private theorem E_C (z : Fin 9 → ℝ) :
    E z (symCE lbl) = (familyConstant z : ℂ) := by
  rw [E, symCE]
  change LinComb.eval _ _
    (linForm 9 (fun a => (-1) * quadAt lbl a 3 3 + lbl.const.getD a 0)) = _
  rw [sdModel_eval_schwinger_linear]
  simp only [familyConstant, ofReal_sum, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_natCast,
    ofReal_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quad_time, mass_row]
  push_cast
  ring

private theorem E_U (z : Fin 9 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A = symanzikMatrix sdModelFamilyAlpha z) (hs : ∀ i j, A i j = A j i) :
    E z (symU3 lbl) = (A.det : ℂ) := by
  have a00 : E z (symA lbl 0 0) = (symanzikMatrix sdModelFamilyAlpha z 0 0 : ℂ) :=
    E_A z 0 0
  have a01 : E z (symA lbl 0 1) = (symanzikMatrix sdModelFamilyAlpha z 0 1 : ℂ) :=
    E_A z 0 1
  have a02 : E z (symA lbl 0 2) = (symanzikMatrix sdModelFamilyAlpha z 0 2 : ℂ) :=
    E_A z 0 2
  have a11 : E z (symA lbl 1 1) = (symanzikMatrix sdModelFamilyAlpha z 1 1 : ℂ) :=
    E_A z 1 1
  have a12 : E z (symA lbl 1 2) = (symanzikMatrix sdModelFamilyAlpha z 1 2 : ℂ) :=
    E_A z 1 2
  have a22 : E z (symA lbl 2 2) = (symanzikMatrix sdModelFamilyAlpha z 2 2 : ℂ) :=
    E_A z 2 2
  simp (disch := decide +kernel) only [symU3, E_add, E_mul, cof3, E_sub,
    a00, a01, a02, a11, a12, a22, ← hA]
  rw [det_fin_three, hs 1 0, hs 2 0, hs 2 1]
  push_cast
  ring

private theorem E_Adj (z : Fin 9 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A = symanzikMatrix sdModelFamilyAlpha z) (hs : ∀ i j, A i j = A j i) :
    E z (symAdj3 lbl) = (energyVector z ⬝ᵥ A.adjugate *ᵥ energyVector z : ℝ) := by
  have a00 : E z (symA lbl 0 0) = (symanzikMatrix sdModelFamilyAlpha z 0 0 : ℂ) :=
    E_A z 0 0
  have a01 : E z (symA lbl 0 1) = (symanzikMatrix sdModelFamilyAlpha z 0 1 : ℂ) :=
    E_A z 0 1
  have a02 : E z (symA lbl 0 2) = (symanzikMatrix sdModelFamilyAlpha z 0 2 : ℂ) :=
    E_A z 0 2
  have a11 : E z (symA lbl 1 1) = (symanzikMatrix sdModelFamilyAlpha z 1 1 : ℂ) :=
    E_A z 1 1
  have a12 : E z (symA lbl 1 2) = (symanzikMatrix sdModelFamilyAlpha z 1 2 : ℂ) :=
    E_A z 1 2
  have a22 : E z (symA lbl 2 2) = (symanzikMatrix sdModelFamilyAlpha z 2 2 : ℂ) :=
    E_A z 2 2
  have b0 : E z (symB lbl 0) = (energyVector z 0 : ℂ) := E_B z 0
  have b1 : E z (symB lbl 1) = (energyVector z 1 : ℂ) := E_B z 1
  have b2 : E z (symB lbl 2) = (energyVector z 2 : ℂ) := E_B z 2
  simp (disch := decide +kernel) only [symAdj3, E_add, E_mul, E_smul, cof3, E_sub,
    a00, a01, a02, a11, a12, a22, b0, b1, b2, ← hA, Int.cast_ofNat]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, adjugate_fin_three, ofReal_add,
    ofReal_mul, hs 1 0, hs 2 0, hs 2 1]
  simp
  ring

private theorem familyV_eq (z : Fin 9 → ℝ) :
    symanzikV sdModelFamilyAlpha sdModelFamilyOffset
      (fun i => (sdModelFamilyMass i : ℝ)) z = familyConstant z +
        energyVector z ⬝ᵥ (symanzikMatrix sdModelFamilyAlpha z)⁻¹ *ᵥ energyVector z := by
  have hp (i : Fin 9) (c : Fin 3) : sdModelFamilyOffset i c.succ = 0 := rfl
  have hb (s : Fin 3) (c : Fin 3) :
      symanzikVector sdModelFamilyAlpha sdModelFamilyOffset z s c.succ = 0 := by
    simp [symanzikVector, hp]
  have hb₀ (s : Fin 3) :
      symanzikVector sdModelFamilyAlpha sdModelFamilyOffset z s 0 = energyVector z s := rfl
  have hdotp (i : Fin 9) :
      QED.Minkowski.dot (sdModelFamilyOffset i) (sdModelFamilyOffset i) =
        -(sdModelFamilyTime i : ℝ) ^ 2 := by
    rw [QED.Minkowski.dot_eq]
    change -( (sdModelFamilyTime i : ℝ) * (sdModelFamilyTime i : ℝ)) + 0 * 0 +
      0 * 0 + 0 * 0 = _
    ring
  have hdotb (s t : Fin 3) :
      QED.Minkowski.dot (symanzikVector sdModelFamilyAlpha sdModelFamilyOffset z s)
        (symanzikVector sdModelFamilyAlpha sdModelFamilyOffset z t) =
        -(energyVector z s * energyVector z t) := by
    rw [QED.Minkowski.dot_eq, hb₀, hb₀, show (1 : Fin 4) = (0 : Fin 3).succ by rfl,
      show (2 : Fin 4) = (1 : Fin 3).succ by rfl, show (3 : Fin 4) = (2 : Fin 3).succ by rfl]
    simp only [hb, mul_zero, add_zero]
  simp only [symanzikV, hdotp, hdotb, familyConstant, dotProduct, mulVec, Finset.mul_sum,
    ← Finset.sum_neg_distrib, sub_eq_add_neg, pow_two]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- At dimension four the sparse Schwinger kernel uses the determinant and
completed remainder of the canonical unit-mass family. -/
theorem sdModel_schwingerKernel_four_eq (z : Fin 9 → ℝ)
    (hA : (symanzikMatrix sdModelFamilyAlpha z).PosDef) :
    sdModelSchwingerKernel 4 z =
      (((symanzikMatrix sdModelFamilyAlpha z).det : ℂ) ^ 2)⁻¹ *
        exp (-(symanzikV sdModelFamilyAlpha sdModelFamilyOffset
          (fun i => (sdModelFamilyMass i : ℝ)) z : ℂ)) := by
  let A := symanzikMatrix sdModelFamilyAlpha z
  have hs (i j : Fin 3) : A i j = A j i := by
    simpa only [conjTranspose_apply, star_trivial] using
      congrFun (congrFun hA.isHermitian.eq j) i
  change E z (symU3 lbl) ^ (-((4 : ℂ) / 2)) * exp (-E z (symFE3 lbl) / E z (symU3 lbl)) = _
  have hU := E_U z A rfl hs
  have hAdj := E_Adj z A rfl hs
  have hF : E z (symFE3 lbl) =
      (A.det * familyConstant z + energyVector z ⬝ᵥ A.adjugate *ᵥ energyVector z : ℝ) := by
    simp (disch := decide +kernel) only [symFE3, E_add, E_mul, E_smul, hU, E_C, hAdj,
      show -gramP lbl = 1 by decide +kernel, Int.cast_one, one_mul, ofReal_add, ofReal_mul]
  rw [hU, hF, show -((4 : ℂ) / 2) = -(2 : ℂ) by norm_num, cpow_neg,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, familyV_eq]
  have hcr := det_smul_inv_mulVec_eq_cramer A (energyVector z) hA.det_pos.ne'.isUnit
  rw [cramer_eq_adjugate_mulVec] at hcr
  have hdot := congrArg (fun w => energyVector z ⬝ᵥ w) hcr
  simp only [dotProduct_smul, smul_eq_mul] at hdot
  change _ = _ * exp (-((familyConstant z + energyVector z ⬝ᵥ A⁻¹ *ᵥ energyVector z : ℝ) : ℂ))
  rw [← hdot, ← mul_add, ofReal_mul, ← mul_neg, mul_div_cancel_left₀ _
    (ofReal_ne_zero.mpr hA.det_pos.ne')]

end QED.ChainProof.SetDModel
