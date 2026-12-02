/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWordLimit
public import QED.ChainProof.SetDWardParamSpin
public import QED.ChainProof.SetDWardParamSlotExpansion

/-! # The spin expansion of a single-mass matrix word -/

public section

open Complex MvPolynomial
open QED.ChainProof.SetDNest
open QED.Integration.LoopParam
open QED.TwoLoop.Bridge (propDenom electronPropagator_apply)
open QED.OneLoop (electronPropagator)

namespace QED.ChainProof.SetDWard

/-- The selected individual photon inverse denominators, open propagators and closed slots. -/
@[expose] noncomputable def sdParamWordMatrices (o : Bool) (g : Fin 3)
    (γ : Fin 3 → ℝ) (m M ε : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 9 → SetDSpinMatrix :=
  let k (i : Fin 9) := lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q) i ℓ
  let D (i : Fin 3) : SetDSpinMatrix :=
    Matrix.of fun _ _ => (propDenom (γ i) ε (k (i.castLE (by decide))))⁻¹
  Fin.addCases (motive := fun _ => _) ![D 0, D 1, D 2,
    electronPropagator m ε (k 3), electronPropagator m ε (k 4)]
    (fun i => sdParamSlotMatrix M ε v (k (i.natAdd 5)) masked g mode j i)

private theorem sd_paramWordMatrices_entry (o : Bool) (g : Fin 3)
    (γ : Fin 3 → ℝ) (m M ε : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ)
    (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 9) :
    let a := sdParamAlpha o g
    let d := sdParamOffsets g p q
    let M' := sdParamMasses γ m M
    let D (i : Fin 9) := (lineDenom a d M' ε i ℓ)⁻¹
    sdParamWordMatrices o g γ m M ε p q v masked mode j ℓ i (rs i).1 (rs i).2 =
      (eval (fun μ => (lineMomentum a d i ℓ μ : ℂ))
        (sdParamWordPoly m M v masked g mode j rs i) * D i) *
        (if i = j.natAdd 5 ∧ mode = some true then D i else 1) := by
  dsimp only
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro i
    have h : (i.castAdd 4 : Fin 9) ≠ j.natAdd 5 := by
      intro he
      have hi := congrArg Fin.val he
      simp at hi
      omega
    simp only [sdParamWordMatrices, sdParamWordPoly, Fin.addCases_left, h,
      false_and, ite_false, mul_one]
    fin_cases i <;> first
      | change (propDenom _ _ _)⁻¹ = eval _ (1 : MvPolynomial (Fin 4) ℂ) * _
        rw [map_one, one_mul]
        rfl
      | change electronPropagator _ _ _ _ _ = eval _ (sdElectronPoly _ _ _) * _
        rw [sd_electronPoly_eval, electronPropagator_apply]
        rfl
  · intro i
    simp only [sdParamWordMatrices, sdParamWordPoly, Fin.addCases_right, sdParamSlotMatrix,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sd_paramSlotPoly_eval]
    have hm : sdParamMasses γ m M (i.natAdd 5) = M := by fin_cases i <;> rfl
    have hi : (i.natAdd 5 : Fin 9) = j.natAdd 5 ↔ i = j := by
      constructor
      · intro h
        have h' := congrArg Fin.val h
        simp at h'
        exact Fin.ext (by omega)
      · exact congrArg (Fin.natAdd 5)
    simp only [lineDenom, propDenom, hm, hi]
    ring

private theorem sd_paramWordWeight_product (D : Fin 9 → ℂ) (mode : Option Bool)
    (j : Fin 4) :
    (∏ i : Fin 9, if i = j.natAdd 5 ∧ mode = some true then D i else 1) =
      if mode = some true then D (j.natAdd 5) else 1 := by
  by_cases hm : mode = some true
  · simp only [hm, and_true, ↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
  · simp [hm]

/-- At fixed photon mass assignment this Wick word is exactly a sum of the scalar kernels
with matching coefficients and spin indices. -/
theorem sd_paramMatrixWord_eq_atoms (o : Bool) (g : Fin 3)
    (γ : Fin 3 → ℝ) (m M ε : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ)
    (G : Fin 3 → SetDSpinMatrix) (H : Fin 4 → SetDSpinMatrix) (α β : Fin 4) (K : ℂ) :
    sdMatrixWord G H α β K (sdParamWordMatrices o g γ m M ε p q v masked mode j ℓ) =
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
        sdParamWordKernel o g γ m M ε p q v masked mode j
          (sdParamSpinPairs a b) (K * sdParamSpinCoeff G H α β a b) ℓ := by
  rw [sd_matrixWord_eq_sumSpin]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp_rw [sd_paramWordMatrices_entry o g γ m M ε p q v masked mode j ℓ (sdParamSpinPairs a b)]
  simp only [Finset.prod_mul_distrib, sd_paramWordWeight_product,
    sdParamWordKernel, sd_productPoly_eval_real]
  ring

end QED.ChainProof.SetDWard

end
