/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBLim
public import QED.ChainProof.SetCRegDispCtLoBProj
public import QED.ChainProof.SetCRegDispCtLoBAsmI
import QED.ChainProof.SetCLimCtCB01Num

/-!
# Decomposition of the Pauli-projected bubble counterterm integrands

The joint and nested energy-first integrals agree at fixed positive regulator. The projected
outer integrand is a sum of the three assembly terms and the longitudinal remainder.
-/

@[expose] public section

open Complex Matrix
open scoped Real
open QED.WickModel (Params)
open QED.OneLoop (energyFirstIntegral denom)

namespace QED.ChainProof.CtLoB

open QED.Dirac QED.TwoLoop.PauliZeroLimit QED.TwoLoop.VPUnitNested
open QED.TwoLoop.Insertion (photonScalar)
open QED.TwoLoop.Bridge (propDenom)
open QED.TwoLoop.VPHalfAt (vpLoopEps)
open QED.TwoLoop.VPHalfAtLimit (prodIntegrand propDenom_eq_denom denom_ne_zero_of_pos)
open QED.ChainProof.HCSide (outerF)
open QED.ChainProof.SetCPauli (mergeC)
open QED.ChainProof.SetCPauli.CB01

/-- The squared photon difference as a product of four simple denominators. -/
theorem cbPhotonScalar_sq (P : Params) {ε : ℝ} (hε : 0 < ε) (k : Fin 4 → ℝ) :
    photonScalar P.mγ P.Λ ε k ^ 2 =
      (((P.Λ ^ 2 - P.mγ ^ 2) ^ 2 : ℝ) : ℂ) * ∏ j, (denom (phMs P j) ε k)⁻¹ := by
  have ha := denom_ne_zero_of_pos (M := P.mγ) hε k
  have hb := denom_ne_zero_of_pos (M := P.Λ) hε k
  have hd : denom P.Λ ε k - denom P.mγ ε k = ((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) := by
    simp only [denom]
    push_cast
    ring
  have hφ : photonScalar P.mγ P.Λ ε k =
      (((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ)) * ((denom P.mγ ε k)⁻¹ * (denom P.Λ ε k)⁻¹) := by
    unfold photonScalar
    rw [← hd]
    change (denom P.mγ ε k)⁻¹ - (denom P.Λ ε k)⁻¹ = _
    field_simp
  rw [hφ, Fin.prod_univ_four]
  simp only [phMs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_pow]
  ring

/-- Longitudinal remainder, line `d = 0`. -/
noncomputable def cbLng0 (Q : Params) (p' p : Fin 4 → ℝ) (ε : ℝ) (k : Fin 4 → ℝ) : ℂ :=
  vpLoopEps Q ε (Minkowski.dot k k) * photonScalar Q.mγ Q.Λ ε k ^ 2 *
    ((Minkowski.dot (p' + k) (p' + k) + Q.m ^ 2 : ℝ) : ℂ) * (propDenom Q.m ε (p' + k))⁻¹ *
    ((propDenom Q.m ε (p + k))⁻¹ +
      (ε : ℂ) * I * ((propDenom Q.m ε (p + k))⁻¹ * (propDenom Q.m ε (p + k))⁻¹)) *
    pauliNum Q.m p' p (fun μ => gamma μ * slash k)

/-- Longitudinal remainder, line `d = 1`. -/
noncomputable def cbLng1 (Q : Params) (p' p : Fin 4 → ℝ) (ε : ℝ) (k : Fin 4 → ℝ) : ℂ :=
  vpLoopEps Q ε (Minkowski.dot k k) * photonScalar Q.mγ Q.Λ ε k ^ 2 *
    ((Minkowski.dot (p + k) (p + k) + Q.m ^ 2 : ℝ) : ℂ) * (propDenom Q.m ε (p + k))⁻¹ *
    ((propDenom Q.m ε (p' + k))⁻¹ +
      (ε : ℂ) * I * ((propDenom Q.m ε (p' + k))⁻¹ * (propDenom Q.m ε (p' + k))⁻¹)) *
    pauliNum Q.m p' p (fun μ => slash k * gamma μ)

/-- The decomposition for an insertion on the incoming line. -/
theorem cbPO_zero_dec {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (hm : P.m ≠ 0)
    {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -P.m ^ 2)
    (hp : Minkowski.dot p p = -P.m ^ 2) (hq : 0 < Minkowski.dot (p' - p) (p' - p))
    (k : Fin 4 → ℝ) :
    cbPO P 0 p' p k =
      -I * (((P.Λ ^ 2 - P.mγ ^ 2) ^ 2 : ℝ) : ℂ) *
          (-((P.δm * P.m : ℝ) : ℂ) *
              asmH P (undV (undChain P.e P.m 0 p' p) P.m (phMs P) p' p) P.ε k +
            -((P.δm * P.m : ℝ) : ℂ) * ((P.ε : ℂ) * I) *
              asmH P (dblV (undChain P.e P.m 0 p' p) P.m (phMs P) 0 p' p) P.ε k +
            mergeC P.m P.δ₂ P.δm *
              asmH P (dblV (pauliChain P.e P.m p' p) P.m (phMs P) 0 p' p) P.ε k) -
        -((P.δm * P.m : ℝ) : ℂ) * chainC P.e * cbLng0 P p' p P.ε k := by
  rw [cbPO_zero hε hδ hm hp' hp hq k]
  have hMom : dblMom 0 p' p k = p + k := rfl
  simp only [asmH, undV, dblV, prodIntegrand, dblProdIntegrand, hMom,
    cbLng0, cbPhotonScalar_sq P hε, propDenom_eq_denom,
    _root_.mul_inv_rev]
  ring_nf
  have hI : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  simp only [Complex.I_sq, hI]
  ring

/-- The decomposition for an insertion on the outgoing line. -/
theorem cbPO_one_dec {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (hm : P.m ≠ 0)
    {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -P.m ^ 2)
    (hp : Minkowski.dot p p = -P.m ^ 2) (hq : 0 < Minkowski.dot (p' - p) (p' - p))
    (k : Fin 4 → ℝ) :
    cbPO P 1 p' p k =
      -I * (((P.Λ ^ 2 - P.mγ ^ 2) ^ 2 : ℝ) : ℂ) *
          (-((P.δm * P.m : ℝ) : ℂ) *
              asmH P (undV (undChain P.e P.m 1 p' p) P.m (phMs P) p' p) P.ε k +
            -((P.δm * P.m : ℝ) : ℂ) * ((P.ε : ℂ) * I) *
              asmH P (dblV (undChain P.e P.m 1 p' p) P.m (phMs P) 1 p' p) P.ε k +
            mergeC P.m P.δ₂ P.δm *
              asmH P (dblV (pauliChain P.e P.m p' p) P.m (phMs P) 1 p' p) P.ε k) -
        -((P.δm * P.m : ℝ) : ℂ) * chainC P.e * cbLng1 P p' p P.ε k := by
  rw [cbPO_one hε hδ hm hp' hp hq k]
  have hMom : dblMom 1 p' p k = p' + k := rfl
  simp only [asmH, undV, dblV, prodIntegrand, dblProdIntegrand, hMom,
    cbLng1, cbPhotonScalar_sq P hε, propDenom_eq_denom,
    _root_.mul_inv_rev]
  ring_nf
  have hI : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  simp only [Complex.I_sq, hI]
  ring

/-- The projected fixed-regulator class value equals the negative nested integral. -/
theorem pauliNum_cbFamQ_eq (Q : Params) (hm : 0 < Q.m) (hM₁ : Q.m < Q.M₁) (hM₂ : Q.m < Q.M₂)
    (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) (hPV₁ : 1 + Q.c₁ + Q.c₂ = 0)
    (hPV₂ : Q.m ^ 2 + Q.c₁ * Q.M₁ ^ 2 + Q.c₂ * Q.M₂ ^ 2 = 0) (hδ : Q.δ₂ = 0)
    {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -Q.m ^ 2)
    (hp : Minkowski.dot p p = -Q.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (d : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    pauliNum Q.m p' p (cbFamQ Q d p' p ε) =
        -QED.OneLoop.energyFirstIntegral (cbPO { Q with ε := ε } d p' p) ∧
      EFInt (cbPO { Q with ε := ε } d p' p) := by
  let P : Params := { Q with ε := ε }
  let F : Idx → (Fin 4 → ℝ) → ℂ :=
    fun x => outerF P (cbOuter P d p' p x.2.1 x.2.2 x.1)
  have he : ∀ x : Idx, cbFamQ Q d p' p ε x.1 x.2.1 x.2.2 = -energyFirstIntegral (F x) ∧
      EFInt (F x) := by
    intro x
    have h₁ : Q.m ^ 2 ≤ Q.M₁ ^ 2 := pow_le_pow_left₀ hm.le hM₁.le 2
    have h₂ : Q.m ^ 2 ≤ Q.M₂ ^ 2 := pow_le_pow_left₀ hm.le hM₂.le 2
    obtain ⟨_, _, _, _, h⟩ :=
      tendsto_cbIntegrand Q hmγ hΛ hm h₁ h₂ hp hp' hq d x.2.1 x.2.2 x.1
    have hsum : (fun ℓ => (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
        ∑ f : Fin 3, (P.loopCoeff f : ℂ) * cbAmp P f d p' p x.2.1 x.2.2 x.1 ℓ) =
        (fun ℓ => (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
          cbIntegrand P d p' p x.2.1 x.2.2 x.1 ℓ) := by
      funext ℓ
      exact congrArg (_ * ·) (flavourSum_cbAmp P hε.ne' hPV₁ hPV₂ d p' p x.2.1 x.2.2 x.1 ℓ)
    have hJ := jointEFI_cbAmp_eq_outerF (P := P) hm hM₁ hM₂ hPV₁ hPV₂ hε hδ
      d p' p x.2.1 x.2.2 x.1 (hsum.symm ▸ h.1 ε hε)
    exact ⟨congrArg Neg.neg (hsum ▸ hJ.1), hJ.2⟩
  let G : Idx → (Fin 4 → ℝ) → ℂ := fun x k => pauliWt Q.m p' p x.1 x.2.1 x.2.2 * F x k
  have hG : ∀ x : Idx, EFInt (G x) := fun x => (he x).2.const_mul _
  have hPO : cbPO P d p' p = fun k => ∑ x : Idx, G x k := by
    funext k
    simp only [cbPO, pauliNum_eq_sum_idx, Matrix.of_apply]
    rfl
  change _ ∧ EFInt (cbPO P d p' p)
  refine ⟨?_, hPO ▸ EFInt.sum _ fun x _ => hG x⟩
  change _ = -energyFirstIntegral (cbPO P d p' p)
  rw [hPO, efi_sum _ (fun x _ => hG x), pauliNum_eq_sum_idx, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(he x).1]
  change _ = -energyFirstIntegral (fun k => pauliWt Q.m p' p x.1 x.2.1 x.2.2 * F x k)
  rw [efi_const_mul, mul_neg]

end QED.ChainProof.CtLoB
