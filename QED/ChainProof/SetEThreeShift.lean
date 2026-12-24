/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeCont
public import QED.ChainProof.SetDModelGaussianTranslation
import QED.Integration.LoopWickSpatial
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The Gaussian momentum integral does not depend on the energy shift

`integral_shift_gauss`: for positive photon parameters, the integral of a polynomial in the nine
denominators times `exp (-∑ βᵢ Dᵢ)` over the contour with the energies `b` is the integral over the
rotated contour without shift.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.ChainProof.SetDModel (sdModelGaussianQuadratic sdModel_integral_gaussian_translate)

namespace QED.ChainProof.SetEThree

/-- The denominators in complex coordinates of the rotated contour. -/
noncomputable def lineDen (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (y : Fin 3 × Fin 4 → ℂ)
    (i : Fin 9) : ℂ :=
  ∑ μ, (∑ a, (L i a : ℂ) * y (a, μ)) ^ 2 - 2 * I * (e i * ∑ a, (L i a : ℂ) * y (a, 0))

/-- The shift of the energies in these coordinates. -/
def enShift (b : Fin 3 → ℝ) (x : Fin 3 × Fin 4) : ℝ := if x.2 = 0 then b x.1 else 0

theorem denW_shiftPt (f : Fin 10) (b : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    denW f (shiftPt I b ℓ) = lineDen (lineCo f) (extCo f)
      fun x => (ℓ x.1 x.2 : ℂ) + (-I) * (enShift b x : ℂ) := by
  set y : Fin 3 × Fin 4 → ℂ := fun x => (ℓ x.1 x.2 : ℂ) + (-I) * (enShift b x : ℂ) with hy
  have h0 : ∀ s, shiftPt I b ℓ s 0 = I * y (s, 0) := fun s => by
    simp only [shiftPt, Fin.cons_zero, hy, enShift, ite_true]
    linear_combination (b s : ℂ) * I_sq
  have h1 : ∀ s (j : Fin 3), shiftPt I b ℓ s j.succ = y (s, j.succ) := fun s j => by
    simp [shiftPt, hy, enShift]
  clear_value y
  funext i
  simp only [denW_eq, massSq_eq, ProjLines.dotV_self, lineDen, h0, h1,
    Fin.sum_univ_succ (n := 3), Fin.sum_univ_three]
  simp [restU]
  linear_combination (-((lineCo f i 0 : ℂ) * y (0, 0) + lineCo f i 1 * y (1, 0) +
    lineCo f i 2 * y (2, 0)) ^ 2) * I_sq

theorem wickDen_eq_denW (f : Fin 10) (ℓ : Fin 3 → Fin 4 → ℝ) :
    wickDen f ℓ = denW f (shiftPt I 0 ℓ) := by
  have h : shiftPt I 0 ℓ = wickMom ℓ := by
    funext s μ
    refine Fin.cases ?_ (fun j => ?_) μ <;>
      simp [shiftPt, wickMom, QED.Integration.LoopWick.wickArg]
  funext i
  rw [h]; rfl

/-- The exponent is a translated quadratic form plus a constant. -/
theorem exists_quad (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) {β : Fin 9 → ℝ}
    (hA : (gMat L β).PosDef) : ∃ (b : Fin 3 → ℝ) (c : ℂ), ∀ y : Fin 3 × Fin 4 → ℂ,
      ∑ i, (β i : ℂ) * lineDen L e y i = sdModelGaussianQuadratic
        (blockDiagonal fun _ : Fin 4 => gMat L β)
          (fun x => y x + (-I) * (enShift b x : ℂ)) + c := by
  set A := gMat L β with hAdef
  set b := A⁻¹ *ᵥ gVec L e β with hb
  have hAb : A *ᵥ b = gVec L e β := by
    rw [hb, mulVec_mulVec, mul_nonsing_inv A hA.det_pos.ne'.isUnit, one_mulVec]
  have hv : ∀ a, (gVec L e β a : ℂ) = ∑ c, (A a c : ℂ) * b c := fun a => by
    rw [← hAb]; simp [mulVec, dotProduct]
  refine ⟨b, ∑ a, ∑ c, (A a c : ℂ) * b a * b c, fun y => ?_⟩
  have h : ∑ i, (β i : ℂ) * lineDen L e y i = ∑ a, ∑ c, (A a c : ℂ) * ∑ μ, y (a, μ) * y (c, μ) -
      2 * I * ∑ a, (gVec L e β a : ℂ) * y (a, 0) := by
    simp only [hAdef, lineDen, gMat, gVec, of_apply, ofReal_sum, ofReal_mul, ofReal_intCast,
      Fin.sum_univ_three, Fin.sum_univ_four, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq : ∀ y : Fin 3 × Fin 4 → ℂ, sdModelGaussianQuadratic (blockDiagonal fun _ : Fin 4 => A) y =
      ∑ a, ∑ c, (A a c : ℂ) * ∑ μ, y (a, μ) * y (c, μ) := fun y => by
    simp only [sdModelGaussianQuadratic, Fintype.sum_prod_type, blockDiagonal_apply,
      Fin.sum_univ_three, Fin.sum_univ_four]
    simp
    ring
  rw [h, hq]
  simp only [hv, Fin.sum_univ_three, Fin.sum_univ_four, enShift, ite_true, Fin.isValue,
    Fin.reduceEq, ite_false, ofReal_zero, mul_zero, add_zero]
  rw [show A 1 0 = A 0 1 from gMat_symm L β 1 0, show A 2 0 = A 0 2 from gMat_symm L β 2 0,
    show A 2 1 = A 1 2 from gMat_symm L β 2 1]
  linear_combination (-((A 0 0 : ℂ) * b 0 * b 0 + 2 * A 0 1 * b 0 * b 1 + 2 * A 0 2 * b 0 * b 2 +
    A 1 1 * b 1 * b 1 + 2 * A 1 2 * b 1 * b 2 + A 2 2 * b 2 * b 2)) * I_sq

/-- The denominators are polynomials in the coordinates, also after a translation. -/
theorem exists_poly (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (P : MvPolynomial (Fin 9) ℂ)
    (u : Fin 3 × Fin 4 → ℂ) : ∃ Q : MvPolynomial (Fin 3 × Fin 4) ℂ, ∀ y,
      MvPolynomial.eval (fun x => y x + u x) Q = MvPolynomial.eval (lineDen L e y) P := by
  let z : Fin 3 × Fin 4 → MvPolynomial (Fin 3 × Fin 4) ℂ := fun x => .X x - .C (u x)
  refine ⟨MvPolynomial.bind₁ (fun i => ∑ μ, (∑ a, .C (L i a : ℂ) * z (a, μ)) ^ 2 -
    .C (2 * I) * (.C (e i : ℂ) * ∑ a, .C (L i a : ℂ) * z (a, 0))) P, fun y => ?_⟩
  rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, MvPolynomial.aeval_bind₁,
    ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]
  congr 2
  funext i
  simp [z, lineDen]

/-- **The shift of the contour** in the Gaussian integral with a polynomial in the denominators. -/
theorem integral_shift_gauss (f : Fin 10) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom)
    (P : MvPolynomial (Fin 9) ℂ) (b : Fin 3 → ℝ) :
    ∫ ℓ, MvPolynomial.eval (denW f (shiftPt I b ℓ)) P *
        exp (-∑ i, (β i : ℂ) * denW f (shiftPt I b ℓ) i) =
      ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) P * exp (-∑ i, (β i : ℂ) * wickDen f ℓ i) := by
  have hA := posDef_gMat f hβ
  obtain ⟨b', c, hq⟩ := exists_quad (lineCo f) (extCo f) hA
  obtain ⟨Q, hQ⟩ := exists_poly (lineCo f) (extCo f) P fun x => (-I) * (enShift b' x : ℂ)
  have hB := QED.Integration.LoopWick.posDef_blockDiagonal_loopWick (K := 4) hA
  have hc := QED.Integration.LoopWick.measurePreserving_loopWick_curry 3 4
  have key : ∀ b : Fin 3 → ℝ, ∫ ℓ, MvPolynomial.eval (denW f (shiftPt I b ℓ)) P *
      exp (-∑ i, (β i : ℂ) * denW f (shiftPt I b ℓ) i) =
        (∫ x : Fin 3 × Fin 4 → ℝ, MvPolynomial.eval (fun i => (x i : ℂ)) Q *
          exp (-sdModelGaussianQuadratic (blockDiagonal fun _ : Fin 4 => gMat (lineCo f) β)
            fun i => (x i : ℂ))) * exp (-c) := fun b => by
    rw [← sdModel_integral_gaussian_translate hB Q (enShift b + enShift b') (-I),
      ← integral_mul_const, ← hc.integral_comp (MeasurableEquiv.curry _ _ _).measurableEmbedding]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : (fun i => (x i : ℂ) + (-I) * ((enShift b + enShift b') i : ℝ)) =
        fun i => ((x i : ℂ) + (-I) * (enShift b i : ℂ)) + (-I) * (enShift b' i : ℂ) := by
      funext i; rw [Pi.add_apply, ofReal_add]; ring
    dsimp only
    rw [denW_shiftPt, hq, e, hQ fun i => (x i : ℂ) + (-I) * (enShift b i : ℂ), neg_add, exp_add,
      mul_assoc]
    rfl
  simp only [wickDen_eq_denW, key]

end QED.ChainProof.SetEThree

end
