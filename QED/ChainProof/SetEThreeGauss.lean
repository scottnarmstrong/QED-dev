/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceKinematics
public import QED.ThreeLoopE.SetEGaussLift
public import QED.Integration.LoopWickRot
import QED.ChainProof.SetDModelGaussianTranslation
import QED.ChainProof.SetDModelGaussianExponential
import QED.Integration.LoopWickSpatial
import Mathlib.Tactic.FinCases

/-!
# The three Gaussian integrations of set (e) in four dimensions

On the rotated contour (`wickMom`), with the external momentum at rest, the integral of
`exp (-∑ βᵢ Dᵢ)` over the three loop momenta is `π⁶ gGauss L e 4 β` for each family
(`integral_gauss_three`). Here `Dᵢ` are the denominators `seTraceDen`, and `L`, `e` the coefficients
of the loop momenta and of the external momentum. `gInsPow_gaussMom` is the same statement with
insertions of the denominators, taken as parametric derivatives on both sides. The parameters are in
the open set `gaussDom`, which contains all `β ≥ 0` with positive photon parameters `β₀, β₁, β₂`.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.Integration.LoopWick (wickArg euclQuad)
open QED.Algebra.DiracTrace (dotV)

namespace QED.ChainProof.SetEThree

/-- The Wick-rotated loop momentum `s`: energy `i ℓ_s⁰`. -/
noncomputable def wickMom (ℓ : Fin 3 → Fin 4 → ℝ) (s : Fin 3) (μ : Fin 4) : ℂ := wickArg ℓ (s, μ)

/-- The coefficients of the loop momenta in the nine denominators. -/
def lineCo (f : Fin 10) (i : Fin 9) (a : Fin 3) : ℤ := seTraceMomentumCoeffs f i a.castSucc

/-- The coefficients of the external momentum in the nine denominators. -/
def extCo (f : Fin 10) (i : Fin 9) : ℤ := seTraceMomentumCoeffs f i 3

/-- The nine denominators on the rotated contour. -/
noncomputable def wickDen (f : Fin 10) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) : ℂ :=
  seTraceDen f (wickMom ℓ 0) (wickMom ℓ 1) (wickMom ℓ 2) i

/-- The Gaussian integral over the three loop momenta. -/
noncomputable def gaussMom (f : Fin 10) (β : Fin 9 → ℝ) : ℂ :=
  ∫ ℓ : Fin 3 → Fin 4 → ℝ, exp (-∑ i, (β i : ℂ) * wickDen f ℓ i)

theorem massSq_eq : ∀ f i, seTraceMassSq f i = extCo f i ^ 2 := by decide

/-- On shell the constant terms of the denominators cancel. -/
theorem wickDen_eq (f : Fin 10) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) :
    wickDen f ℓ i = ∑ μ, (∑ a, (lineCo f i a : ℂ) * ℓ a μ) ^ 2 -
      2 * I * (extCo f i * ∑ a, (lineCo f i a : ℂ) * ℓ a 0) := by
  have h : ∀ μ, seTraceMomentum f (wickMom ℓ 0) (wickMom ℓ 1) (wickMom ℓ 2) i μ =
      ∑ a, (lineCo f i a : ℂ) * wickMom ℓ a μ +
        extCo f i * QED.ThreeLoopD.SetDTrace.sdUnitRestMomentum μ := fun μ => by
    simp only [seTraceMomentum, Fin.sum_univ_four, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rfl
  simp only [wickDen, seTraceDen, massSq_eq, dotV, h, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [wickMom, wickArg, Minkowski.metric, QED.ThreeLoopD.SetDTrace.sdUnitRestMomentum]
  linear_combination (-((lineCo f i 0 : ℂ) * ℓ 0 0 + lineCo f i 1 * ℓ 1 0 +
    lineCo f i 2 * ℓ 2 0) ^ 2) * I_sq

section Integral

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ)

/-- The exponent as a quadratic and a linear form. -/
theorem sum_den_eq (β : Fin 9 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    ∑ i, (β i : ℂ) * (∑ μ, (∑ a, (L i a : ℂ) * ℓ a μ) ^ 2 -
      2 * I * (e i * ∑ a, (L i a : ℂ) * ℓ a 0)) =
      ∑ a, ∑ c, (gMat L β a c : ℂ) * ∑ μ, (ℓ a μ : ℂ) * ℓ c μ -
        2 * I * ∑ a, (gVec L e β a : ℂ) * ℓ a 0 := by
  simp only [gMat, gVec, Matrix.of_apply, ofReal_sum, ofReal_mul, ofReal_intCast,
    Fin.sum_univ_three, Fin.sum_univ_four, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gMat_symm (β : Fin 9 → ℝ) (a c : Fin 3) : gMat L β a c = gMat L β c a := by
  simp only [gMat, Matrix.of_apply, mul_comm (L _ a : ℝ)]

/-- **The Gaussian integral in the Schwinger normalization, with the linear term**: each of the
three four-dimensional integrations gives `π²`. -/
theorem integral_gauss_lines {β : Fin 9 → ℝ} (hA : (gMat L β).PosDef) :
    ∫ ℓ : Fin 3 → Fin 4 → ℝ, exp (-∑ i, (β i : ℂ) * (∑ μ, (∑ a, (L i a : ℂ) * ℓ a μ) ^ 2 -
      2 * I * (e i * ∑ a, (L i a : ℂ) * ℓ a 0))) = (Real.pi : ℂ) ^ 6 * gGauss L e 4 β := by
  set A := gMat L β with hAdef
  set v := gVec L e β with hv
  set b := A⁻¹ *ᵥ v with hb
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  have hAb : A *ᵥ b = v := by
    rw [hb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet.isUnit, Matrix.one_mulVec]
  have hv' : ∀ a, (v a : ℂ) = ∑ c, (A a c : ℂ) * b c := fun a => by
    rw [← hAb]; simp [Matrix.mulVec, dotProduct]
  have hF : v ⬝ᵥ b = gF L e β / gU L β := by
    rw [hb, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      gF, gU, div_eq_inv_mul]
  let B := blockDiagonal fun _ : Fin 4 => A
  have hB : B.PosDef := QED.Integration.LoopWick.posDef_blockDiagonal_loopWick hA
  let b' : Fin 3 × Fin 4 → ℝ := fun x => if x.2 = 0 then b x.1 else 0
  have hquad : ∀ y : Fin 3 × Fin 4 → ℂ, SetDModel.sdModelGaussianQuadratic B y =
      ∑ a, ∑ c, (A a c : ℂ) * ∑ μ, y (a, μ) * y (c, μ) := fun y => by
    simp only [SetDModel.sdModelGaussianQuadratic, B, Fintype.sum_prod_type, blockDiagonal_apply,
      Fin.sum_univ_three, Fin.sum_univ_four]
    simp
    ring
  have key : ∀ x : Fin 3 × Fin 4 → ℝ,
      ∑ i, (β i : ℂ) * (∑ μ, (∑ a, (L i a : ℂ) * x (a, μ)) ^ 2 -
        2 * I * (e i * ∑ a, (L i a : ℂ) * x (a, 0))) =
      SetDModel.sdModelGaussianQuadratic B (fun i => (x i : ℂ) + (-I) * (b' i : ℂ)) +
        ((v ⬝ᵥ b : ℝ) : ℂ) := fun x => by
    have h := sum_den_eq L e β fun a μ => x (a, μ)
    rw [h, hquad]
    simp only [dotProduct, ofReal_add, ofReal_mul, ← hv, ← hAdef, hv', Fin.sum_univ_three,
      Fin.sum_univ_four, b', ite_true, Fin.isValue, Fin.reduceEq, ite_false, ofReal_zero, mul_zero,
      add_zero]
    rw [show A 1 0 = A 0 1 from gMat_symm L β 1 0, show A 2 0 = A 0 2 from gMat_symm L β 2 0,
      show A 2 1 = A 1 2 from gMat_symm L β 2 1]
    linear_combination (-((A 0 0 : ℂ) * b 0 * b 0 + 2 * A 0 1 * b 0 * b 1 + 2 * A 0 2 * b 0 * b 2 +
      A 1 1 * b 1 * b 1 + 2 * A 1 2 * b 1 * b 2 + A 2 2 * b 2 * b 2)) * I_sq
  let c := MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ
  have hc : MeasurePreserving c volume volume :=
    QED.Integration.LoopWick.measurePreserving_loopWick_curry 3 4
  have ht := SetDModel.sdModel_integral_gaussian_translate hB (1 : MvPolynomial (Fin 3 × Fin 4) ℂ)
    b' (-I)
  simp only [map_one, one_mul] at ht
  have hg := SetDModel.sdModel_integral_exp_euclQuad hA (v ⬝ᵥ b)
  rw [← hc.integral_comp c.measurableEmbedding] at hg ⊢
  calc
    _ = ∫ x : Fin 3 × Fin 4 → ℝ, exp (-SetDModel.sdModelGaussianQuadratic B
        (fun i => (x i : ℂ) + (-I) * (b' i : ℂ))) * exp (-((v ⬝ᵥ b : ℝ) : ℂ)) :=
      integral_congr_ae (.of_forall fun x => by
        change exp (-∑ i, (β i : ℂ) * (∑ μ, (∑ a, (L i a : ℂ) * x (a, μ)) ^ 2 -
          2 * I * (e i * ∑ a, (L i a : ℂ) * x (a, 0)))) = _
        rw [key, neg_add, exp_add])
    _ = ∫ x : Fin 3 × Fin 4 → ℝ, exp (-((euclQuad A (c x) + v ⬝ᵥ b : ℝ) : ℂ)) := by
      rw [integral_mul_const, ht, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [hquad, ofReal_add, neg_add, exp_add]
      congr 3
      simp only [euclQuad, ofReal_sum, ofReal_mul]
      rfl
    _ = _ := by
      rw [hg, hF, gGauss, show -(4 : ℂ) / 2 = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast,
        ofReal_exp, ofReal_neg, mul_assoc]
      rfl

end Integral

/-- The photon parameters dominate the negative parts of all parameters. -/
def gaussDom : Set (Fin 9 → ℝ) :=
  {β | ∀ c : Fin 3, 3 * ∑ i, max (-β i) 0 < β (c.castLE (by decide))}

theorem isOpen_gaussDom : IsOpen gaussDom := by
  simp only [gaussDom, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)

theorem mem_gaussDom {β : Fin 9 → ℝ} (h : ∀ i, 0 ≤ β i)
    (hp : ∀ c : Fin 3, 0 < β (c.castLE (by decide))) : β ∈ gaussDom := fun c => by
  simpa [max_eq_right (neg_nonpos.2 (h _))] using hp c

theorem lineCo_photon : ∀ f (c a : Fin 3),
    lineCo f (c.castLE (by decide)) a = if a = c then 1 else 0 := by decide

theorem lineCo_abs : ∀ f i a, lineCo f i a ^ 2 ≤ 1 := by decide

theorem posDef_gMat (f : Fin 10) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    (gMat (lineCo f) β).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun a c => by
    simpa using gMat_symm _ β c a) fun x hx => ?_
  set q : Fin 9 → ℝ := fun i => (∑ a, (lineCo f i a : ℝ) * x a) ^ 2 with hq
  set S := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 with hS
  set n := ∑ i, max (-β i) 0 with hn
  have e : star x ⬝ᵥ gMat (lineCo f) β *ᵥ x = ∑ i, β i * q i := by
    simp only [star_trivial, dotProduct, mulVec, gMat, Matrix.of_apply, hq, Fin.sum_univ_three,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hqS : ∀ i, q i ≤ 3 * S := fun i => by
    have h : ∀ a, (lineCo f i a : ℝ) ^ 2 ≤ 1 := fun a => by exact_mod_cast lineCo_abs f i a
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => (lineCo f i a : ℝ)) x
    simp only [Fin.sum_univ_three] at h3
    simp only [hq, Fin.sum_univ_three]
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith [h 0, h 1, h 2]) (by positivity))
  have hlow : ∀ i, -(max (-β i) 0 * (3 * S)) ≤ β i * q i := fun i => by
    have h1 : 0 ≤ q i := sq_nonneg _
    have h2 := le_max_left (-β i) 0
    have h3 := mul_le_mul_of_nonneg_left (hqS i) (le_max_right (-β i) 0)
    nlinarith
  have hph : ∀ c : Fin 3, q (c.castLE (by decide)) = x c ^ 2 := fun c => by
    simp [hq, lineCo_photon]
  have hsum := Finset.sum_le_sum fun (i : Fin 6) (_ : i ∈ Finset.univ) => hlow (Fin.natAdd 3 i)
  have hn6 : ∑ i : Fin 6, max (-β (Fin.natAdd 3 i)) 0 ≤ n := by
    rw [hn]
    refine le_trans ?_ (Fin.sum_univ_add (a := 3) (b := 6) fun i => max (-β i) 0).ge
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => le_max_right _ _)
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
  have h9 : ∑ i, β i * q i = ∑ c : Fin 3, β (c.castLE (by decide)) * q (c.castLE (by decide)) +
      ∑ i : Fin 6, β (Fin.natAdd 3 i) * q (Fin.natAdd 3 i) :=
    Fin.sum_univ_add (a := 3) (b := 6) fun i => β i * q i
  rw [e, h9]
  simp only [hph, Fin.sum_univ_three]
  have h6 := mul_le_mul_of_nonneg_right hn6 (by positivity : 0 ≤ 3 * S)
  obtain ⟨c, hc⟩ : ∃ c, x c ≠ 0 := Function.ne_iff.1 hx
  have h7 := Finset.sum_lt_sum
    (fun c (_ : c ∈ Finset.univ) => mul_le_mul_of_nonneg_right (hβ c).le (sq_nonneg (x c)))
    ⟨c, Finset.mem_univ c, mul_lt_mul_of_pos_right (hβ c) (by positivity)⟩
  simp only [Fin.sum_univ_three, ← hn] at h7
  linarith

/-- **The three Gaussian integrations**: the factor is `π⁶`, for each of the ten families. -/
theorem integral_gauss_three (f : Fin 10) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    gaussMom f β = (Real.pi : ℂ) ^ 6 * gGauss (lineCo f) (extCo f) 4 β := by
  simp only [gaussMom, wickDen_eq]
  exact integral_gauss_lines _ _ (posDef_gMat f hβ)

/-- Insertions, in any order, of functions that are proportional on an open set. -/
theorem foldr_gIns_congr {V : Set (Fin 9 → ℝ)} (hV : IsOpen V) {g h : (Fin 9 → ℝ) → ℂ} {z : ℂ}
    (hgh : ∀ β ∈ V, g β = z * h β) (k : Fin 9 → ℕ) (l : List (Fin 9)) :
    ∀ β ∈ V, l.foldr (fun i g => (gIns i)^[k i] g) g β =
      z * l.foldr (fun i g => (gIns i)^[k i] g) h β := by
  have h1 : ∀ (i : Fin 9) {g h : (Fin 9 → ℝ) → ℂ}, (∀ β ∈ V, g β = z * h β) →
      ∀ β ∈ V, gIns i g β = z * gIns i h β := fun i g h hgh β hβ => by
    have hc : Continuous fun t => Function.update β i t := continuous_const.update i continuous_id
    have hev : (fun t => g (Function.update β i t)) =ᶠ[nhds (β i)]
        fun t => z * h (Function.update β i t) :=
      (hc.continuousAt.eventually (hV.mem_nhds (by simpa using hβ))).mono fun t ht => hgh _ ht
    simp only [gIns, hev.deriv_eq, deriv_const_mul_field, mul_neg]
  induction l with
  | nil => exact hgh
  | cons i l ih =>
    simp only [List.foldr_cons]
    induction k i with
    | zero => exact ih
    | succ n ihn => simp only [Function.iterate_succ_apply']; exact h1 i ihn

/-- Insertions of functions that are proportional on an open set. -/
theorem gInsPow_congr {V : Set (Fin 9 → ℝ)} (hV : IsOpen V) {g h : (Fin 9 → ℝ) → ℂ} {z : ℂ}
    (hgh : ∀ β ∈ V, g β = z * h β) (k : Fin 9 → ℕ) :
    ∀ β ∈ V, gInsPow k g β = z * gInsPow k h β :=
  foldr_gIns_congr hV hgh k _

/-- **The Gaussian integrations with insertions of the denominators** also give `π⁶`. -/
theorem gInsPow_gaussMom (f : Fin 10) (k : Fin 9 → ℕ) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    gInsPow k (gaussMom f) β =
      (Real.pi : ℂ) ^ 6 * gInsPow k (gGauss (lineCo f) (extCo f) 4) β :=
  gInsPow_congr isOpen_gaussDom (fun _ h => integral_gauss_three f h) k β hβ

end QED.ChainProof.SetEThree

end
