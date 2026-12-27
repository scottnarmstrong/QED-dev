/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonMoment
public import QED.TotalProof.LblWordDirac
import QED.FourLoop.SetOneD.ElectronMassOne

/-!
# Group IV(c): the two self-energy places of the inner photon

At a fixed photon parameter `s` the self-energy of the electron is a combination of `1` and of the
inverse propagator `1 + q̸`. After the subtraction of the mass shift the coefficient of `1` vanishes
on the mass shell, so the double pole at `D = 0` becomes a single one.

* `selfEnergy_eq`: the exact form between two arbitrary spin matrices;
* `selfEnergy_one`, `selfEnergy_two`: the places `(1, 1)` and `(2, 2)` of the inner photon;
* `massPart_one`, `massPart_two`: a double propagator as `(2 S - 1) / D`;
* `selfF_le`, `selfB_le`, `selfB_add_le`: the sizes of the two coefficients.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl (gammaE slashE numE castE sqE restE pauliE electronDen electronLine
  sqE_nonneg continuous_sqE)
open QED.TotalProof.Lbl.Word (gammaE_anticomm gammaE_slashE slashE_sq)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

/-- The coefficient of the squared propagator, after the subtraction of the mass shift. -/
noncomputable def selfF (s : ℝ) (D : ℂ) : ℂ := -(1 / 4) * ∫ b in Ioi (0 : ℝ),
  (((2 * s + 4 * b) / (s + b) ^ 3 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) *
    (cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1)

/-- The coefficient of the propagator. -/
noncomputable def selfB (s : ℝ) (D : ℂ) : ℂ := -(1 / 2) * ∫ b in Ioi (0 : ℝ),
  ((s / (s + b) ^ 3 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) *
    cexp (-((b * s / (s + b) : ℝ) : ℂ) * D)

/-! ### Integrals over the electron parameter -/

section Weight

variable {s : ℝ} {D : ℂ}

theorem norm_selfPhase (hs : 0 < s) (hD : 0 ≤ D.re) {b : ℝ} (hb : 0 < b) :
    ‖cexp (-((b * s / (s + b) : ℝ) : ℂ) * D)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  have : 0 ≤ b * s / (s + b) * D.re := by positivity
  linarith

theorem norm_selfExp (hs : 0 < s) (hD : 0 ≤ D.re) {b : ℝ} (hb : 0 < b) :
    ‖selfExp s D b‖ ≤ 1 := by
  rw [selfExp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
    have : 0 ≤ b ^ 2 / (s + b) := by positivity
    linarith))).trans (norm_selfPhase hs hD hb)

theorem measurable_selfExp (s : ℝ) (D : ℂ) : Measurable (selfExp s D) := by
  unfold selfExp
  fun_prop

theorem weight_integrable (hs : 0 < s) (hD : 0 ≤ D.re) {w : ℝ → ℝ} (hw : Measurable w) {K : ℝ}
    (hK : ∀ b, 0 < b → |w b| ≤ K * (1 / (s + b) ^ 2)) :
    IntegrableOn (fun b => (w b : ℂ) * selfExp s D b) (Ioi 0) := by
  refine ((square_integral hs).1.const_mul K).mono' ((Complex.measurable_ofReal.comp hw).mul
    (measurable_selfExp s D)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (norm_selfExp hs hD hb)).trans (hK b hb)

end Weight

private theorem weight_two {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    |1 / (s + b) ^ 2| ≤ 1 * (1 / (s + b) ^ 2) := by
  rw [abs_of_nonneg (by positivity), one_mul]

private theorem weight_first {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    |b / (s + b) ^ 3| ≤ 1 * (1 / (s + b) ^ 2) := by
  rw [abs_of_nonneg (by positivity), one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(by positivity : 0 ≤ s * (s + b) ^ 2)]

private theorem weight_third {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    |s / (s + b) ^ 3| ≤ 1 * (1 / (s + b) ^ 2) := by
  rw [abs_of_nonneg (by positivity), one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(by positivity : 0 ≤ b * (s + b) ^ 2)]

private theorem weight_mass {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    |(2 * s + 4 * b) / (s + b) ^ 3| ≤ 4 * (1 / (s + b) ^ 2) := by
  rw [abs_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(by positivity : 0 ≤ s * (s + b) ^ 2)]

private theorem selfB_eq (s : ℝ) (D : ℂ) : selfB s D = -(1 / 2) * ∫ b in Ioi (0 : ℝ),
    ((s / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s D b := by
  unfold selfB selfExp
  simp only [Complex.ofReal_mul, mul_assoc]

/-- The coefficient of the squared propagator with the mass shift. -/
private theorem selfF_add {s : ℝ} (hs : 0 < s) {D : ℂ} (hD : 0 ≤ D.re) :
    selfF s D + massOne s = -(1 / 4) * ∫ b in Ioi (0 : ℝ),
      (((2 * s + 4 * b) / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s D b := by
  have hw : Measurable fun b : ℝ => (2 * s + 4 * b) / (s + b) ^ 3 := by fun_prop
  have i1 := weight_integrable hs hD hw fun b hb => weight_mass hs hb
  have i2 := weight_integrable hs (D := 0) le_rfl hw fun b hb => weight_mass hs hb
  have e : selfF s D = -(1 / 4) * ((∫ b in Ioi (0 : ℝ),
      (((2 * s + 4 * b) / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s D b) -
        ∫ b in Ioi (0 : ℝ), (((2 * s + 4 * b) / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s 0 b) := by
    rw [selfF, ← integral_sub i1 i2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simp only [selfExp, mul_zero, Complex.exp_zero]
    push_cast; ring
  have m : (massOne s : ℂ) = -(1 / 4) * ∫ b in Ioi (0 : ℝ),
      (((2 * s + 4 * b) / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s 0 b := by
    have h2 : ∀ b : ℝ, (((2 * s + 4 * b) / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s 0 b =
        ((QuenchedLoop.Electron.massKernel s b : ℝ) : ℂ) := fun b => by
      simp only [selfExp, mul_zero, Complex.exp_zero, QuenchedLoop.Electron.massKernel]
      push_cast; ring
    simp only [h2]
    rw [integral_complex_ofReal, QuenchedLoop.Electron.massOne_eq hs]
    push_cast; ring
  rw [e, m]; ring

/-! ### Dirac algebra -/

theorem gammaE_sq (ν : Fin 4) : gammaE ν * gammaE ν = -(1 : Mat) := by
  have h := gammaE_anticomm ν ν
  rw [ite_eq_left rfl, ← two_smul ℂ, neg_smul, ← smul_neg] at h
  exact smul_right_injective _ (two_ne_zero' ℂ) h

theorem gammaE_sandwich (ν : Fin 4) (v : Fin 4 → ℂ) :
    gammaE ν * slashE v * gammaE ν = slashE v - (2 * v ν) • gammaE ν := by
  have h : gammaE ν * slashE v = (-2 * v ν) • (1 : Mat) - slashE v * gammaE ν :=
    eq_sub_of_add_eq (gammaE_slashE ν v)
  rw [h, sub_mul, smul_mul_assoc, one_mul, mul_assoc, gammaE_sq, mul_neg, mul_one, neg_mul,
    neg_smul]
  abel

theorem sum_sandwich_slash (v : Fin 4 → ℂ) :
    ∑ ν, gammaE ν * slashE v * gammaE ν = (2 : ℂ) • slashE v := by
  simp only [gammaE_sandwich, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, mul_smul, ← Finset.smul_sum]
  rw [show ∑ i, v i • gammaE i = slashE v from rfl]
  module

theorem slashE_add (v w : Fin 4 → ℂ) : slashE (v + w) = slashE v + slashE w := by
  simp only [slashE, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem sum_sandwich_num (k l : E4) :
    ∑ ν, gammaE ν * numE 1 (restE 1 - castE (k + l)) * gammaE ν =
      -((4 : ℂ) • (1 : Mat)) - (2 : ℂ) • slashE (electronMom k) +
        (2 : ℂ) • ∑ μ, (l μ : ℂ) • gammaE μ := by
  have e : electronMom k = (restE 1 - castE (k + l)) + castE l := by
    funext i; simp [electronMom, castE]; ring
  rw [e, slashE_add, show ∑ μ, (l μ : ℂ) • gammaE μ = slashE (castE l) from rfl]
  simp only [numE, Complex.ofReal_one, one_smul, mul_sub, sub_mul, mul_one, gammaE_sq,
    Finset.sum_sub_distrib, sum_sandwich_slash]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-- The propagator with the matrix `1 + q̸` of its inverse. -/
theorem lineProp_mul_inv {k : E4} (hk : k ≠ 0) :
    lineProp k * (1 + slashE (electronMom k)) = 1 := by
  have hD := electronDen_ne hk
  have h : numE 1 (restE 1 - castE k) * (1 + slashE (electronMom k)) =
      electronDen 1 k • (1 : Mat) := by
    rw [show restE 1 - castE k = electronMom k from rfl, numE, Complex.ofReal_one, one_smul,
      mul_add, sub_mul, sub_mul, slashE_sq, electronMom_sq]
    simp only [mul_one, one_mul]
    module
  rw [lineProp, smul_mul_assoc, h, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- The square of the propagator. -/
theorem lineProp_sq {k : E4} (hk : k ≠ 0) :
    lineProp k * lineProp k = (electronDen 1 k)⁻¹ • ((2 : ℂ) • lineProp k - 1) := by
  have hD := electronDen_ne hk
  have h : lineProp k * (electronDen 1 k • lineProp k) = (2 : ℂ) • lineProp k - 1 := by
    have h1 : electronDen 1 k • lineProp k =
        (2 : ℂ) • (1 : Mat) - (1 + slashE (electronMom k)) := by
      rw [lineProp, smul_smul, mul_inv_cancel₀ hD, one_smul, numE, Complex.ofReal_one, one_smul,
        show restE 1 - castE k = electronMom k from rfl]
      module
    rw [h1, mul_sub, lineProp_mul_inv hk, mul_smul_comm, mul_one]
  rw [← h, mul_smul_comm, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-! ### The self-energy between two spin matrices -/

private theorem trace_insert (k l : E4) (X Y : Mat) :
    ∑ ν, trace (X * (gammaE ν * lineProp (k + l) * gammaE ν) * Y) =
      (-4 * trace (X * Y) - 2 * trace (X * slashE (electronMom k) * Y)) *
        (electronDen 1 (k + l))⁻¹ +
      ∑ μ, 2 * trace (X * gammaE μ * Y) * ((l μ : ℂ) * (electronDen 1 (k + l))⁻¹) := by
  have h : ∑ ν, trace (X * (gammaE ν * lineProp (k + l) * gammaE ν) * Y) =
      (electronDen 1 (k + l))⁻¹ *
        trace (X * (∑ ν, gammaE ν * numE 1 (restE 1 - castE (k + l)) * gammaE ν) * Y) := by
    rw [Finset.mul_sum, Finset.sum_mul, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [lineProp, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
  rw [h, sum_sandwich_num]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, trace_add, trace_sub, trace_neg, trace_smul, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, trace_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun μ _ => by ring

/-- **The self-energy of the electron** at a fixed photon parameter. -/
theorem selfEnergy_word {s : ℝ} (hs : 0 < s) (k : E4) (X Y : Mat) :
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, trace (X * (gammaE ν * lineProp (k + l) * gammaE ν) * Y) =
    (selfF s (electronDen 1 k) + massOne s) * trace (X * Y) +
      selfB s (electronDen 1 k) * trace (X * (1 + slashE (electronMom k)) * Y) := by
  have hD : 0 ≤ (electronDen 1 k).re := by rw [electronDen_re]; exact sqE_nonneg k
  obtain ⟨i0, e0⟩ := inner_zero hs k
  have h1 := fun μ => inner_one hs k μ
  set J0 := ∫ b in Ioi (0 : ℝ), ((1 / (s + b) ^ 2 : ℝ) : ℂ) * selfExp s (electronDen 1 k) b
    with hJ0
  set J1 := ∫ b in Ioi (0 : ℝ), ((b / (s + b) ^ 3 : ℝ) : ℂ) * selfExp s (electronDen 1 k) b
    with hJ1
  set A := -4 * trace (X * Y) - 2 * trace (X * slashE (electronMom k) * Y) with hA
  have hint : ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, trace (X * (gammaE ν * lineProp (k + l) * gammaE ν) * Y) =
      A * ((Real.pi : ℂ) ^ 2 * J0) + ∑ μ, 2 * trace (X * gammaE μ * Y) *
        (electronMom k μ * ((Real.pi : ℂ) ^ 2 * J1)) := by
    have e : ∀ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, trace (X * (gammaE ν * lineProp (k + l) * gammaE ν) * Y) =
        A * ((Real.exp (-(s * sqE l)) : ℂ) * (electronDen 1 (k + l))⁻¹) +
        ∑ μ, 2 * trace (X * gammaE μ * Y) * ((Real.exp (-(s * sqE l)) : ℂ) *
          ((l μ : ℂ) * (electronDen 1 (k + l))⁻¹)) := fun l => by
      rw [trace_insert, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun μ _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add (i0.const_mul A)
      (integrable_finsetSum _ fun μ _ => (h1 μ).1.const_mul _), integral_const_mul, e0,
      integral_finsetSum _ fun μ _ => (h1 μ).1.const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun μ _ => by rw [integral_const_mul, (h1 μ).2]
  have hsum : ∑ μ, 2 * trace (X * gammaE μ * Y) * (electronMom k μ * ((Real.pi : ℂ) ^ 2 * J1)) =
      2 * (Real.pi : ℂ) ^ 2 * J1 * trace (X * slashE (electronMom k) * Y) := by
    simp only [slashE, Finset.mul_sum, Finset.sum_mul, trace_sum, mul_smul_comm, smul_mul_assoc,
      trace_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have w1 : Measurable fun b : ℝ => 1 / (s + b) ^ 2 := by fun_prop
  have w2 : Measurable fun b : ℝ => b / (s + b) ^ 3 := by fun_prop
  have j0 := weight_integrable hs hD w1 fun b hb => weight_two hs hb
  have j1 := weight_integrable hs hD w2 fun b hb => weight_first hs hb
  have hB : selfB s (electronDen 1 k) = -(1 / 2) * (J0 - J1) := by
    rw [selfB_eq, hJ0, hJ1, ← integral_sub j0 j1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
    have hu : ((s : ℂ) + b) ≠ 0 := by exact_mod_cast (add_pos hs hb).ne'
    push_cast; field_simp; ring
  have hF : selfF s (electronDen 1 k) + massOne s = -(1 / 2) * (J0 + J1) := by
    rw [selfF_add hs hD, hJ0, hJ1, ← integral_add j0 j1, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
    have hu : ((s : ℂ) + b) ≠ 0 := by exact_mod_cast (add_pos hs hb).ne'
    push_cast; field_simp; ring
  rw [hint, hsum, hF, hB, hA, mul_add X, add_mul, trace_add, mul_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

/-- **The self-energy between two propagators**, after the subtraction of the mass shift. -/
theorem selfEnergy_eq {s : ℝ} (hs : 0 < s) {k : E4} (hk : k ≠ 0) (X Y : Mat) :
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * (∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, trace (X * (lineProp k * (gammaE ν * lineProp (k + l) * gammaE ν) * lineProp k) * Y)) -
        massOne s * trace (X * (lineProp k * lineProp k) * Y) =
    selfF s (electronDen 1 k) * trace (X * (lineProp k * lineProp k) * Y) +
      selfB s (electronDen 1 k) * trace (X * lineProp k * Y) := by
  have h := selfEnergy_word hs k (X * lineProp k) (lineProp k * Y)
  have e1 : ∀ M : Mat, X * (lineProp k * M * lineProp k) * Y =
      X * lineProp k * M * (lineProp k * Y) := fun M => by simp only [mul_assoc]
  have e2 : X * lineProp k * (lineProp k * Y) = X * (lineProp k * lineProp k) * Y := by
    simp only [mul_assoc]
  have e3 : X * lineProp k * (1 + slashE (electronMom k)) * (lineProp k * Y) =
      X * lineProp k * Y := by
    rw [mul_assoc X, lineProp_mul_inv hk, mul_one, mul_assoc]
  simp only [e1]
  rw [h, e2, e3]
  ring

/-! ### The two places -/

/-- The line with a unit mass insertion on the segment `q`. -/
noncomputable def massPart (q : Fin 4) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  lineWord (fun r => bare (segment k₁ k₃) r * if r = q then bare (segment k₁ k₃) r else 1) a u ρ

theorem massLine_eq (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    massLine k₁ k₃ a u ρ = massPart 1 k₁ k₃ a u ρ + massPart 2 k₁ k₃ a u ρ := by
  rw [massLine, Finset.sum_pair (by decide)]; rfl

/-- The line without an inner photon, by propagators. -/
theorem electronLine_eq (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    electronLine 1 k₁ k₃ a u ρ = trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) *
      lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ) := by
  simp only [electronLine, lineProp, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  rw [div_eq_inv_mul, mul_inv]; ring

theorem selfEnergy_one {s : ℝ} (hs : 0 < s) {k₁ : E4} (h₁ : k₁ ≠ 0) (k₃ : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    chordLine s (1, 1) k₁ k₃ a u ρ - massOne s * massPart 1 k₁ k₃ a u ρ =
      selfF s (electronDen 1 k₁) * massPart 1 k₁ k₃ a u ρ +
        selfB s (electronDen 1 k₁) * electronLine 1 k₁ k₃ a u ρ := by
  have h := selfEnergy_eq hs h₁ (gammaE (a 0))
    (gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)
  have e1 : ∀ l ν, lineWord (dressed (segment k₁ k₃) l ν 1 1) a u ρ =
      trace (gammaE (a 0) * (lineProp k₁ * (gammaE ν * lineProp (k₁ + l) * gammaE ν) *
        lineProp k₁) * (gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)) := fun l ν => by
    simp [lineWord, dressed, bare, segment, mul_assoc]
  have e2 : massPart 1 k₁ k₃ a u ρ = trace (gammaE (a 0) * (lineProp k₁ * lineProp k₁) *
      (gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)) := by
    simp [massPart, lineWord, bare, segment, mul_assoc]
  have e3 : electronLine 1 k₁ k₃ a u ρ = trace (gammaE (a 0) * lineProp k₁ *
      (gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)) := by
    simp only [electronLine_eq, mul_assoc]
  simp only [chordLine, e1]
  rw [e2, e3]
  exact h

theorem selfEnergy_two {s : ℝ} (hs : 0 < s) (k₁ : E4) {k₃ : E4} (h₃ : k₃ ≠ 0)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    chordLine s (2, 2) k₁ k₃ a u ρ - massOne s * massPart 2 k₁ k₃ a u ρ =
      selfF s (electronDen 1 k₃) * massPart 2 k₁ k₃ a u ρ +
        selfB s (electronDen 1 k₃) * electronLine 1 k₁ k₃ a u ρ := by
  have h := selfEnergy_eq hs h₃ (gammaE (a 0) * lineProp k₁ * gammaE (a 1))
    (gammaE (a 2) * pauliE 1 u ρ)
  have e1 : ∀ l ν, lineWord (dressed (segment k₁ k₃) l ν 2 2) a u ρ =
      trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) * (lineProp k₃ *
        (gammaE ν * lineProp (k₃ + l) * gammaE ν) * lineProp k₃) *
          (gammaE (a 2) * pauliE 1 u ρ)) := fun l ν => by
    simp [lineWord, dressed, bare, segment, mul_assoc]
  have e2 : massPart 2 k₁ k₃ a u ρ = trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) *
      (lineProp k₃ * lineProp k₃) * (gammaE (a 2) * pauliE 1 u ρ)) := by
    simp [massPart, lineWord, bare, segment, mul_assoc]
  have e3 : electronLine 1 k₁ k₃ a u ρ = trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) *
      lineProp k₃ * (gammaE (a 2) * pauliE 1 u ρ)) := by
    simp only [electronLine_eq, mul_assoc]
  simp only [chordLine, e1]
  rw [e2, e3]
  exact h

/-- The line with the first inner segment left out. -/
noncomputable def cutOne (k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  trace (gammaE (a 0) * gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)

/-- The line with the second inner segment left out. -/
noncomputable def cutTwo (k₁ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) * gammaE (a 2) * pauliE 1 u ρ)

theorem massPart_one {k₁ : E4} (h₁ : k₁ ≠ 0) (k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    massPart 1 k₁ k₃ a u ρ = (electronDen 1 k₁)⁻¹ *
      (2 * electronLine 1 k₁ k₃ a u ρ - cutOne k₃ a u ρ) := by
  have e2 : massPart 1 k₁ k₃ a u ρ = trace (gammaE (a 0) * (lineProp k₁ * lineProp k₁) *
      gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ) := by
    simp [massPart, lineWord, bare, segment]
  rw [e2, lineProp_sq h₁, electronLine_eq, cutOne]
  simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, mul_sub, sub_mul, trace_sub,
    mul_one]

theorem massPart_two (k₁ : E4) {k₃ : E4} (h₃ : k₃ ≠ 0) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    massPart 2 k₁ k₃ a u ρ = (electronDen 1 k₃)⁻¹ *
      (2 * electronLine 1 k₁ k₃ a u ρ - cutTwo k₁ a u ρ) := by
  have e2 : massPart 2 k₁ k₃ a u ρ = trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) *
      (lineProp k₃ * lineProp k₃) * gammaE (a 2) * pauliE 1 u ρ) := by
    simp [massPart, lineWord, bare, segment]
  rw [e2, lineProp_sq h₃, electronLine_eq, cutTwo]
  simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, mul_sub, sub_mul, trace_sub,
    mul_one]

/-! ### The size of the two coefficients -/

/-- `|exp z - 1| ≤ |z|` in the left half plane. -/
theorem norm_exp_sub_one_le_of_re {z : ℂ} (hz : z.re ≤ 0) : ‖cexp z - 1‖ ≤ ‖z‖ := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => cexp (t * z))
      (cexp (t * z) * z) (Icc 0 1) t := fun t _ => by
    have h : HasDerivAt (fun w : ℂ => cexp (w * z)) (cexp ((t : ℂ) * z) * z) (t : ℂ) := by
      simpa using ((hasDerivAt_id' (t : ℂ)).mul_const z).cexp
    exact h.comp_ofReal.hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd (C := ‖z‖) fun t ht => by
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.1 hz))
  simpa using h

section Sizes

variable {s : ℝ} {D : ℂ}

private theorem phase_sub_le (hs : 0 < s) (hD : 0 ≤ D.re) {b : ℝ} (hb : 0 < b) :
    ‖cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1‖ ≤ s * ‖D‖ := by
  have h0 : 0 ≤ b * s / (s + b) := by positivity
  have h1 : b * s / (s + b) ≤ s := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos hs hs]
  refine (norm_exp_sub_one_le_of_re ?_).trans ?_
  · rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]
    nlinarith [mul_nonneg h0 hD]
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private theorem phase_sub_le_two (hs : 0 < s) (hD : 0 ≤ D.re) {b : ℝ} (hb : 0 < b) :
    ‖cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [norm_selfPhase hs hD hb]

private theorem exp_weight_le (hs : 0 < s) {b : ℝ} (hb : 0 < b) :
    Real.exp (-(b ^ 2 / (s + b))) ≤ 1 := by
  have : 0 ≤ b ^ 2 / (s + b) := by positivity
  exact Real.exp_le_one_iff.2 (by linarith)

private theorem selfF_aux (hs : 0 < s) {K : ℝ}
    (h : ∀ b : ℝ, 0 < b → ‖cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1‖ ≤ K) :
    ‖selfF s D‖ ≤ K / s := by
  have hb : ‖∫ b in Ioi (0 : ℝ), (((2 * s + 4 * b) / (s + b) ^ 3 *
      Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) * (cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1)‖ ≤
      ∫ b in Ioi (0 : ℝ), 4 * K * (1 / (s + b) ^ 2) := by
    refine norm_integral_le_of_norm_le ((square_integral hs).1.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ 4 * (1 / (s + b) ^ 2) * 1 * K := by
          refine mul_le_mul (mul_le_mul (weight_mass hs hb) (exp_weight_le hs hb)
            (Real.exp_pos _).le (by positivity)) (h b hb) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [integral_const_mul, (square_integral hs).2] at hb
  rw [selfF, norm_mul]
  have : ‖(-(1 / 4) : ℂ)‖ = 1 / 4 := by norm_num
  rw [this]
  calc _ ≤ 1 / 4 * (4 * K * (1 / s)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

theorem selfF_le (hs : 0 < s) (hD : 0 ≤ D.re) : ‖selfF s D‖ ≤ min (2 / s) ‖D‖ := by
  refine le_min (selfF_aux hs fun b hb => phase_sub_le_two hs hD hb) ?_
  refine (selfF_aux hs (K := s * ‖D‖) fun b hb => phase_sub_le hs hD hb).trans
    (le_of_eq ?_)
  field_simp

private theorem selfB_aux (hs : 0 < s) {g : ℝ → ℂ} {K L : ℝ}
    (h : ∀ b : ℝ, 0 < b → ‖g b‖ ≤ K + L * (s + b)) :
    ‖-(1 / 2) * ∫ b in Ioi (0 : ℝ), ((s / (s + b) ^ 3 : ℝ) : ℂ) * g b‖ ≤ K / (4 * s) + L / 2 := by
  have i3 := (cube_integral hs).1.const_mul (s * K)
  have i2 := (square_integral hs).1.const_mul (s * L)
  have hb : ‖∫ b in Ioi (0 : ℝ), ((s / (s + b) ^ 3 : ℝ) : ℂ) * g b‖ ≤
      ∫ b in Ioi (0 : ℝ), (s * K * (1 / (s + b) ^ 3) + s * L * (1 / (s + b) ^ 2)) := by
    refine norm_integral_le_of_norm_le (i3.add i2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
    have hu : 0 < s + b := add_pos hs hb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ s / (s + b) ^ 3 * (K + L * (s + b)) :=
          mul_le_mul_of_nonneg_left (h b hb) (by positivity)
      _ = _ := by field_simp
  rw [integral_add i3 i2, integral_const_mul, integral_const_mul, (square_integral hs).2,
    (cube_integral hs).2] at hb
  have : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, this]
  calc _ ≤ 1 / 2 * (s * K * (1 / (2 * s ^ 2)) + s * L * (1 / s)) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by field_simp; ring

theorem selfB_le (hs : 0 < s) (hD : 0 ≤ D.re) : ‖selfB s D‖ ≤ 1 / (4 * s) := by
  rw [selfB_eq]
  refine (selfB_aux hs (K := 1) (L := 0) fun b hb => ?_).trans_eq (by simp)
  rw [zero_mul, add_zero]
  exact norm_selfExp hs hD hb

/-- The second coefficient without its leading term for small `s`. -/
theorem selfB_add_le (hs : 0 < s) (hD : 0 ≤ D.re) :
    ‖selfB s D + 1 / (4 * s)‖ ≤ √‖D‖ / (2 * √s) + 1 / 2 := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have w3 : Measurable fun b : ℝ => s / (s + b) ^ 3 := by fun_prop
  have i1 := weight_integrable hs hD w3 fun b hb => weight_third hs hb
  have i3 : IntegrableOn (fun b : ℝ => ((s / (s + b) ^ 3 : ℝ) : ℂ)) (Ioi 0) := by
    refine ((cube_integral hs).1.const_mul s).ofReal.congr (Filter.Eventually.of_forall fun b => ?_)
    show ((s * (1 / (s + b) ^ 3) : ℝ) : ℂ) = _
    rw [mul_one_div]
  have v3 : ∫ b in Ioi (0 : ℝ), ((s / (s + b) ^ 3 : ℝ) : ℂ) = 1 / (2 * s) := by
    have : ∀ b : ℝ, s / (s + b) ^ 3 = s * (1 / (s + b) ^ 3) := fun b => by rw [mul_one_div]
    rw [integral_complex_ofReal]
    simp only [this]
    rw [integral_const_mul, (cube_integral hs).2]
    push_cast; field_simp
  have e : selfB s D + 1 / (4 * s) = -(1 / 2) * ∫ b in Ioi (0 : ℝ),
      ((s / (s + b) ^ 3 : ℝ) : ℂ) * (selfExp s D b - 1) := by
    simp only [mul_sub, mul_one]
    rw [integral_sub i1 i3, v3, selfB_eq]
    field_simp
    ring
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  rw [e]
  refine (selfB_aux hs (K := 2 * (√s * √‖D‖)) (L := 1)
    fun b hb => ?_).trans (le_of_eq ?_)
  · have hz : 0 ≤ b ^ 2 / (s + b) := by positivity
    have hz1 : b ^ 2 / (s + b) ≤ s + b := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos hs hb]
    have p1 : ‖((Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) - 1‖ ≤ s + b := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [Real.add_one_le_exp (-(b ^ 2 / (s + b))), exp_weight_le hs hb]
    have p2 : ‖cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1‖ ≤ 2 * (√s * √‖D‖) := by
      rw [← Real.sqrt_mul hs.le]
      have q1 := phase_sub_le hs hD hb
      have q2 := phase_sub_le_two hs hD hb
      have q3 : 0 ≤ s * ‖D‖ := by positivity
      have q4 := Real.sqrt_nonneg (s * ‖D‖)
      have q5 := Real.sq_sqrt q3
      rcases le_total (√(s * ‖D‖)) 1 with hh | hh <;> nlinarith
    have e2 : selfExp s D b - 1 = (Real.exp (-(b ^ 2 / (s + b))) : ℂ) *
        (cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1) +
          ((Real.exp (-(b ^ 2 / (s + b))) : ℂ) - 1) := by
      rw [selfExp]; ring
    rw [e2, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ p1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_weight_le hs hb)).trans p2
  · have h2 : s = √s * √s := (Real.mul_self_sqrt hs.le).symm
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    nth_rewrite 3 [h2]
    ring

end Sizes

end QED.FourLoop.OpenPhoton

end
