/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Density
public import QED.FourLoop.SetFour.OpenPhotonSelf
public import QED.FourLoop.SetFour.OpenSoft
import QED.DimReg.OneLoopBridgeNum
import QED.FourLoop.SetFour.LoopGaussB

/-!
# Group IV(c): the subtracted terms as integrals over the momentum of the inner photon

At a fixed parameter `s` of the inner photon the subtracted terms are integrals over its momentum
`r` with the weight `exp (-s r²)`. They are the densities of `Density.lean`.

* `self_mean`: the self-energy on the mass shell;
* `vertex_mean`: the vertex at external momentum zero;
* `square_mean`: the square of the line on the mass shell, `shellLine`;
* `tadpole`: the integral of `(r² + 1)⁻³` is `π² / 2`.
-/

@[expose] public section

open MeasureTheory Matrix Set
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton

namespace QED.FourLoop.LoopC

variable {s : ℝ}

/-- The line `(p + r)² + 1` on the mass shell. -/
noncomputable def shellLine (r : E4) : ℂ := (sqE r : ℂ) - 2 * Complex.I * r 0

theorem shellLine_neg (r : E4) : shellLine (-r) = electronDen 1 r := by
  simp [shellLine, electronDen, sqE]

private theorem sqE_neg (r : E4) : sqE (-r) = sqE r := by simp [sqE]

/-! ### The electron on the mass shell -/

theorem square_mean (hs : 0 < s) :
    Integrable (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) * (shellLine r)⁻¹ ^ 2) ∧
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ r : E4, (Real.exp (-(s * sqE r)) : ℂ) * (shellLine r)⁻¹ ^ 2 =
      squareOne s := by
  obtain ⟨h1, h2⟩ := soft_square hs
  have e (l : E4) : (Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l) ^ 2)⁻¹ =
      (Real.exp (-(s * sqE (-l))) : ℂ) * (shellLine (-l))⁻¹ ^ 2 := by
    rw [shellLine_neg, sqE_neg, inv_pow]
  simp only [e] at h1 h2
  rw [integral_neg_eq_self
    (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) * (shellLine r)⁻¹ ^ 2) volume] at h2
  refine ⟨by simpa only [neg_neg] using h1.comp_neg, h2.trans ?_⟩
  simp only [squareOne, shellExp]
  push_cast
  ring

theorem self_mean (hs : 0 < s) (X Y : Mat) :
    Integrable (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) * ((shellLine r)⁻¹ *
      ∑ ν, trace (X * (gammaE ν * numE 1 (restE 1 + castE r) * gammaE ν) * Y))) ∧
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ r : E4, (Real.exp (-(s * sqE r)) : ℂ) * ((shellLine r)⁻¹ *
      ∑ ν, trace (X * (gammaE ν * numE 1 (restE 1 + castE r) * gammaE ν) * Y)) =
    selfOne s * trace (X * Y) + selfShell s * trace (X * slashE (restE 1) * Y) := by
  set F : E4 → ℂ := fun r => (Real.exp (-(s * sqE r)) : ℂ) * ((shellLine r)⁻¹ *
      ∑ ν, trace (X * (gammaE ν * numE 1 (restE 1 + castE r) * gammaE ν) * Y)) with hF
  have e (l : E4) : (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, trace (X * (gammaE ν * lineProp (0 + l) * gammaE ν) * Y) = F (-l) := by
    have h1 : restE 1 + castE (-l) = restE 1 - castE l := by
      funext i; simp [castE, sub_eq_add_neg]
    simp only [hF, shellLine_neg, sqE_neg, h1, zero_add, lineProp, mul_smul_comm, smul_mul_assoc,
      trace_smul, smul_eq_mul, Finset.mul_sum]
  have hi : Integrable fun l : E4 => F (-l) := by
    have i0 := (inner_zero hs 0).1
    have i1 := fun μ => (inner_one hs 0 μ).1
    refine ((i0.const_mul (-4 * trace (X * Y) - 2 * trace (X * slashE (electronMom 0) * Y))).add
      (integrable_finsetSum Finset.univ fun μ _ =>
        (i1 μ).const_mul (2 * trace (X * gammaE μ * Y)))).congr (.of_forall fun l => ?_)
    simp only [Pi.add_apply]
    rw [← e, trace_insert, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun μ _ => by ring
  have h := selfEnergy_word hs 0 X Y
  simp only [e] at h
  rw [integral_neg_eq_self F volume] at h
  refine ⟨by simpa only [neg_neg] using hi.comp_neg, h.trans ?_⟩
  have d0 : electronDen 1 0 = 0 := by simp [electronDen, sqE]
  have m0 : electronMom 0 = restE 1 := by funext i; simp [electronMom, castE]
  have hf : selfF s 0 = 0 := by simp [selfF]
  have hb : selfB s 0 = selfShell s := by
    simp only [selfB, mul_zero, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal, selfShell]
    simp only [shellExp]
    push_cast
    ring
  rw [d0, m0, hf, hb, massOne_split hs, mul_add X, mul_one, add_mul X, trace_add]
  push_cast
  ring

/-! ### Radial integrals in four dimensions -/

theorem integral_sqE (h : ℝ → ℝ) :
    ∫ r : E4, h (sqE r) = Real.pi ^ 2 * ∫ t in Ioi (0 : ℝ), t * h t := by
  have e := QED.DimReg.OneLoopBridgeNum.integral_radial (D := 4) (by norm_num) h
  have h2 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [h2, h1, Real.Gamma_two, div_one, Real.rpow_one, smul_eq_mul, Real.rpow_two] at e
  exact e

theorem tadpole : Integrable (fun r : E4 => (sqE r + 1)⁻¹ ^ 3) ∧
    ∫ r : E4, (sqE r + 1)⁻¹ ^ 3 = Real.pi ^ 2 / 2 := by
  have h : ∫ r : E4, (sqE r + 1)⁻¹ ^ 3 = Real.pi ^ 2 / 2 := by
    rw [integral_sqE fun t => (t + 1)⁻¹ ^ 3, div_eq_mul_one_div, ← integral_weightOne.2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hu : 1 + t ≠ 0 := by positivity
    have hu' : t + 1 ≠ 0 := by positivity
    simp only [weightOne, gap]
    field_simp
    ring
  refine ⟨?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h
  have := Real.pi_pos
  exact absurd h (by positivity)

/-- A bounded function under the Gaussian. -/
private theorem integrable_bounded (hs : 0 < s) {f : E4 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ r, |f r| ≤ C) : Integrable fun r : E4 => Real.exp (-(s * sqE r)) * f r := by
  have h := (LoopB.integrable_gaussE hs).mul_bdd (c := C) hf.aestronglyMeasurable
    (.of_forall hC)
  exact h.congr (.of_forall fun r => by simp only [LoopB.gaussE, neg_mul])

/-! ### The vertex at external momentum zero -/

/-- The vertex between two numerators and the ends of the inner photon. -/
theorem sum_vertex_num (w : Fin 4 → ℂ) (r : E4) :
    ∑ ν, gammaE ν * numE 1 (castE r) * slashE w * numE 1 (castE r) * gammaE ν =
      (2 * (1 + (sqE r : ℂ))) • slashE w - (8 * ∑ μ, w μ * r μ) • (1 : Mat) -
        (4 * ∑ μ, w μ * r μ) • slashE (castE r) := by
  set d : ℂ := ∑ μ, w μ * r μ with hd
  set R := slashE (castE r)
  set W := slashE w
  have hR : R * R = (-(sqE r : ℂ)) • (1 : Mat) := by
    rw [Word.slashE_sq]
    simp [castE, sqE]
  have hW : R * W = (-2 * d) • (1 : Mat) - W * R := by
    refine eq_sub_of_add_eq ?_
    have e : R * W + W * R = ∑ μ, w μ • (gammaE μ * R + R * gammaE μ) := by
      simp only [W, slashE, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        smul_add, Finset.sum_add_distrib]
      exact add_comm _ _
    rw [e]
    simp only [R, Word.gammaE_slashE, smul_smul, ← Finset.sum_smul, hd, Finset.mul_sum, castE]
    congr 1
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hN : numE 1 (castE r) * W * numE 1 (castE r) =
      (1 + (sqE r : ℂ)) • W + (2 * d) • (1 : Mat) - (2 * d) • R := by
    have h3 : R * W * R = (-2 * d) • R + (sqE r : ℂ) • W := by
      rw [hW, sub_mul, mul_assoc W, hR]
      simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      module
    have h4 : numE 1 (castE r) * W * numE 1 (castE r) = W - R * W - W * R + R * W * R := by
      simp only [numE, Complex.ofReal_one, one_smul]
      noncomm_ring
    rw [h4, h3, hW]
    module
  have h1 : ∑ ν, gammaE ν * gammaE ν = -((4 : ℂ) • (1 : Mat)) := by
    simp only [gammaE_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have h2 (ν : Fin 4) : gammaE ν * numE 1 (castE r) * W * numE 1 (castE r) * gammaE ν =
      (1 + (sqE r : ℂ)) • (gammaE ν * W * gammaE ν) + (2 * d) • (gammaE ν * gammaE ν) -
        (2 * d) • (gammaE ν * R * gammaE ν) := by
    have : gammaE ν * numE 1 (castE r) * W * numE 1 (castE r) * gammaE ν =
        gammaE ν * (numE 1 (castE r) * W * numE 1 (castE r)) * gammaE ν := by
      simp only [Matrix.mul_assoc]
    rw [this, hN]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, h1]
  rw [sum_sandwich_slash, sum_sandwich_slash]
  module

private theorem coord_le (r : E4) (μ : Fin 4) : |r μ| ≤ sqE r + 1 := by
  have h := sq_le_sqE r μ
  nlinarith [sq_abs (r μ), sq_nonneg (|r μ| - 1), abs_nonneg (r μ)]

private theorem coord_mul_le (r : E4) (μ κ : Fin 4) : |r μ * r κ| ≤ sqE r := by
  have h1 := sq_le_sqE r μ
  have h2 := sq_le_sqE r κ
  rw [abs_mul]
  nlinarith [sq_abs (r μ), sq_abs (r κ), sq_nonneg (|r μ| - |r κ|)]

theorem vertex_mean (hs : 0 < s) (w : Fin 4 → ℂ) (X Y : Mat) :
    Integrable (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) * (((sqE r : ℂ) + 1)⁻¹ ^ 2 *
      ∑ ν, trace (X * (gammaE ν * numE 1 (castE r) * slashE w * numE 1 (castE r) * gammaE ν) *
        Y))) ∧
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ r : E4, (Real.exp (-(s * sqE r)) : ℂ) *
      (((sqE r : ℂ) + 1)⁻¹ ^ 2 *
        ∑ ν, trace (X * (gammaE ν * numE 1 (castE r) * slashE w * numE 1 (castE r) * gammaE ν) *
          Y)) = vertexOne s * trace (X * slashE w * Y) := by
  have q0 (r : E4) : 0 ≤ sqE r := sqE_nonneg r
  -- the weight of the two lines
  let g : ℝ → ℝ := fun q => Real.exp (-(s * q)) * ((q + 1) ^ 2)⁻¹
  have hm : Measurable sqE := continuous_sqE.measurable
  have bd {f : E4 → ℝ} (hf : Measurable f) (h : ∀ r, |f r| ≤ 2 * (sqE r + 1) ^ 2) :
      Integrable fun r : E4 => g (sqE r) * f r := by
    refine (integrable_bounded hs (f := fun r => ((sqE r + 1) ^ 2)⁻¹ * f r) (by fun_prop) (C := 2)
      fun r => ?_).congr (.of_forall fun r => by simp only [g]; ring)
    have := q0 r
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((sqE r + 1) ^ 2)⁻¹), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
    exact h r
  have i0 : Integrable fun r : E4 => g (sqE r) * (2 * (1 + sqE r)) := bd (by fun_prop) fun r => by
    have := q0 r
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have i1 (μ : Fin 4) : Integrable fun r : E4 => g (sqE r) * r μ := bd (by fun_prop) fun r => by
    have := q0 r
    have := coord_le r μ
    nlinarith
  have i2 (μ κ : Fin 4) : Integrable fun r : E4 => g (sqE r) * (r μ * r κ) :=
    bd (by fun_prop) fun r => by
      have := q0 r
      have := coord_mul_le r μ κ
      nlinarith
  have iq : Integrable fun r : E4 => g (sqE r) * sqE r := bd hm fun r => by
    have := q0 r
    rw [abs_of_nonneg this]; nlinarith
  -- the first and second moments
  have j1 (μ : Fin 4) : ∫ r : E4, g (sqE r) * r μ = 0 := by
    have h := integral_neg_eq_self (fun r : E4 => g (sqE r) * r μ) volume
    simp only [sqE_neg, Pi.neg_apply, mul_neg, integral_neg] at h
    linarith
  have j2 (μ κ : Fin 4) : ∫ r : E4, g (sqE r) * (r μ * r κ) =
      if μ = κ then (∫ r : E4, g (sqE r) * sqE r) / 4 else 0 := by
    split_ifs with h
    · subst h
      have e := QED.DimReg.OneLoopBridgeNum.integral_coord_sq_smul_radial (D := 4) g
        (iq.congr (.of_forall fun r => mul_comm _ _)) μ
      simp only [smul_eq_mul] at e
      have e1 (r : E4) : g (sqE r) * (r μ * r μ) = r μ ^ 2 * g (∑ j, r j ^ 2) := by
        rw [sqE]; ring
      have e2 (r : E4) : g (sqE r) * sqE r = (∑ j, r j ^ 2) * g (∑ j, r j ^ 2) := by
        rw [sqE]; ring
      simp only [e1, e2, e]
      push_cast
      ring
    · have e := QED.DimReg.OneLoopBridgeNum.integral_coord_mul_coord_smul_radial (D := 4) g h
      refine (integral_congr_ae (.of_forall fun r => ?_)).trans e
      simp only [smul_eq_mul, sqE]
      ring
  -- the integrand as a combination of the moments
  set T := trace (X * slashE w * Y) with hT
  have key (r : E4) : (Real.exp (-(s * sqE r)) : ℂ) * (((sqE r : ℂ) + 1)⁻¹ ^ 2 *
      ∑ ν, trace (X * (gammaE ν * numE 1 (castE r) * slashE w * numE 1 (castE r) * gammaE ν) *
        Y)) = ((g (sqE r) * (2 * (1 + sqE r)) : ℝ) : ℂ) * T -
      ∑ μ, ((g (sqE r) * r μ : ℝ) : ℂ) * (8 * w μ * trace (X * Y)) -
      ∑ μ, ∑ κ, ((g (sqE r) * (r μ * r κ) : ℝ) : ℂ) * (4 * w μ * trace (X * gammaE κ * Y)) := by
    have h1 : ∑ ν, trace (X * (gammaE ν * numE 1 (castE r) * slashE w * numE 1 (castE r) *
        gammaE ν) * Y) = 2 * (1 + (sqE r : ℂ)) * T - 8 * (∑ μ, w μ * r μ) * trace (X * Y) -
          4 * (∑ μ, w μ * r μ) * ∑ κ, (r κ : ℂ) * trace (X * gammaE κ * Y) := by
      rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_vertex_num]
      have h2 : trace (X * slashE (castE r) * Y) = ∑ κ, (r κ : ℂ) * trace (X * gammaE κ * Y) := by
        simp only [slashE, castE, Finset.mul_sum, Finset.sum_mul, trace_sum, mul_smul_comm,
          smul_mul_assoc, trace_smul, smul_eq_mul]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, trace_sub, trace_smul,
        smul_eq_mul, h2, hT]
    have h3 : ∑ μ, ∑ κ, ((g (sqE r) * (r μ * r κ) : ℝ) : ℂ) *
        (4 * w μ * trace (X * gammaE κ * Y)) = (g (sqE r) : ℂ) * (4 * (∑ μ, w μ * r μ) *
          ∑ κ, (r κ : ℂ) * trace (X * gammaE κ * Y)) := by
      rw [mul_assoc (4 : ℂ), Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun κ _ => ?_
      push_cast; ring
    have h4 : ∑ μ, ((g (sqE r) * r μ : ℝ) : ℂ) * (8 * w μ * trace (X * Y)) =
        (g (sqE r) : ℂ) * (8 * (∑ μ, w μ * r μ) * trace (X * Y)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      push_cast; ring
    rw [h1, h3, h4, inv_pow]
    simp only [g]
    push_cast
    ring
  have k0 : Integrable fun r : E4 => ((g (sqE r) * (2 * (1 + sqE r)) : ℝ) : ℂ) * T :=
    i0.ofReal.mul_const T
  have k1 : Integrable fun r : E4 =>
      ∑ μ, ((g (sqE r) * r μ : ℝ) : ℂ) * (8 * w μ * trace (X * Y)) :=
    integrable_finsetSum _ fun μ _ => (i1 μ).ofReal.mul_const _
  have k2' (μ : Fin 4) : Integrable fun r : E4 => ∑ κ, ((g (sqE r) * (r μ * r κ) : ℝ) : ℂ) *
      (4 * w μ * trace (X * gammaE κ * Y)) :=
    integrable_finsetSum _ fun κ _ => (i2 μ κ).ofReal.mul_const _
  have k2 := integrable_finsetSum Finset.univ fun μ _ => k2' μ
  have k3 := k0.sub k1
  simp only [Pi.sub_def] at k3
  simp only [key]
  refine ⟨k3.sub k2, ?_⟩
  rw [integral_sub k3 k2, integral_sub k0 k1,
    integral_finsetSum _ fun μ _ => (i1 μ).ofReal.mul_const _,
    integral_finsetSum _ fun μ _ => k2' μ]
  have c (f : E4 → ℝ) : ∫ r, (f r : ℂ) = ((∫ r, f r : ℝ) : ℂ) := integral_ofReal
  have v2 (μ : Fin 4) : ∫ r : E4, ∑ κ, ((g (sqE r) * (r μ * r κ) : ℝ) : ℂ) *
      (4 * w μ * trace (X * gammaE κ * Y)) =
        ((∫ r : E4, g (sqE r) * sqE r : ℝ) : ℂ) * (w μ * trace (X * gammaE μ * Y)) := by
    rw [integral_finsetSum _ fun κ _ => (i2 μ κ).ofReal.mul_const _]
    simp only [integral_mul_const, c, j2]
    rw [Finset.sum_eq_single μ (fun κ _ hκ => by rw [ite_eq_right hκ.symm]; simp) (by simp),
      ite_eq_left rfl]
    push_cast
    ring
  have hTs : ∑ μ, w μ * trace (X * gammaE μ * Y) = T := by
    simp only [hT, slashE, Finset.mul_sum, Finset.sum_mul, trace_sum, mul_smul_comm,
      smul_mul_assoc, trace_smul, smul_eq_mul]
  simp only [v2, integral_mul_const, c, j1, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
    sub_zero]
  rw [← Finset.mul_sum, hTs, ← sub_mul, ← Complex.ofReal_sub, ← integral_sub i0 iq]
  have e : ∫ r : E4, (g (sqE r) * (2 * (1 + sqE r)) - g (sqE r) * sqE r) =
      Real.pi ^ 2 * (4 * vertexOne s) := by
    rw [integral_sqE fun q => g q * (2 * (1 + q)) - g q * q, vertexOne, mul_div_cancel₀ _
      (four_ne_zero' ℝ)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hu : 1 + t ≠ 0 := by positivity
    have hu' : t + 1 ≠ 0 := by positivity
    simp only [g]
    field_simp
    ring
  rw [e]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

end QED.FourLoop.LoopC

end
