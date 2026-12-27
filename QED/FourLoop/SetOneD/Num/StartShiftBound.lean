/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartShiftMarks
import all QED.FourLoop.SetOneD.Num.StartShiftLines
import QED.FourLoop.SetOneD.ElectronMassRatio
import QED.ThreeLoopE.SetEY2bFix
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The integrals of the weights of the inner loops below four dimensions

The function `markTotal` of `InnerWeight.lean` is the integral over three lines of the weights of
crossed photons, of nested photons and of the subtraction of the inner self-energy. For
`11 / 3 < d < 4` each of the three is integrable over the lines and, with the factor
`exp (-(a + b))`, over the photon parameters.

* `crossed_integrable`, `crossed_photons`: crossed photons, over the lines and over the photons;
* `nested_photons`: nested photons;
* `subMark_integral`: the subtraction, with its value;
* `markTotal_eq`: `markTotal` as the sum of the three parts.
-/

public section

open MeasureTheory Set Real
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.OneFix
open QED.ChainProof.SetEThree
open QED.FourLoop.QuenchedLoop.Electron QED.FourLoop.Nested

namespace QED.FourLoop.QuenchedLoop.Num

open QED.FourLoop.QuenchedLoop.Num.Inner

variable {d a b : ℝ}

/-! ### Powers -/

/-- A product of functions of the three lines. -/
private theorem integral_three {f g h : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0)) :
    IntegrableOn (fun x : Fin 3 → ℝ => f (x 0) * g (x 1) * h (x 2)) (posT 3) ∧
      ∫ x in posT 3, f (x 0) * g (x 1) * h (x 2) =
        (∫ t in Ioi 0, f t) * (∫ t in Ioi 0, g t) * ∫ t in Ioi 0, h t := by
  have e : (volume : Measure (Fin 3 → ℝ)).restrict (posT 3) =
      Measure.pi fun _ => volume.restrict (Ioi 0) := by
    rw [← orth_eq, orth, volume_pi, Measure.restrict_pi_pi]
  have h1 : (fun x : Fin 3 → ℝ => ∏ i, (![f, g, h] i) (x i)) =
      fun x => f (x 0) * g (x 1) * h (x 2) := by
    funext x; simp [Fin.prod_univ_three]
  rw [IntegrableOn, e, ← h1]
  refine ⟨Integrable.fintype_prod fun i => ?_, ?_⟩
  · fin_cases i
    exacts [hf, hg, hh]
  · rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 => volume.restrict (Ioi (0 : ℝ)))
      (fun i => ![f, g, h] i)]
    simp [Fin.prod_univ_three]

private theorem power_split {P Q y U α β γ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hy : 0 < y)
    (h1 : P * Q ≤ U) (h2 : y * P ≤ U) (h3 : y * Q ≤ U) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    U ^ (-(α + β + γ)) ≤ P ^ (-(α + β)) * y ^ (-(β + γ)) * Q ^ (-(α + γ)) := by
  have hU : 0 < U := (mul_pos hP hQ).trans_le h1
  have k1 := rpow_le_rpow_of_nonpos (mul_pos hP hQ) h1 (show -α ≤ 0 by linarith)
  have k2 := rpow_le_rpow_of_nonpos (mul_pos hy hP) h2 (show -β ≤ 0 by linarith)
  have k3 := rpow_le_rpow_of_nonpos (mul_pos hy hQ) h3 (show -γ ≤ 0 by linarith)
  rw [mul_rpow hP.le hQ.le] at k1
  rw [mul_rpow hy.le hP.le] at k2
  rw [mul_rpow hy.le hQ.le] at k3
  calc U ^ (-(α + β + γ)) = U ^ (-α) * U ^ (-β) * U ^ (-γ) := by
        rw [← rpow_add hU, ← rpow_add hU]; congr 1; ring
    _ ≤ (P ^ (-α) * Q ^ (-α)) * (y ^ (-β) * P ^ (-β)) * (y ^ (-γ) * Q ^ (-γ)) := by gcongr
    _ = (P ^ (-α) * P ^ (-β)) * (y ^ (-β) * y ^ (-γ)) * (Q ^ (-α) * Q ^ (-γ)) := by ring
    _ = _ := by
        rw [← rpow_add hP, ← rpow_add hy, ← rpow_add hQ]
        simp only [neg_add]

/-- The majorant in the middle line. -/
private noncomputable def mid (d y : ℝ) : ℝ :=
  if y ≤ 1 then y ^ (-(d / 4)) else y ^ (-(d / 4 + 3 / 10))

private theorem mid_integrable (h3 : 11 / 3 < d) (h4 : d < 4) : IntegrableOn (mid d) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun y : ℝ => y ^ (-(d / 4))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    exact h.congr_fun (fun y hy => by rw [mid, ite_eq_left hy.2]) measurableSet_Ioc
  · have h : IntegrableOn (fun y : ℝ => y ^ (-(d / 4 + 3 / 10))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    exact h.congr_fun (fun y hy => by rw [mid, ite_eq_right (not_le.2 hy)]) measurableSet_Ioi

private theorem mid_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ mid d y := by
  unfold mid; split <;> positivity

/-- The factor `P⁻¹` with a negative power of the determinant of crossed photons. -/
private theorem inv_mul_le (h3 : 11 / 3 < d) {P Q y U : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hy : 0 < y) (h1 : P * Q ≤ U) (h2 : y * P ≤ U) (h5 : y * Q ≤ U) :
    P⁻¹ * U ^ (-(d / 2)) ≤ P ^ (-(d / 4 + 1)) * mid d y * Q ^ (-(d / 2)) +
      P ^ (-(d / 4 + 1)) * mid d y * Q ^ (-(d / 2 - 3 / 10)) := by
  have hm := mid_nonneg (d := d) hy
  have key : ∀ {c m : ℝ}, U ^ (-(d / 2)) ≤ P ^ (-(d / 4)) * m * c →
      P⁻¹ * U ^ (-(d / 2)) ≤ P ^ (-(d / 4 + 1)) * m * c := fun {c m} h => by
    calc _ ≤ P⁻¹ * (P ^ (-(d / 4)) * m * c) := by gcongr
      _ = _ := by rw [neg_add, rpow_add hP, rpow_neg_one]; ring
  rcases le_or_gt y 1 with h | h
  · have k := power_split hP hQ hy h1 h2 h5 (α := d / 4) (β := 0) (γ := d / 4) (by linarith) le_rfl
      (by linarith)
    rw [show d / 4 + 0 + d / 4 = d / 2 by ring, show d / 4 + d / 4 = d / 2 by ring, add_zero,
      zero_add] at k
    refine (key ?_).trans (le_add_of_nonneg_right (by positivity))
    rwa [mid, ite_eq_left h]
  · have k := power_split hP hQ hy h1 h2 h5 (α := d / 4 - 3 / 10) (β := 3 / 10) (γ := d / 4)
      (by linarith) (by norm_num) (by linarith)
    rw [show d / 4 - 3 / 10 + 3 / 10 + d / 4 = d / 2 by ring,
      show d / 4 - 3 / 10 + 3 / 10 = d / 4 by ring, show 3 / 10 + d / 4 = d / 4 + 3 / 10 by ring,
      show d / 4 - 3 / 10 + d / 4 = d / 2 - 3 / 10 by ring] at k
    refine (key ?_).trans (le_add_of_nonneg_left (by positivity))
    rwa [mid, ite_eq_right (not_le.2 h)]

/-! ### Crossed photons -/

/-- The bound of the weight of crossed photons. -/
private theorem crossedMark_le (h2 : 2 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b)
    {x : Fin 3 → ℝ} (hx : x ∈ posT 3) : |crossedMark d a b x| ≤
      55 * ((a + x 0)⁻¹ + (b + x 2)⁻¹) * crossedDet a b x ^ (-(d / 2)) := by
  have hU := crossedDet_pos ha hb hx
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 2
  have hP : 0 < a + x 0 := add_pos ha h0
  have hQ : 0 < b + x 2 := add_pos hb h5
  have eU : crossedDet a b x = (a + x 0) * (b + x 2) + x 1 * ((a + x 0) + (b + x 2)) := by
    rw [crossedDet]; ring
  rw [crossedMark, Inner.crossedWave, neg_div, ← mul_add, abs_mul,
    abs_of_pos (rpow_pos_of_pos hU _), mul_comm (_ ^ _ : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hU.le _)
  set U := crossedDet a b x
  generalize x 0 = u at *
  generalize x 1 = y at *
  generalize x 2 = v at *
  set S := a + b + u + v + y with hS
  have hS0 : 0 < S := by positivity
  have hSU : S / U ≤ (a + u)⁻¹ + (b + v)⁻¹ := by
    rw [div_le_iff₀ hU, eU, hS]
    have e : ((a + u)⁻¹ + (b + v)⁻¹) * ((a + u) * (b + v) + y * (a + u + (b + v))) =
        (a + u) + (b + v) + y * ((a + u) + (b + v)) ^ 2 / ((a + u) * (b + v)) := by
      field_simp
      ring
    rw [e]
    have : y ≤ y * ((a + u) + (b + v)) ^ 2 / ((a + u) * (b + v)) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_pos hP hQ
      gcongr
      nlinarith [sq_nonneg (a + u), sq_nonneg (b + v)]
    linarith
  have hd2 : (d - 2) ^ 2 ≤ 4 := by nlinarith
  have c1 : |d ^ 2 - 6 * d + 4| ≤ 5 := abs_le.2 ⟨by nlinarith [sq_nonneg (d - 3)], by nlinarith⟩
  have c2 : |d ^ 2 - 10 * d + 8| ≤ 17 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have t1 : |d / 2 * ((d - 2) ^ 2 * (a + b + u + v) + (d ^ 2 - 6 * d + 4) * y) / U| ≤
      10 * (S / U) := by
    rw [abs_div, abs_mul, abs_of_pos hU, abs_of_pos (show 0 < d / 2 by linarith), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hU.le
    have k : |(d - 2) ^ 2 * (a + b + u + v) + (d ^ 2 - 6 * d + 4) * y| ≤ 5 * S := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_nonneg (sq_nonneg (d - 2)),
        abs_of_pos (show 0 < a + b + u + v by positivity)]
      calc _ ≤ 5 * (a + b + u + v) + 5 * y := by gcongr; linarith
        _ = 5 * S := by rw [hS]; ring
    calc _ ≤ 2 * (5 * S) := mul_le_mul (by linarith) k (abs_nonneg _) (by norm_num)
      _ = 10 * S := by ring
  set c := a ^ 2 * (y + v) + b ^ 2 * (u + y) + (a + b) * (u * y + u * v + y * v) +
    a * b * (a + b + u + v)
  have hc0 : 0 ≤ c := by positivity
  have hc : c ≤ S * U := by
    rw [← sub_nonneg, eU, hS]
    simp only [c]
    ring_nf
    positivity
  have hm : a * b * y ≤ S * U := by
    rw [← sub_nonneg, eU, hS]
    ring_nf
    positivity
  have ht : u * y * v ≤ S * U := by
    rw [← sub_nonneg, eU, hS]
    ring_nf
    positivity
  have t2 : |-((d - 2) / 2) * ((d - 2) ^ 2 * c + (d ^ 2 - 10 * d + 8) * (a * b * y) +
      d * (d + 2) * (u * y * v)) / U ^ 2| ≤ 45 * (S / U) := by
    have k : |(d - 2) ^ 2 * c + (d ^ 2 - 10 * d + 8) * (a * b * y) +
        d * (d + 2) * (u * y * v)| ≤ 45 * (S * U) := by
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      rw [abs_mul, abs_mul _ (a * b * y), abs_mul _ (u * y * v), abs_of_nonneg (sq_nonneg (d - 2)),
        abs_of_nonneg hc0,
        abs_of_pos (show 0 < a * b * y by positivity),
        abs_of_pos (show 0 < u * y * v by positivity),
        abs_of_pos (show 0 < d * (d + 2) by nlinarith)]
      calc _ ≤ 4 * (S * U) + 17 * (S * U) + 24 * (S * U) := by gcongr; nlinarith
        _ = 45 * (S * U) := by ring
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (show 0 < (d - 2) / 2 by linarith),
      abs_of_pos (pow_pos hU 2), div_le_iff₀ (pow_pos hU 2)]
    calc _ ≤ 1 * (45 * (S * U)) := mul_le_mul (by linarith) k (abs_nonneg _) zero_le_one
      _ = _ := by field_simp
  calc _ ≤ 10 * (S / U) + 45 * (S / U) := (abs_add_le _ _).trans (add_le_add t1 t2)
    _ = 55 * (S / U) := by ring
    _ ≤ _ := by gcongr

theorem measurable_crossedMark (d : ℝ) : Measurable fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
    crossedMark d p.1.1 p.1.2 p.2 := by
  unfold crossedMark Inner.crossedWave crossedDet
  fun_prop

/-- One of the four summands of the majorant. -/
private noncomputable def slab (d p q a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (a + x 0) ^ (-p) * mid d (x 1) * (b + x 2) ^ (-q)

private theorem slab_bound (h3 : 11 / 3 < d) (h4 : d < 4) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → 0 < b → IntegrableOn (slab d p q a b) (posT 3) ∧
      ∫ x in posT 3, slab d p q a b x = K * (a ^ (1 - p) * b ^ (1 - q)) := by
  have hm := mid_integrable h3 h4
  have hJ : 0 ≤ ∫ y in Ioi 0, mid d y :=
    setIntegral_nonneg measurableSet_Ioi fun y hy => mid_nonneg hy
  have p0 : 0 < p - 1 := by linarith
  have q0 : 0 < q - 1 := by linarith
  refine ⟨(∫ y in Ioi 0, mid d y) / ((p - 1) * (q - 1)), by positivity, fun a b ha hb => ?_⟩
  obtain ⟨i1, e1⟩ := integral_shift hp ha
  obtain ⟨i2, e2⟩ := integral_shift hq hb
  obtain ⟨i, e⟩ := integral_three i1 hm i2
  refine ⟨i, e.trans ?_⟩
  rw [e1, e2]
  field_simp

/-- The sum of the four summands of the majorant. -/
private noncomputable def wall (d a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slab d (d / 4 + 1) (d / 2) a b x + slab d (d / 4 + 1) (d / 2 - 3 / 10) a b x +
    (slab d (d / 2) (d / 4 + 1) a b x + slab d (d / 2 - 3 / 10) (d / 4 + 1) a b x)

/-- The majorant of the weight of crossed photons, at one point. -/
private theorem crossed_point (h3 : 11 / 3 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b)
    {x : Fin 3 → ℝ} (hx : x ∈ posT 3) : ‖crossedMark d a b x‖ ≤
      55 * wall d a b x := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 2
  have hP : 0 < a + x 0 := add_pos ha h0
  have hQ : 0 < b + x 2 := add_pos hb h5
  have eU : crossedDet a b x = (a + x 0) * (b + x 2) + x 1 * ((a + x 0) + (b + x 2)) := by
    rw [crossedDet]; ring
  have k1 : (a + x 0) * (b + x 2) ≤ crossedDet a b x := by
    rw [eU]; exact le_add_of_nonneg_right (by positivity)
  have k2 : x 1 * (a + x 0) ≤ crossedDet a b x := by
    rw [eU]; linarith [mul_pos hP hQ, mul_pos h1 hQ]
  have k3 : x 1 * (b + x 2) ≤ crossedDet a b x := by
    rw [eU]; linarith [mul_pos hP hQ, mul_pos h1 hP]
  have m1 := inv_mul_le h3 hP hQ h1 k1 k2 k3
  have m2 := inv_mul_le h3 hQ hP h1 (by rwa [mul_comm]) k3 k2
  refine (crossedMark_le (by linarith) h4 ha hb hx).trans ?_
  rw [mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left ((add_le_add m1 m2).trans (le_of_eq ?_)) (by norm_num)
  simp only [wall, slab]
  ring

private theorem wall_integral {i₁ i₂ i₃ i₄ : ℝ}
    (h₁ : IntegrableOn (slab d (d / 4 + 1) (d / 2) a b) (posT 3) ∧
      ∫ x in posT 3, slab d (d / 4 + 1) (d / 2) a b x = i₁)
    (h₂ : IntegrableOn (slab d (d / 4 + 1) (d / 2 - 3 / 10) a b) (posT 3) ∧
      ∫ x in posT 3, slab d (d / 4 + 1) (d / 2 - 3 / 10) a b x = i₂)
    (h₃ : IntegrableOn (slab d (d / 2) (d / 4 + 1) a b) (posT 3) ∧
      ∫ x in posT 3, slab d (d / 2) (d / 4 + 1) a b x = i₃)
    (h₄ : IntegrableOn (slab d (d / 2 - 3 / 10) (d / 4 + 1) a b) (posT 3) ∧
      ∫ x in posT 3, slab d (d / 2 - 3 / 10) (d / 4 + 1) a b x = i₄) :
    IntegrableOn (wall d a b) (posT 3) ∧
      ∫ x in posT 3, wall d a b x = i₁ + i₂ + (i₃ + i₄) := by
  have e₁ := integral_add h₁.1 h₂.1
  have e₂ := integral_add h₃.1 h₄.1
  have e := integral_add (h₁.1.add h₂.1) (h₃.1.add h₄.1)
  simp only [Pi.add_apply] at e
  rw [e₁, e₂, h₁.2, h₂.2, h₃.2, h₄.2] at e
  exact ⟨(h₁.1.add h₂.1).add (h₃.1.add h₄.1), e⟩

private theorem measurable_crossed_line (d a b : ℝ) : Measurable (crossedMark d a b) := by
  unfold crossedMark Inner.crossedWave crossedDet
  fun_prop

/-- A measurable function with an integrable majorant on the lines. -/
private theorem bound_lines {f g : (Fin 3 → ℝ) → ℝ} {W : ℝ} (hf : Measurable f)
    (h : IntegrableOn g (posT 3) ∧ ∫ x in posT 3, g x = W)
    (hB : ∀ x ∈ posT 3, ‖f x‖ ≤ 55 * g x) :
    IntegrableOn f (posT 3) ∧ |∫ x in posT 3, f x| ≤ 55 * W := by
  have i' : IntegrableOn (fun x => 55 * g x) (posT 3) := h.1.const_mul 55
  have hB' : ∀ᵐ x ∂volume.restrict (posT 3), ‖f x‖ ≤ 55 * g x :=
    (ae_restrict_mem (measurableSet_posT 3)).mono hB
  have n := norm_integral_le_of_norm_le i' hB'
  rw [integral_const_mul, h.2, Real.norm_eq_abs] at n
  exact ⟨Integrable.mono' i' hf.aestronglyMeasurable hB', n⟩

private theorem crossed_wall (h3 : 11 / 3 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b) {W : ℝ}
    (h : IntegrableOn (wall d a b) (posT 3) ∧ ∫ x in posT 3, wall d a b x = W) :
    IntegrableOn (crossedMark d a b) (posT 3) ∧
      |∫ x in posT 3, crossedMark d a b x| ≤ 55 * W := by
  exact bound_lines (measurable_crossed_line d a b) h fun x hx => crossed_point h3 h4 ha hb hx

/-- **The weight of crossed photons is integrable over the lines.** The integral is bounded by
powers of the photon parameters above `-1`. -/
private theorem crossed_bound (h3 : 11 / 3 < d) (h4 : d < 4) : ∃ K₁ K₂ K₃ K₄ : ℝ,
    ∀ a b : ℝ, 0 < a → 0 < b → IntegrableOn (crossedMark d a b) (posT 3) ∧
      |∫ x in posT 3, crossedMark d a b x| ≤
        K₁ * (a ^ (-(d / 4)) * b ^ (1 - d / 2)) +
        K₂ * (a ^ (-(d / 4)) * b ^ (1 - d / 2 + 3 / 10)) +
        (K₃ * (a ^ (1 - d / 2) * b ^ (-(d / 4))) +
        K₄ * (a ^ (1 - d / 2 + 3 / 10) * b ^ (-(d / 4)))) := by
  obtain ⟨K₁, -, h₁⟩ := slab_bound h3 h4 (p := d / 4 + 1) (q := d / 2) (by linarith) (by linarith)
  obtain ⟨K₂, -, h₂⟩ := slab_bound h3 h4 (p := d / 4 + 1) (q := d / 2 - 3 / 10) (by linarith)
    (by linarith)
  obtain ⟨K₃, -, h₃⟩ := slab_bound h3 h4 (p := d / 2) (q := d / 4 + 1) (by linarith) (by linarith)
  obtain ⟨K₄, -, h₄⟩ := slab_bound h3 h4 (p := d / 2 - 3 / 10) (q := d / 4 + 1) (by linarith)
    (by linarith)
  refine ⟨55 * K₁, 55 * K₂, 55 * K₃, 55 * K₄, fun a b ha hb => ?_⟩
  have k := crossed_wall h3 h4 ha hb
    (wall_integral (h₁ a b ha hb) (h₂ a b ha hb) (h₃ a b ha hb) (h₄ a b ha hb))
  rw [show 1 - (d / 4 + 1) = -(d / 4) by ring,
    show 1 - (d / 2 - 3 / 10) = 1 - d / 2 + 3 / 10 by ring] at k
  exact ⟨k.1, k.2.trans (le_of_eq (by ring))⟩

/-! ### Over the photon parameters -/

/-- Powers above `-1` with the exponential are integrable over the photon parameters. -/
private theorem powers_photons {p q : ℝ} (hp : -1 < p) (hq : -1 < q) :
    IntegrableOn (fun t : ℝ × ℝ => exp (-(t.1 + t.2)) * (t.1 ^ p * t.2 ^ q)) quadrant := by
  have h {p : ℝ} (hp : -1 < p) : IntegrableOn (fun x : ℝ => exp (-x) * x ^ p) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := p + 1) (by linarith)
    simpa using this
  rw [IntegrableOn, quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (Integrable.mul_prod (h hp) (h hq)).congr (.of_forall fun t => ?_)
  simp only [neg_add, exp_add]
  ring

/-- **The integral of the weight of crossed photons is integrable over the photon
parameters**, with the exponential. -/
theorem crossed_photons (h3 : 11 / 3 < d) (h4 : d < 4) :
    IntegrableOn (fun t : ℝ × ℝ => exp (-(t.1 + t.2)) *
      ∫ x in posT 3, crossedMark d t.1 t.2 x) quadrant := by
  obtain ⟨K₁, K₂, K₃, K₄, hK⟩ := crossed_bound h3 h4
  have g := (((powers_photons (p := -(d / 4)) (q := 1 - d / 2) (by linarith)
    (by linarith)).const_mul K₁).add ((powers_photons (p := -(d / 4)) (q := 1 - d / 2 + 3 / 10)
      (by linarith) (by linarith)).const_mul K₂)).add
    (((powers_photons (p := 1 - d / 2) (q := -(d / 4)) (by linarith) (by linarith)).const_mul
      K₃).add ((powers_photons (p := 1 - d / 2 + 3 / 10) (q := -(d / 4)) (by linarith)
        (by linarith)).const_mul K₄))
  refine g.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · exact (by fun_prop : Measurable fun t : ℝ × ℝ => exp (-(t.1 + t.2))).mul
      (measurable_crossedMark d).stronglyMeasurable.integral_prod_right.measurable
  · filter_upwards [ae_restrict_mem quadrant_measurable] with t ht
    have h := (hK t.1 t.2 ht.1 ht.2).2
    rw [norm_mul, norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring

theorem crossed_integrable (h3 : 11 / 3 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedMark d a b) (posT 3) :=
  let ⟨_, _, _, _, hK⟩ := crossed_bound h3 h4
  (hK a b ha hb).1

/-- The integral of the weight of nested photons, as in `letterB_three`. -/
@[expose] noncomputable def ringTotal (d a b : ℝ) : ℝ :=
  ∫ β in posT 2, β 0 * ringMark d a b (β 0) (β 1)

/-- **The same for nested photons.** -/
theorem nested_photons (h2 : 2 < d) (h4 : d < 4) :
    IntegrableOn (fun t : ℝ × ℝ => exp (-(t.1 + t.2)) * ringTotal d t.1 t.2) quadrant := by
  refine ((powers_photons (p := 1 - d / 2) (q := 1 - d / 2) (by linarith) (by linarith)).const_mul
    (44 * (1 / (d / 2 - 1)) ^ 2)).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · have h : Measurable fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
        p.2 0 * ringMark d p.1.1 p.1.2 (p.2 0) (p.2 1) := by
      unfold ringMark ringDet
      fun_prop
    exact (by fun_prop : Measurable fun t : ℝ × ℝ => exp (-(t.1 + t.2))).mul
      h.stronglyMeasurable.integral_prod_right.measurable
  · filter_upwards [ae_restrict_mem quadrant_measurable] with t ht
    have h := (ringMark_integrable h2 h4 ht.1 ht.2).2
    rw [norm_mul, norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq ?_)
    ring

/-! ### The subtraction of the inner self-energy -/

private theorem merged_outer (x : Fin 3 → ℝ) : merged (q := 2) 2 0 x = ![x 0 + x 2, x 1] := by
  funext i
  fin_cases i
  · simp [merged]
  · simp [merged]; rfl

private theorem subMark_eq {w y : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hy : 0 < y) :
    w * subMark d a b w y =
      -(d ^ 2 / 2) * ((w * (a + w) ^ (-(d / 2 + 1))) *
        (d * (b + y) ^ (-(d / 2)) + (4 - 2 * d) * b * (b + y) ^ (-(d / 2 + 1)))) +
      -((d - 2) ^ 2 * (d + 2) / 2 * a * b) * (((a + w) ^ (-(d / 2 + 1)) -
        a * (a + w) ^ (-(d / 2 + 2))) * (b + y) ^ (-(d / 2 + 1))) := by
  have hP : 0 < a + w := add_pos ha hw
  have hQ : 0 < b + y := add_pos hb hy
  rw [subMark, subWave, neg_div, mul_rpow hP.le hQ.le]
  simp only [neg_add, rpow_add hP, rpow_add hQ, rpow_neg_one, rpow_neg hP.le 2, rpow_two]
  field_simp
  ring

/-- **The integral over the lines of the subtraction** of the inner self-energy. -/
theorem subMark_integral (h2 : 2 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : Fin 3 → ℝ => subMark d a b (x 0 + x 2) (x 1)) (posT 3) ∧
      ∫ x in posT 3, subMark d a b (x 0 + x 2) (x 1) =
        -(64 * (d - 1) ^ 2 / (d ^ 2 * (d - 2) ^ 2)) * (a ^ (1 - d / 2) * b ^ (1 - d / 2)) := by
  have A0 := light_int h2 ha
  obtain ⟨A1, A1'⟩ := integral_shift (s := d / 2 + 1) (by linarith) ha
  obtain ⟨A2, A2'⟩ := integral_shift (s := d / 2 + 2) (by linarith) ha
  obtain ⟨B0, B0'⟩ := integral_shift (s := d / 2) (by linarith) hb
  obtain ⟨B1, B1'⟩ := integral_shift (s := d / 2 + 1) (by linarith) hb
  have l : EqOn (fun w => w * light d a w) (fun w => w * (a + w) ^ (-(d / 2 + 1))) (Ioi 0) :=
    fun w hw => by
      have hP : 0 < a + w := add_pos ha hw
      simp only [light, neg_add, rpow_add hP, rpow_neg_one]
      ring
  have A0i := A0.1.congr_fun l measurableSet_Ioi
  have A0' := A0.2
  rw [setIntegral_congr_fun measurableSet_Ioi l] at A0'
  have Bi := (B0.const_mul d).add (B1.const_mul ((4 - 2 * d) * b))
  have Ai := A1.sub (A2.const_mul a)
  obtain ⟨i, e⟩ := Y2bFix.integral_prod A0i Bi (F := fun y => _) fun _ _ => rfl
  obtain ⟨j, f⟩ := Y2bFix.integral_prod Ai B1 (F := fun y => _) fun _ _ => rfl
  rw [integral_complex_ofReal, Complex.ofReal_inj] at e f
  simp only [Pi.add_apply, Pi.sub_apply] at i j e f
  rw [A0', integral_add (B0.const_mul d) (B1.const_mul _), integral_const_mul, integral_const_mul,
    B0', B1'] at e
  rw [integral_sub A1 (A2.const_mul a), integral_const_mul, A1', A2', B1'] at f
  have i' := (Integrable.re i).const_mul (-(d ^ 2 / 2))
  have j' := (Integrable.re j).const_mul (-((d - 2) ^ 2 * (d + 2) / 2 * a * b))
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re] at i' j'
  have k : EqOn (fun β : Fin 2 → ℝ => β 0 * subMark d a b (β 0) (β 1)) _ (orth (Fin 2)) :=
    fun β hβ => subMark_eq ha hb (mem_orth.1 hβ 0) (mem_orth.1 hβ 1)
  have hi : IntegrableOn (fun β : Fin 2 → ℝ => β 0 * subMark d a b (β 0) (β 1)) (posT 2) := by
    rw [← orth_eq]
    exact IntegrableOn.congr_fun (Integrable.add i' j') k.symm measurableSet_orth
  have m := merged_weight (f := fun β : Fin 2 → ℝ => subMark d a b (β 0) (β 1)) (j := 0) hi 2
  simp only [merged_outer] at m
  refine ⟨m.1, m.2.trans ?_⟩
  rw [← orth_eq, setIntegral_congr_fun measurableSet_orth k, integral_add i' j',
    integral_const_mul, integral_const_mul, e, f,
    show 1 - (d / 2 + 1) = 1 - d / 2 + -1 by ring, show 1 - (d / 2 + 2) = 1 - d / 2 + -2 by ring,
    rpow_add ha, rpow_add ha, rpow_add hb, rpow_neg_one, rpow_neg_one, rpow_neg ha.le 2, rpow_two,
    show d / 2 + 1 - 1 = d / 2 by ring, show d / 2 - 1 = (d - 2) / 2 by ring,
    show d / 2 + 2 - 1 = (d + 2) / 2 by ring]
  have : d - 2 ≠ 0 := by linarith
  have : d + 2 ≠ 0 := by linarith
  have : d ≠ 0 := by linarith
  field_simp
  ring

/-- **`markTotal` as the sum of its three parts.** -/
theorem markTotal_eq (h3 : 11 / 3 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b) :
    markTotal d a b = (∫ x in posT 3, crossedMark d a b x) + ringTotal d a b -
      64 * (d - 1) ^ 2 / (d ^ 2 * (d - 2) ^ 2) * (a ^ (1 - d / 2) * b ^ (1 - d / 2)) := by
  have iC := crossed_integrable h3 h4 ha hb
  have m := merged_weight (f := fun β : Fin 2 → ℝ => ringMark d a b (β 0) (β 1)) (j := 0)
    (ringMark_integrable (by linarith) h4 ha hb).1 2
  simp only [merged_outer] at m
  change IntegrableOn (fun x : Fin 3 → ℝ => ringMark d a b (x 0 + x 2) (x 1)) _ ∧
    ∫ x in posT 3, ringMark d a b (x 0 + x 2) (x 1) = _ at m
  simp only [← nestedMark_eq] at m
  obtain ⟨iS, eS⟩ := subMark_integral (d := d) (by linarith) ha hb
  have e₁ := integral_add iC m.1
  have e := integral_add (iC.add m.1) iS
  simp only [Pi.add_apply] at e
  rw [markTotal, e, e₁, m.2, eS, ringTotal]
  ring

end QED.FourLoop.QuenchedLoop.Num

end
