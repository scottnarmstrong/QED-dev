/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerWeight
public import QED.FourLoop.SetOneD.Num.StartShiftLines
import all QED.FourLoop.SetOneD.Num.StartShiftLines
import QED.ThreeLoopE.SetEY2bFix
import Mathlib.Tactic.FieldSimp

/-!
# The subtraction letters and the weights of the inner loops

The letter `3` of the tables `Y2a`, `Y2b` subtracts the region where both photon parameters are
small. Its integral over the electron parameters is `4 * exp (-(a + b))` times the integral over
three lines of a weight of `InnerWeight.lean`:

* `letterA_three`: for `Y2a` the weight is `crossedMark`, and the two functions are equal;
* `letterB_three`: for `Y2b` the weight is `nestedMark`. The two functions differ by a
  derivative in the inner line.
-/

public section

open MeasureTheory Set Real
open QED.DimReg.DilVal QED.ThreeLoopE
open QED.ChainProof.SetEThree
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

open QED.FourLoop.QuenchedLoop.Num.Inner

variable {d a b : ℝ}

/-! ### Crossed photons -/

theorem crossedDet_pos {x : Fin 3 → ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ posT 3) :
    0 < crossedDet a b x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [crossedDet, show (a + x 0 + x 1) * (b + x 1 + x 2) - x 1 ^ 2 =
    (a + x 0) * (b + x 2) + x 1 * ((a + x 0) + (b + x 2)) by ring]
  positivity

/-- **The letter `3` of `Y2a`** is a multiple of the weight `crossedMark`. -/
theorem letterA_three (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 3) d (Fin.append ![a, b] x) =
      ((4 * exp (-(a + b)) * crossedMark d a b x : ℝ) : ℂ) := by
  have hU := crossedDet_pos ha hb hx
  set U := crossedDet a b x with hUd
  have e : ThmR.ev (ThmR.Y2a.data.p 0) (ThmR.ext ![a, b, x 0, x 1, x 2]) = U := by
    rw [hUd, crossedDet]
    simp [ThmR.ev, ThmR.evM, ThmR.Data.p, ThmR.Y2a.data, ThmR.Y2a.polys, ThmR.ext]
    ring
  have hU' : (U : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  rw [append3, letter_eqA (U := U) (N := 4 * (d / 2 * ((d - 2) ^ 2 * (a + b + x 0 + x 2) +
      (d ^ 2 - 6 * d + 4) * x 1) / U + -((d - 2) / 2) * ((d - 2) ^ 2 * (a ^ 2 * (x 1 + x 2) +
      b ^ 2 * (x 0 + x 1) + (a + b) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
      a * b * (a + b + x 0 + x 2)) + (d ^ 2 - 10 * d + 8) * (a * b * x 1) +
      d * (d + 2) * (x 0 * x 1 * x 2)) / U ^ 2)) (E := a + b) hU e ?_ ?_]
  · rw [crossedMark, Inner.crossedWave, ← hUd, neg_div]
    congr 1
    ring
  · generalize hz : (fun j => ThmR.ev (ThmR.Y2a.data.at j).1 (ThmR.ext ![a, b, x 0, x 1, x 2]) /
      ThmR.ev (ThmR.Y2a.data.p (ThmR.Y2a.data.at j).2) (ThmR.ext ![a, b, x 0, x 1, x 2])) = z
    have z0 : z 0 = (b + x 1 + x 2) / U := by
      rw [← hz]
      change _ / ThmR.ev (ThmR.Y2a.data.p 0) _ = _
      rw [e]
      simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.Y2a.data, ThmR.Y2a.atms, ThmR.ext]
      ring
    have z1 : z 1 = x 1 / U := by
      rw [← hz]
      change _ / ThmR.ev (ThmR.Y2a.data.p 0) _ = _
      rw [e]
      simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.Y2a.data, ThmR.Y2a.atms, ThmR.ext]
    have z2 : z 2 = (a + x 0 + x 1) / U := by
      rw [← hz]
      change _ / ThmR.ev (ThmR.Y2a.data.p 0) _ = _
      rw [e]
      simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.Y2a.data, ThmR.Y2a.atms, ThmR.ext]
      ring
    have z3 : z 3 = (x 0 * (x 1 + x 2) + b * (x 0 + x 1)) / U := by
      rw [← hz]
      change _ / ThmR.ev (ThmR.Y2a.data.p 0) _ = _
      rw [e]
      simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.Y2a.data, ThmR.Y2a.atms, ThmR.ext]
      ring
    have z4 : z 4 = (x 2 * (x 0 + x 1) + a * (x 1 + x 2)) / U := by
      rw [← hz]
      change _ / ThmR.ev (ThmR.Y2a.data.p 0) _ = _
      rw [e]
      simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.Y2a.data, ThmR.Y2a.atms, ThmR.ext]
      ring
    have he (m : List (ℕ × ℕ)) : ThmR.Y2a.data.evA m (ThmR.ext ![a, b, x 0, x 1, x 2]) =
        (m.map fun p => z p.1 ^ p.2).prod := by rw [← hz]; rfl
    simp only [he]
    simp [ThmR.Data.tm, ThmR.Y2a.data, ThmR.Y2a.term3, ThmR.evC, z0, z1, z2, z3, z4]
    field_simp
    rw [hUd, crossedDet]
    push_cast
    ring
  · simp [ThmR.Data.tm, ThmR.Y2a.data, ThmR.Y2a.term3, ThmR.Y2a.polys, ThmR.Data.p, ThmR.ev,
      ThmR.evM, ThmR.ext, add_comm]

/-! ### Nested photons -/

/-- The weight `nestedMark` by the sum `w` of the outer lines and the inner line `y`. -/
@[expose] noncomputable def ringMark (d a b w y : ℝ) : ℝ := ringDet a b w y ^ (-d / 2) *
  (d ^ 2 / 2 * ((4 - d) * b + d * y) / ringDet a b w y +
    (d - 2) ^ 2 * (d + 2) / 2 * (a * b * (b + y)) / ringDet a b w y ^ 2)

theorem ringDet_eq (a b w y : ℝ) : ringDet a b w y = (a + w) * (b + y) + b * y := by
  rw [ringDet]; ring

theorem nestedMark_eq (d a b : ℝ) (x : Fin 3 → ℝ) :
    nestedMark d a b x = ringMark d a b (x 0 + x 2) (x 1) := by
  have h : nestedDet a b x = ringDet a b (x 0 + x 2) (x 1) := by rw [nestedDet, ringDet]; ring
  rw [nestedMark, Inner.nestedWave, ringMark, h]
  ring

/-- The bound of the weight by a product of powers. -/
theorem ringMark_le (h2 : 2 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b) {w y : ℝ} (hw : 0 < w)
    (hy : 0 < y) : |ringMark d a b w y| ≤
      44 * ((a + w) ^ (-(d / 2 + 1)) * (b + y) ^ (-(d / 2))) := by
  have hP : 0 < a + w := add_pos ha hw
  have hQ : 0 < b + y := add_pos hb hy
  have hR : (a + w) * (b + y) ≤ ringDet a b w y := by
    rw [ringDet_eq]
    linarith [mul_pos hb hy]
  have hPQ := mul_pos hP hQ
  have hR0 := hPQ.trans_le hR
  have hd2 : (d - 2) ^ 2 ≤ 4 := by nlinarith
  have hc : (d - 2) ^ 2 * (d + 2) / 2 ≤ 12 := by nlinarith [sq_nonneg (d - 2)]
  have hc0 : 0 ≤ (d - 2) ^ 2 * (d + 2) / 2 := by have := sq_nonneg (d - 2); positivity
  have h1 : |d ^ 2 / 2 * ((4 - d) * b + d * y) / ringDet a b w y +
      (d - 2) ^ 2 * (d + 2) / 2 * (a * b * (b + y)) / ringDet a b w y ^ 2| ≤ 44 * (a + w)⁻¹ := by
    have e1 : 0 ≤ (4 - d) * b + d * y := by
      have : 0 < 4 - d := by linarith
      positivity
    have t1 : d ^ 2 / 2 * ((4 - d) * b + d * y) / ringDet a b w y ≤ 32 * (a + w)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hR0 hP]
      have k1 : (4 - d) * b + d * y ≤ 4 * (b + y) := by nlinarith
      have k2 : d ^ 2 / 2 ≤ 8 := by nlinarith
      calc _ ≤ 8 * (4 * (b + y)) * (a + w) := by gcongr
        _ = 32 * ((a + w) * (b + y)) := by ring
        _ ≤ _ := by gcongr
    have t2 : (d - 2) ^ 2 * (d + 2) / 2 * (a * b * (b + y)) / ringDet a b w y ^ 2 ≤
        12 * (a + w)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hP]
      have k1 : a * b ≤ (a + w) * (b + y) :=
        mul_le_mul (by linarith) (by linarith) hb.le hP.le
      calc _ ≤ 12 * (((a + w) * (b + y)) * (b + y)) * (a + w) := by gcongr
        _ = 12 * ((a + w) * (b + y)) ^ 2 := by ring
        _ ≤ _ := by gcongr
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h3 := rpow_le_rpow_of_nonpos hPQ hR (show -d / 2 ≤ 0 by linarith)
  rw [mul_rpow hP.le hQ.le, neg_div] at h3
  rw [ringMark, abs_mul, abs_of_pos (rpow_pos_of_pos hR0 _), neg_div]
  calc _ ≤ (a + w) ^ (-(d / 2)) * (b + y) ^ (-(d / 2)) * (44 * (a + w)⁻¹) := by gcongr
    _ = _ := by rw [neg_add, rpow_add hP, rpow_neg_one]; ring

theorem measurable_ringMark (d a b : ℝ) :
    Measurable fun β : Fin 2 → ℝ => ringMark d a b (β 0) (β 1) := by
  unfold ringMark ringDet
  fun_prop

/-- The weight with the factor of the merged lines is integrable, and its integral is at most a
product of powers of the photon parameters. -/
theorem ringMark_integrable (h2 : 2 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun β : Fin 2 → ℝ => β 0 * ringMark d a b (β 0) (β 1)) (posT 2) ∧
      |∫ β in posT 2, β 0 * ringMark d a b (β 0) (β 1)| ≤
        44 * (1 / (d / 2 - 1)) ^ 2 * (a ^ (1 - d / 2) * b ^ (1 - d / 2)) := by
  obtain ⟨i, e⟩ := OneFix.integral_shift (s := d / 2) (by linarith) ha
  obtain ⟨j, f⟩ := OneFix.integral_shift (s := d / 2) (by linarith) hb
  obtain ⟨k, g⟩ := Y2bFix.integral_prod i j (F := fun y => _) fun _ _ => rfl
  rw [integral_complex_ofReal, Complex.ofReal_inj, e, f] at g
  have k' : IntegrableOn (fun y : Fin 2 → ℝ => 44 * ((a + y 0) ^ (-(d / 2)) *
      (b + y 1) ^ (-(d / 2)))) (posT 2) := by
    rw [← orth_eq]
    exact (Integrable.re k).const_mul 44
  have hB : ∀ᵐ β ∂volume.restrict (posT 2), ‖β 0 * ringMark d a b (β 0) (β 1)‖ ≤
      44 * ((a + β 0) ^ (-(d / 2)) * (b + β 1) ^ (-(d / 2))) := by
    filter_upwards [ae_restrict_mem (measurableSet_posT 2)] with β hβ
    have h0 := hβ 0
    have hP : 0 < a + β 0 := add_pos ha h0
    have hQ : 0 < b + β 1 := add_pos hb (hβ 1)
    rw [norm_mul, norm_of_nonneg h0.le, Real.norm_eq_abs]
    calc _ ≤ (a + β 0) * (44 * ((a + β 0) ^ (-(d / 2 + 1)) * (b + β 1) ^ (-(d / 2)))) := by
          gcongr
          · linarith
          · exact ringMark_le h2 h4 ha hb h0 (hβ 1)
      _ = _ := by rw [neg_add, rpow_add hP, rpow_neg_one]; field_simp
  refine ⟨k'.mono' (((measurable_pi_apply 0).mul (measurable_ringMark d a b)).aestronglyMeasurable)
    hB, (norm_integral_le_of_norm_le k' hB).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, ← orth_eq, g]
  ring

/-- The derivative of the weight in the inner line. -/
private noncomputable def ringSlope (d a b w y : ℝ) : ℝ := ringDet a b w y ^ (-d / 2) *
  (-d / 2 * (a + b + w) / ringDet a b w y * (d ^ 2 / 2 * ((4 - d) * b + d * y) / ringDet a b w y +
    (d - 2) ^ 2 * (d + 2) / 2 * (a * b * (b + y)) / ringDet a b w y ^ 2) +
    d ^ 2 / 2 * (d / ringDet a b w y - ((4 - d) * b + d * y) * (a + b + w) /
      ringDet a b w y ^ 2) +
    (d - 2) ^ 2 * (d + 2) / 2 * (a * b / ringDet a b w y ^ 2 -
      2 * (a * b * (b + y)) * (a + b + w) / ringDet a b w y ^ 3))

private theorem hasDerivAt_ringMark {w y : ℝ} (h : 0 < ringDet a b w y) :
    HasDerivAt (ringMark d a b w) (ringSlope d a b w y) y := by
  have hR : HasDerivAt (ringDet a b w) (a + b + w) y := by
    have := ((hasDerivAt_id' y).const_mul (a + b + w)).add_const ((a + w) * b)
    refine (this.congr_deriv (mul_one _)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only [ringDet]
    ring
  have h1 := hR.rpow_const (p := -d / 2) (.inl h.ne')
  have h2 := ((((hasDerivAt_id' y).const_mul d).const_add ((4 - d) * b)).const_mul
    (d ^ 2 / 2)).div hR h.ne'
  have h3 := ((((hasDerivAt_id' y).const_add b).const_mul (a * b)).const_mul
    ((d - 2) ^ 2 * (d + 2) / 2)).div (hR.pow 2) (pow_pos h 2).ne'
  refine (h1.mul (h2.add h3)).congr_deriv ?_
  rw [ringSlope, rpow_sub_one h.ne']
  simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  field_simp
  ring

/-- **The letter `3` of `Y2b` integrated over the electrons** is a multiple of the integral of the
weight `nestedMark`. -/
theorem letterB_three (h2 : 2 < d) (h4 : d < 4) (ha : 0 < a) (hb : 0 < b) :
    ∫ y in orth (Fin 2), Y2bFix.trm 3 d ![a, b, y 0, y 1] =
      ((4 * exp (-(a + b)) * ∫ β in posT 2, β 0 * ringMark d a b (β 0) (β 1) : ℝ) : ℂ) := by
  set G : (Fin 2 → ℝ) → ℝ := fun β => β 0 * ringMark d a b (β 0) (β 1) with hG
  set G' : (Fin 2 → ℝ) → ℝ := fun β => β 0 * ringSlope d a b (β 0) (β 1) with hG'
  have hdet {β : Fin 2 → ℝ} (hβ : β ∈ posT 2) : 0 < ringDet a b (β 0) (β 1) := by
    have h0 := hβ 0
    have h1 := hβ 1
    rw [ringDet_eq]
    positivity
  have e : ∀ β ∈ orth (Fin 2), Y2bFix.trm 3 d ![a, b, β 0, β 1] =
      ((-(4 * exp (-(a + b))) * (β 1 * G' β) : ℝ) : ℂ) := fun β hβ => by
    rw [orth_eq] at hβ
    have h0 := hβ 0
    have h1 := hβ 1
    have hQ : 0 < b + β 1 := add_pos hb h1
    have hR := hdet hβ
    rw [Y2bFix.trm3_eq ha hb h0 h1, ← ringDet_eq]
    simp only [hG', ringSlope, neg_div]
    congr 1
    have hR' : ringDet a b (β 0) (β 1) = (a + β 0) * (b + β 1) + b * β 1 := ringDet_eq _ _ _ _
    simp only [Y2bFix.sharpNum]
    generalize ringDet a b (β 0) (β 1) ^ (-(d / 2)) = E
    generalize exp (-(a + b)) = E'
    generalize ringDet a b (β 0) (β 1) = R at hR hR' ⊢
    field_simp
    rw [hR']
    ring
  have hi : IntegrableOn (fun β => β 1 * G' β) (posT 2) := by
    have h := (IntegrableOn.congr_fun (Y2bFix.integrableOn_trm3 h2 ha hb) e
      measurableSet_orth).re.const_mul (-(4 * exp (-(a + b)))⁻¹)
    rw [orth_eq] at h
    refine h.congr (.of_forall fun β => ?_)
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
    field_simp
  have hL : LineDeriv 1 G G' := ⟨fun β hβ => by
    have := (hasDerivAt_ringMark (d := d) (hdet hβ)).const_mul (β 0)
    simpa [hG, hG', Function.update] using this, (ringMark_integrable h2 h4 ha hb).1, hi⟩
  rw [setIntegral_congr_fun measurableSet_orth e, integral_complex_ofReal, integral_const_mul,
    orth_eq, weighted_integral hL]
  congr 1
  ring

end QED.FourLoop.QuenchedLoop.Num

end
