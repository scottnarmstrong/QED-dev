/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimSectorInequality
public import QED.ChainProof.SetDPhotonLimRadial

/-! # Integrating the three-loop radial majorants -/

public section

open MeasureTheory Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDWard

/-- Each soft denominator has positive evaluation in the simplex interior. -/
theorem sd_softFTerms_eval_pos (o : Bool) (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i) :
    0 < sdSoftEval (sdSoftFTerms o) z := by
  let P := sdSoftFTerms o
  have hn : P ≠ [] := by cases o <;> decide +kernel
  obtain ⟨t, ht⟩ : ∃ t, t ∈ P := by
    cases h : P with
    | nil => exact (hn h).elim
    | cons t ts => exact ⟨t, List.mem_cons_self⟩
  have hpos (t : ℤ × List (Fin 8)) (ht : t ∈ P) : 0 < (t.1 : ℝ) * (t.2.map z).prod := by
    apply mul_pos (by exact_mod_cast (sd_softFTerms_properties o t ht).1)
    exact List.prod_pos fun q hq => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      exact hz i
  exact (hpos t ht).trans_le (List.single_le_sum (fun q hq => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact (hpos u hu).le) _ (List.mem_map_of_mem ht))

/-- The soft radial remainder chosen for the majorant. -/
@[expose] noncomputable def sdSoftRadialV (o : Bool) (m : ℝ) (z : Fin 8 → ℝ) : ℝ :=
  m ^ 2 * (sdSoftEval (sdSoftFTerms o) z / symanzikU (sdSoftAlpha o) z)

/-- The coefficient of the radial kernel contributed by the numerator factors. -/
@[expose] noncomputable def sdSoftNumeratorBound (o : Bool) (center shift : List (Fin 8))
    (z : Fin 8 → ℝ) : ℝ :=
  let U := symanzikU (sdSoftAlpha o) z
  (center.map fun i => Real.sqrt (|sdSoftEval (sdSoftHTerms o i) z| / U)).prod *
    (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z| / U).prod

/-- The even moment envelope after absorbing the radial powers of the centered factors. -/
@[expose] noncomputable def sdSoftRadialEnvelope (o : Bool) (m : ℝ)
    (den center shift : List (Fin 8)) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℝ :=
  sdSoftNumeratorBound o center shift z *
    ((euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ + sdSoftRadialV o m z) ^
      (den.length - center.length / 2))⁻¹

/-- Only the integer radial integral constant and the external mass contribute
to the prefactor extracted from the radial envelope. -/
@[expose] noncomputable def sdSoftRadialConstant (m : ℝ) (n k : ℕ) : ℝ :=
  (Real.pi ^ 6 * (Real.Gamma ((n - k / 2 : ℕ) - 6) / Real.Gamma (n - k / 2 : ℕ))) *
    ((m ^ 2) ^ (n - 6 - k / 2))⁻¹

/-- Radial integration leaves the parameter factor checked by the sector certificate. -/
theorem sd_integral_softRadialEnvelope (o : Bool) {m : ℝ} (hm : 0 < m)
    (den center shift : List (Fin 8)) (hk : center.length % 2 = 0)
    (ha : den.length ≤ 8 + center.length + shift.length)
    (hb : 0 < den.length - 6 - center.length / 2)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i)
    (hA : (symanzikMatrix (sdSoftAlpha o) z).PosDef) :
    Integrable (sdSoftRadialEnvelope o m den center shift z) ∧
      (∫ ℓ, sdSoftRadialEnvelope o m den center shift z ℓ) =
        sdSoftRadialConstant m den.length center.length * sdSoftMomentRatio o den center shift z :=
    by
  let U := symanzikU (sdSoftAlpha o) z
  let F := sdSoftEval (sdSoftFTerms o) z
  let V := sdSoftRadialV o m z
  let p := den.length - center.length / 2
  let a := 8 + center.length + shift.length - den.length
  let b := den.length - 6 - center.length / 2
  have hU : 0 < U := hA.det_pos
  have hF : 0 < F := sd_softFTerms_eval_pos o z hz
  have hV : 0 < V := mul_pos (pow_pos hm _) (div_pos hF hU)
  have hp : 6 < p := by dsimp only [p]; omega
  have hbp : p - 6 = b := by dsimp only [p, b]; omega
  have hpow : b + a = 2 + center.length / 2 + shift.length := by dsimp only [a, b]; omega
  obtain ⟨hi, he⟩ := sd_integrable_radialWick_three hA hV hp
  refine ⟨hi.const_mul _, ?_⟩
  simp only [sdSoftRadialEnvelope, integral_const_mul]
  change sdSoftNumeratorBound o center shift z *
    (∫ ℓ, ((euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ + V) ^ p)⁻¹) = _
  rw [he, hbp]
  have hC :
      (center.map fun i => Real.sqrt (|sdSoftEval (sdSoftHTerms o i) z| / U)).prod =
      (center.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod *
        (U ^ (center.length / 2))⁻¹ := by
    simp_rw [Real.sqrt_div (abs_nonneg _), div_eq_mul_inv]
    rw [List.prod_map_mul, List.map_const', List.prod_replicate, inv_pow]
    have hn : center.length = 2 * (center.length / 2) := by omega
    congr 2
    nth_rw 1 [hn]
    rw [pow_mul, Real.sq_sqrt hU.le]
  have hS :
      (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z| / U).prod =
      (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod * (U ^ shift.length)⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [List.prod_map_mul, List.map_const', List.prod_replicate, inv_pow]
  unfold sdSoftMomentRatio sdSoftNumeratorBound sdSoftRadialConstant
  dsimp only
  rw [hC, hS]
  let C := (Real.pi ^ 6 * (Real.Gamma ((p : ℝ) - 6) / Real.Gamma p))
  let H := (center.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod
  let S := (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod
  rw [← sd_softU_eval]
  change (H * (U ^ (center.length / 2))⁻¹ * (S * (U ^ shift.length)⁻¹)) *
      (C * (U ^ 2)⁻¹ * (V ^ b)⁻¹) = C * ((m ^ 2) ^ b)⁻¹ * (H * S / (U ^ a * F ^ b))
  have hv : V ^ b = (m ^ 2) ^ b * F ^ b / U ^ b := by
    change (m ^ 2 * (F / U)) ^ b = _
    rw [mul_pow, div_pow, mul_div_assoc]
  rw [hv]
  field_simp [hU.ne', hF.ne', hm.ne']
  calc
    _ = H * S * C * (U ^ b * U ^ a) := by ring
    _ = _ := by rw [← pow_add, hpow, pow_add, pow_add]; ring

end QED.ChainProof.SetDWard

end
