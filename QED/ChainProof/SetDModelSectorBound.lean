/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSignedSector
public import QED.ChainProof.SetDPhotonLimSectorInequality

/-!
# Sector majorants for centered moments with signed powers of U

The certified minimizing monomials control the positive Symanzik polynomials.
The numerator bounds use upper orders for the line covariance and shift.
The per-ray inequality therefore extends to an entire sector cone.
-/

public section

open QED.ChainProof.SetDWard

namespace QED.ChainProof.SetDModel
private theorem sd_softRealOrder_sector (factors : List (Fin 8)) (A : SdSectorRays 8)
    (y : Fin 8 → ℝ) :
    sdSoftRealOrder factors (sdSectorWeight A y) =
      ∑ j, y j * (sdSoftLineOrder factors (A j) : ℝ) := by
  induction factors with
  | nil => simp [sdSoftRealOrder, sdSoftLineOrder]
  | cons i l ih =>
    simp only [sdSoftRealOrder, sdSoftLineOrder, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih, sdSectorWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem sd_softRealOrder_sum (factors : List (Fin 8))
    (y : Fin 8 → ℝ) (h : Fin 8 → Fin 8 → ℕ) :
    sdSoftRealOrder factors (fun i => ∑ j, y j * (h j i : ℝ)) =
      ∑ j, y j * (sdSoftLineOrder factors (h j) : ℝ) := by
  exact sd_softRealOrder_sector factors h y

private theorem sd_sum_map_neg_real (factors : List (Fin 8)) (v : Fin 8 → ℝ) :
    (factors.map fun i => -v i).sum = -(factors.map v).sum := by
  induction factors with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

private theorem sd_modelSoftCoeffNorm_nonneg (P : SdSoftTerms) : 0 ≤ sdSoftCoeffNorm P := by
  exact List.sum_nonneg fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _

/-- The absolute radial moment bound with a signed exponent of U. -/
@[expose] noncomputable def sdModelSectorRatio (o : Bool) (center shift : List (Fin 8))
    (a : ℝ) (b : ℕ) (z : Fin 8 → ℝ) : ℝ :=
  (center.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod *
    (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod *
    sdSoftEval (sdSoftUTerms o) z ^ (-a) / sdSoftEval (sdSoftFTerms o) z ^ b

/-- Uniform prefactor for the signed radial bound. -/
@[expose] noncomputable def sdModelSectorConstant (o : Bool) (center shift : List (Fin 8))
    (a : ℝ) (b : ℕ) : ℝ :=
  (center.map fun i => Real.sqrt (sdSoftCoeffNorm (sdSoftHTerms o i))).prod *
    (shift.map fun i => sdSoftCoeffNorm (sdSoftSTerms o i)).prod *
    (if 0 ≤ a then (8 : ℝ)⁻¹ ^ 3 else sdSoftCoeffNorm (sdSoftUTerms o) + 1) ^ (-a) /
    ((8 : ℝ)⁻¹ ^ 4) ^ b

/-- A signed power count on the rays gives an exponential bound on the sector. -/
theorem sdModel_sectorRatio_le (o : Bool) (den center shift : List (Fin 8))
    (a κ : ℝ) (b : ℕ) (A : SdSectorRays 8) (y : Fin 8 → ℝ) (hy : ∀ j, 0 ≤ y j)
    (d : SdSoftLeafData) (hcheck : sdSoftLeafCheck o (sdCertifiedSoftRay o) A d = true)
    (hgood : ∀ j : Fin 8,
      let R := sdCertifiedSoftRay o (d.2.2.getD j.val 0)
      a * R.u + (b : ℝ) * R.f - (sdSoftLineOrder center R.h : ℝ) / 2 -
        (sdSoftLineOrder shift R.s : ℝ) ≤ κ * (sdSoftLineOrder den R.w : ℝ))
    (z : Fin 8 → ℝ) {r : ℝ} (hr : (8 : ℝ)⁻¹ ≤ r) (hr₁ : r ≤ 1)
    (hz : ∀ i, z i = r * Real.exp (-sdSectorWeight A y i)) :
    sdModelSectorRatio o center shift a b z ≤ sdModelSectorConstant o center shift a b *
      Real.exp (κ * sdSoftRealOrder den (sdSectorWeight A y)) := by
  let R (j : Fin 8) := sdCertifiedSoftRay o (d.2.2.getD j.val 0)
  obtain ⟨tu, tf, hu, hf, hleaf⟩ := sd_softLeafCheck_sound o _ _ _ hcheck
  have hR (j : Fin 8) := sd_softRayOrderCheck_sound o (R j) (sd_certifiedSoftRay_order o _)
  have he (j : Fin 8) : A j = (R j).w := (hleaf j).1
  let u := ∑ j, y j * ((R j).u : ℝ)
  let f := ∑ j, y j * ((R j).f : ℝ)
  let h (i : Fin 8) := ∑ j, y j * ((R j).h i : ℝ)
  let s (i : Fin 8) := ∑ j, y j * ((R j).s i : ℝ)
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ (8 : ℝ)⁻¹).trans hr
  have hU : ((8 : ℝ)⁻¹) ^ 3 * Real.exp (-u) ≤ sdSoftEval (sdSoftUTerms o) z := by
    have hh := sd_softEval_ge_sector _ hu (sd_softUTerms_properties o _ hu).1
      (fun t ht => (sd_softUTerms_properties o _ ht).1.le) A y (fun j => by
        rw [he j, (hleaf j).2.1, (hR j).1]) z hr₀ hz
    rw [(sd_softUTerms_properties o _ hu).2] at hh
    simp_rw [he, ← (hR _).1] at hh
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 3)
      (Real.exp_pos _).le).trans hh
  have hF : ((8 : ℝ)⁻¹) ^ 4 * Real.exp (-f) ≤ sdSoftEval (sdSoftFTerms o) z := by
    have hh := sd_softEval_ge_sector _ hf (sd_softFTerms_properties o _ hf).1
      (fun t ht => (sd_softFTerms_properties o _ ht).1.le) A y (fun j => by
        rw [he j, (hleaf j).2.2, (hR j).2.1]) z hr₀ hz
    rw [(sd_softFTerms_properties o _ hf).2] at hh
    simp_rw [he, ← (hR _).2.1] at hh
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 4)
      (Real.exp_pos _).le).trans hh
  have hH (i : Fin 8) : Real.sqrt |sdSoftEval (sdSoftHTerms o i) z| ≤
      Real.sqrt (sdSoftCoeffNorm (sdSoftHTerms o i)) * Real.exp (-h i / 2) := by
    apply sd_sqrt_exp_le (sd_modelSoftCoeffNorm_nonneg _)
    have hh := sd_softEval_abs_le_sector _ 2 (sd_softHTerms_degree o i) A y hy z hr₀ hz
    simp_rw [he, ← (hR _).2.2.1 i] at hh
    exact hh.trans (by
      change sdSoftCoeffNorm (sdSoftHTerms o i) * (r ^ 2 * Real.exp (-h i)) ≤ _
      have hpow : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr₀ hr₁ 2
      apply mul_le_mul_of_nonneg_left _ (sd_modelSoftCoeffNorm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  have hS (i : Fin 8) : |sdSoftEval (sdSoftSTerms o i) z| ≤
      sdSoftCoeffNorm (sdSoftSTerms o i) * Real.exp (-s i) := by
    have hh := sd_softEval_abs_le_sector _ 3 (sd_softSTerms_degree o i) A y hy z hr₀ hz
    simp_rw [he, ← (hR _).2.2.2 i] at hh
    exact hh.trans (by
      change sdSoftCoeffNorm (sdSoftSTerms o i) * (r ^ 3 * Real.exp (-s i)) ≤ _
      have hpow : r ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hr₀ hr₁ 3
      apply mul_le_mul_of_nonneg_left _ (sd_modelSoftCoeffNorm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  let CH := (center.map fun i => Real.sqrt (sdSoftCoeffNorm (sdSoftHTerms o i))).prod
  let CS := (shift.map fun i => sdSoftCoeffNorm (sdSoftSTerms o i)).prod
  let xH := (center.map fun i => -h i / 2).sum
  let xS := (shift.map fun i => -s i).sum
  have hCH : 0 ≤ CH := List.prod_nonneg fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact Real.sqrt_nonneg _
  have hCS : 0 ≤ CS := List.prod_nonneg fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact sd_modelSoftCoeffNorm_nonneg _
  have hN :
      (center.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod *
        (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod ≤
        (CH * CS) * Real.exp (xH + xS) := by
    have hh := sd_prod_exp_le center _ _ _ (fun _ => Real.sqrt_nonneg _)
      (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hH i)
    have hs := sd_prod_exp_le shift _ _ _ (fun _ => sd_modelSoftCoeffNorm_nonneg _)
      (fun _ _ => abs_nonneg _) (fun i _ => hS i)
    rw [Real.exp_add]
    calc
      _ ≤ (CH * Real.exp xH) * (CS * Real.exp xS) :=
        mul_le_mul hh hs (List.prod_nonneg fun t ht => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
          exact abs_nonneg _) (mul_nonneg hCH (Real.exp_pos _).le)
      _ = _ := by ring
  have hU₁ : sdSoftEval (sdSoftUTerms o) z ≤
      (sdSoftCoeffNorm (sdSoftUTerms o) + 1) * Real.exp (-u) := by
    have hh := sd_softEval_abs_le_sector _ 3 (fun t ht => (sd_softUTerms_properties o t ht).2)
      A y hy z hr₀ hz
    simp_rw [he, ← (hR _).1] at hh
    refine (le_abs_self _).trans (hh.trans ?_)
    change sdSoftCoeffNorm (sdSoftUTerms o) * (r ^ 3 * Real.exp (-u)) ≤ _
    have hpow : r ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hr₀ hr₁ 3
    calc
      _ ≤ sdSoftCoeffNorm (sdSoftUTerms o) * Real.exp (-u) := by
        have hh := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-u)).le
        rw [one_mul] at hh
        exact mul_le_mul_of_nonneg_left hh (sd_modelSoftCoeffNorm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hCH' : 0 < sdSoftCoeffNorm (sdSoftUTerms o) + 1 := by
    linarith [sd_modelSoftCoeffNorm_nonneg (sdSoftUTerms o)]
  have hratio := sdModel_exp_signedSector_le (mul_nonneg hCH hCS) (by positivity) hCH'
    (by positivity) hN hU hU₁ hF a b
  refine hratio.trans ?_
  change sdModelSectorConstant o center shift a b * _ ≤ _
  apply mul_le_mul_of_nonneg_left _
  · have hc : 0 < (if 0 ≤ a then (8 : ℝ)⁻¹ ^ 3 else sdSoftCoeffNorm (sdSoftUTerms o) + 1) := by
      split <;> positivity
    unfold sdModelSectorConstant
    exact div_nonneg
      (mul_nonneg (mul_nonneg hCH hCS) (Real.rpow_nonneg hc.le _)) (by positivity)
  rw [Real.exp_le_exp, sd_softRealOrder_sector]
  have hxH : xH = -(∑ j, y j * (sdSoftLineOrder center (R j).h : ℝ)) / 2 := by
    simp only [xH, div_eq_mul_inv, List.sum_map_mul_right, sd_sum_map_neg_real]
    rw [← sd_softRealOrder_sum center y (fun j => (R j).h)]
    rfl
  have hxS : xS = -(∑ j, y j * (sdSoftLineOrder shift (R j).s : ℝ)) := by
    simp only [xS, sd_sum_map_neg_real, ← sd_softRealOrder_sum shift y (fun j => (R j).s)]
    rfl
  rw [hxH, hxS]
  simp only [u, f, he, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hloc := mul_le_mul_of_nonneg_left (hgood j) (hy j)
  change y j * (a * (R j).u + (b : ℝ) * (R j).f -
    (sdSoftLineOrder center (R j).h : ℝ) / 2 - (sdSoftLineOrder shift (R j).s : ℝ)) ≤ _
    at hloc
  linarith only [hloc]

end QED.ChainProof.SetDModel
