/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimSectorInequality
public import QED.ChainProof.SetDDecaySector
import all QED.ChainProof.SetDPhotonLimSectorInequality

/-! # The sector bound with an inverse power of the closed parameter weight -/

public section

namespace QED.ChainProof.SetDDecay

open QED.ChainProof.SetDWard

/-- Total weight of the three closed lines. -/
@[expose] def closedWeight (z : Fin 8 → ℝ) : ℝ := z 5 + z 6 + z 7

theorem closedWeight_pos {z : Fin 8 → ℝ} (hz : ∀ i, 0 < z i) : 0 < closedWeight z :=
  add_pos (add_pos (hz 5) (hz 6)) (hz 7)

private theorem le_closedWeight {z : Fin 8 → ℝ} (hz : ∀ i, 0 ≤ z i) {i : Fin 8}
    (hi : i ∈ [(5 : Fin 8), 6, 7]) : z i ≤ closedWeight z := by
  have h₅ := hz 5
  have h₆ := hz 6
  have h₇ := hz 7
  unfold closedWeight
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> linarith

/-- The uniform prefactor of the sector bounds with `κ` inverse closed weights. -/
@[expose] noncomputable def decayConstant (o : Bool) (den center shift : List (Fin 8))
    (κ : ℕ) : ℝ :=
  8 ^ κ * sdSoftMomentConstant o den center shift

theorem decayConstant_nonneg (o : Bool) (den center shift : List (Fin 8)) (κ : ℕ) :
    0 ≤ decayConstant o den center shift κ :=
  mul_nonneg (by positivity) (sd_softMomentConstant_nonneg o den center shift)

private theorem decay_ray_order_real (R : SdSoftRay) (den den' center shift : List (Fin 8))
    (κ : ℕ) (hlen : den'.length = den.length - κ)
    (h : decayRayGood R den center shift κ = true) :
    ((8 + center.length + shift.length - den'.length : ℕ) : ℝ) * R.u +
      ((den'.length - 6 - center.length / 2 : ℕ) : ℝ) * R.f + (κ : ℝ) * closedOrder R.w -
      (sdSoftLineOrder center R.h : ℝ) / 2 - (sdSoftLineOrder shift R.s : ℝ) ≤
        (16 / 17 : ℝ) * (sdSoftLineOrder den R.w : ℝ) := by
  simp only [decayRayGood, Bool.and_eq_true, decide_eq_true_eq, ← hlen] at h
  have he :
      (17 : ℝ) *
          (2 * ((8 + center.length + shift.length - den'.length : ℕ) : ℝ) * R.u +
            2 * ((den'.length - 6 - center.length / 2 : ℕ) : ℝ) * R.f +
              2 * (κ : ℝ) * closedOrder R.w) ≤
        32 * (sdSoftLineOrder den R.w : ℝ) +
          17 * ((sdSoftLineOrder center R.h : ℝ) + 2 * (sdSoftLineOrder shift R.s : ℝ)) := by
    exact_mod_cast h.2
  linarith only [he]

/-- A certified sector gives the exponent `16/17` with the closed weight included. -/
theorem decayRatio_le_sector (o : Bool) (den den' center shift : List (Fin 8)) (κ : ℕ)
    (hlen : den'.length = den.length - κ)
    (A : SdSectorRays 8) (y : Fin 8 → ℝ) (hy : ∀ j, 0 ≤ y j) (d : SdSoftLeafData)
    (hcheck : decayLeafCheck o (sdCertifiedSoftRay o) A d = true)
    (hgood : ∀ j : Fin 8,
      decayRayGood (sdCertifiedSoftRay o (d.2.2.getD j.val 0)) den center shift κ = true)
    (z : Fin 8 → ℝ) {r : ℝ} (hr : (8 : ℝ)⁻¹ ≤ r) (hr₁ : r ≤ 1)
    (hz : ∀ i, z i = r * Real.exp (-sdSectorWeight A y i)) :
    (closedWeight z ^ κ)⁻¹ * sdSoftMomentRatio o den' center shift z ≤
      decayConstant o den' center shift κ *
        Real.exp ((16 / 17 : ℝ) * sdSoftRealOrder den (sdSectorWeight A y)) := by
  let R (j : Fin 8) := sdCertifiedSoftRay o (d.2.2.getD j.val 0)
  obtain ⟨hsoft, i₀, hi₀, hclosed⟩ := decayLeafCheck_sound o _ _ _ hcheck
  obtain ⟨tu, tf, hu, hf, hleaf⟩ := sd_softLeafCheck_sound o _ _ _ hsoft
  have hR (j : Fin 8) := sd_softRayOrderCheck_sound o (R j) (sd_certifiedSoftRay_order o _)
  have he (j : Fin 8) : A j = (R j).w := (hleaf j).1
  let u := ∑ j, y j * ((R j).u : ℝ)
  let f := ∑ j, y j * ((R j).f : ℝ)
  let c := ∑ j, y j * (closedOrder (R j).w : ℝ)
  let h (i : Fin 8) := ∑ j, y j * ((R j).h i : ℝ)
  let s (i : Fin 8) := ∑ j, y j * ((R j).s i : ℝ)
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ (8 : ℝ)⁻¹).trans hr
  have hW : (closedWeight z ^ κ)⁻¹ ≤ 8 ^ κ * Real.exp ((κ : ℝ) * c) := by
    have hle : (8 : ℝ)⁻¹ * Real.exp (-c) ≤ closedWeight z := by
      refine le_trans ?_ (le_closedWeight
        (fun i => hz i ▸ mul_nonneg hr₀ (Real.exp_pos _).le) hi₀)
      have hw : sdSectorWeight A y i₀ = c := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [he j]
        exact congrArg (fun n : ℕ => y j * (n : ℝ)) (hclosed j)
      rw [hz i₀, hw]
      exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    have hpos : 0 < (8 : ℝ)⁻¹ * Real.exp (-c) := by positivity
    calc
      _ ≤ (((8 : ℝ)⁻¹ * Real.exp (-c)) ^ κ)⁻¹ :=
        inv_anti₀ (pow_pos hpos κ) (pow_le_pow_left₀ hpos.le hle κ)
      _ = _ := by
        rw [← inv_pow, mul_inv, inv_inv, ← Real.exp_neg, neg_neg, mul_pow, ← Real.exp_nat_mul]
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
    apply sd_sqrt_exp_le (sd_softCoeffNorm_nonneg _)
    have hh := sd_softEval_abs_le_sector _ 2 (sd_softHTerms_degree o i) A y hy z hr₀ hz
    simp_rw [he, ← (hR _).2.2.1 i] at hh
    exact hh.trans (by
      change sdSoftCoeffNorm (sdSoftHTerms o i) * (r ^ 2 * Real.exp (-h i)) ≤ _
      have hpow : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr₀ hr₁ 2
      apply mul_le_mul_of_nonneg_left _ (sd_softCoeffNorm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  have hS (i : Fin 8) : |sdSoftEval (sdSoftSTerms o i) z| ≤
      sdSoftCoeffNorm (sdSoftSTerms o i) * Real.exp (-s i) := by
    have hh := sd_softEval_abs_le_sector _ 3 (sd_softSTerms_degree o i) A y hy z hr₀ hz
    simp_rw [he, ← (hR _).2.2.2 i] at hh
    exact hh.trans (by
      change sdSoftCoeffNorm (sdSoftSTerms o i) * (r ^ 3 * Real.exp (-s i)) ≤ _
      have hpow : r ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hr₀ hr₁ 3
      apply mul_le_mul_of_nonneg_left _ (sd_softCoeffNorm_nonneg _)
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
    exact sd_softCoeffNorm_nonneg _
  have hN :
      (center.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod *
        (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod ≤
        (CH * CS) * Real.exp (xH + xS) := by
    have hh := sd_prod_exp_le center _ _ _ (fun _ => Real.sqrt_nonneg _)
      (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hH i)
    have hs := sd_prod_exp_le shift _ _ _ (fun _ => sd_softCoeffNorm_nonneg _)
      (fun _ _ => abs_nonneg _) (fun i _ => hS i)
    rw [Real.exp_add]
    calc
      _ ≤ (CH * Real.exp xH) * (CS * Real.exp xS) :=
        mul_le_mul hh hs (List.prod_nonneg fun t ht => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
          exact abs_nonneg _) (mul_nonneg hCH (Real.exp_pos _).le)
      _ = _ := by ring
  let a := 8 + center.length + shift.length - den'.length
  let b := den'.length - 6 - center.length / 2
  have hratio : sdSoftMomentRatio o den' center shift z ≤
      sdSoftMomentConstant o den' center shift *
        Real.exp (xH + xS + (a : ℝ) * u + (b : ℝ) * f) :=
    sd_exp_div_pow_mul_pow_le (mul_nonneg hCH hCS) (by positivity)
      (by positivity) hN hU hF a b
  have hK := sd_softMomentConstant_nonneg o den' center shift
  refine (mul_le_mul_of_nonneg_left hratio
    (inv_nonneg.mpr (pow_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) κ))).trans ?_
  · exact hz 5 ▸ mul_nonneg hr₀ (Real.exp_pos _).le
  · exact hz 6 ▸ mul_nonneg hr₀ (Real.exp_pos _).le
  · exact hz 7 ▸ mul_nonneg hr₀ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right hW (mul_nonneg hK (Real.exp_pos _).le)).trans ?_
  have hre (E₁ E₂ : ℝ) : 8 ^ κ * Real.exp E₁ *
      (sdSoftMomentConstant o den' center shift * Real.exp E₂) =
        decayConstant o den' center shift κ * Real.exp (E₁ + E₂) := by
    rw [Real.exp_add, decayConstant]
    ring
  rw [hre]
  apply mul_le_mul_of_nonneg_left _ (decayConstant_nonneg o den' center shift κ)
  rw [Real.exp_le_exp, sd_softRealOrder_sector]
  have hxH : xH = -(∑ j, y j * (sdSoftLineOrder center (R j).h : ℝ)) / 2 := by
    simp only [xH, div_eq_mul_inv, List.sum_map_mul_right, sd_sum_map_neg_real]
    rw [← sd_softRealOrder_sum center y (fun j => (R j).h)]
    rfl
  have hxS : xS = -(∑ j, y j * (sdSoftLineOrder shift (R j).s : ℝ)) := by
    simp only [xS, sd_sum_map_neg_real, ← sd_softRealOrder_sum shift y (fun j => (R j).s)]
    rfl
  rw [hxH, hxS]
  simp only [u, f, c, he, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hloc := mul_le_mul_of_nonneg_left
    (decay_ray_order_real (R j) den den' center shift κ hlen (hgood j)) (hy j)
  change y j * ((a : ℝ) * (R j).u + (b : ℝ) * (R j).f + (κ : ℝ) * closedOrder (R j).w -
    (sdSoftLineOrder center (R j).h : ℝ) / 2 - (sdSoftLineOrder shift (R j).s : ℝ)) ≤ _
    at hloc
  linarith only [hloc]

end QED.ChainProof.SetDDecay

end
