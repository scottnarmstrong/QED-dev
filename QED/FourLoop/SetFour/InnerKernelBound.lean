/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLineSize
public import QED.FourLoop.SetFour.InnerPhoton
public import QED.FourLoop.SetFour.InnerPowers
public import QED.FourLoop.SetFour.InnerTurn

/-!
# Group IV(d): the pointwise bound of the integrand

`kernelReg_sub_lead_of`: on the shifted path the regulated integrand differs from its leading part
by at most a constant times `majorant`. The constant does not depend on the photon mass, on the
cutoff and on the loop mass. `kernel_sub_lead_of` is the same bound without regulators.

The bounds of the light-by-light tensor are the hypothesis `BoxBounds θ₁ θ₂`: the tensor is small
with every photon momentum, with the exponent `θ₁`, and the shift of the energies changes it by a
power `θ₂` of `1 / (1 + ‖k‖)`. The condition on the exponents is what `majorant` needs. It holds
for `θ₁ = θ₂ = 5 / 16` and for `θ₁ = θ₂ = 1 / 2`.
-/

@[expose] public section

open Complex Filter
open QED.TotalProof.Lbl (castE)
open scoped Topology

namespace QED.FourLoop.InnerLight

/-- The bounds of the light-by-light tensor with the exponents `θ₁` and `θ₂`. -/
structure BoxBounds (θ₁ θ₂ : ℝ) : Prop where
  bound : ∃ C : ℝ, ∀ k, Tame k → ∀ ν j, ‖box k ν‖ ≤ C * (‖k j‖ / (1 + ‖k‖)) ^ θ₁
  sub_real : ∃ C : ℝ, ∀ k, Tame k → ∀ ν,
    ‖box k ν - box (realPart k) ν‖ ≤ C * (‖k - realPart k‖ / (1 + ‖k‖)) ^ θ₂
  one : 1 / 4 ≤ θ₁
  two : 1 / 16 ≤ θ₂ * (1 - 1 / (4 * θ₁))

/-- The exponent `1 / 2` in both bounds is enough. -/
theorem BoxBounds.of_sqrt
    (h₁ : ∃ C : ℝ, ∀ k, Tame k → ∀ ν j, ‖box k ν‖ ≤ C * √(‖k j‖ / (1 + ‖k‖)))
    (h₂ : ∃ C : ℝ, ∀ k, Tame k → ∀ ν,
      ‖box k ν - box (realPart k) ν‖ ≤ C * √(‖k - realPart k‖ / (1 + ‖k‖))) :
    BoxBounds (1 / 2) (1 / 2) := by
  simp only [Real.sqrt_eq_rpow] at h₁ h₂
  exact ⟨h₁, h₂, by norm_num, by norm_num⟩

/-! ### Softness and gain -/

/-- The ratio in `soft`. -/
noncomputable def softRatio (a : Fin 3 → Fin 4 → ℝ) : ℝ := ‖a 0‖ * ‖a 2‖ / (1 + ‖a‖) ^ 2

theorem softRatio_nonneg (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ softRatio a := by
  unfold softRatio; positivity

theorem softRatio_le_one (a : Fin 3 → Fin 4 → ℝ) : softRatio a ≤ 1 := by
  have h := norm_nonneg a
  rw [softRatio, div_le_one (by positivity)]
  calc _ ≤ ‖a‖ * ‖a‖ := mul_le_mul (norm_le_pi_norm a 0) (norm_le_pi_norm a 2) (norm_nonneg _) h
    _ ≤ _ := by nlinarith

theorem soft_eq (a : Fin 3 → Fin 4 → ℝ) : soft a = softRatio a ^ (1 / 8 : ℝ) := rfl

theorem soft_nonneg (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ soft a := by
  rw [soft_eq]; exact Real.rpow_nonneg (softRatio_nonneg a) _

theorem gain_nonneg (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ gain a := by unfold gain; positivity

/-- The five vectors of `gain`. -/
theorem rpow_le_gainSum (a : Fin 3 → Fin 4 → ℝ) (i : Fin 5) : ‖form i a‖ ^ (-(1 / 16) : ℝ) ≤
    ∑ j, ‖a j‖ ^ (-(1 / 16) : ℝ) + ‖a 1 - a 0‖ ^ (-(1 / 16) : ℝ) +
      ‖a 2 - a 1‖ ^ (-(1 / 16) : ℝ) := by
  have e : ∑ j, ‖a j‖ ^ (-(1 / 16) : ℝ) + ‖a 1 - a 0‖ ^ (-(1 / 16) : ℝ) +
      ‖a 2 - a 1‖ ^ (-(1 / 16) : ℝ) = ∑ i, ‖form i a‖ ^ (-(1 / 16) : ℝ) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_five]; rfl
  rw [e]
  exact Finset.single_le_sum (f := fun i => ‖form i a‖ ^ (-(1 / 16) : ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ i)

theorem min_inv_le {x : ℝ} (hx : 0 < x) : min 1 x⁻¹ ≤ x ^ (-(1 / 16) : ℝ) := by
  rcases le_total x 1 with h | h
  · exact (min_le_left _ _).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h (by norm_num))
  · refine (min_le_right _ _).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

theorem min_inv_le_gain {a : Fin 3 → Fin 4 → ℝ} (h : ∀ i, form i a ≠ 0) (i : Fin 5) :
    min 1 ‖form i a‖⁻¹ ≤ gain a :=
  le_min (min_le_left _ _) ((min_inv_le (norm_pos_iff.2 (h i))).trans (rpow_le_gainSum a i))

theorem min_sum_inv_le_gain {a : Fin 3 → Fin 4 → ℝ} (h : ∀ j, a j ≠ 0) :
    min 1 (∑ j, ‖a j‖⁻¹) ≤ gain a := by
  refine le_min (min_le_left _ _) ?_
  have h1 (j : Fin 3) := min_inv_le (norm_pos_iff.2 (h j))
  have h2 (j : Fin 3) : 0 ≤ min 1 ‖a j‖⁻¹ := by positivity
  have h3 : min 1 (∑ j, ‖a j‖⁻¹) ≤ ∑ j, min 1 ‖a j‖⁻¹ := by
    by_cases hc : ∃ j, 1 ≤ ‖a j‖⁻¹
    · obtain ⟨j, hj⟩ := hc
      refine (min_le_left _ _).trans ?_
      calc 1 = min 1 ‖a j‖⁻¹ := (min_eq_left hj).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => min 1 ‖a j‖⁻¹) (fun j _ => h2 j)
          (Finset.mem_univ j)
    · push Not at hc
      refine (min_le_right _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [min_eq_right (hc j).le]
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  have h5 : 0 ≤ ‖a 1 - a 0‖ ^ (-(1 / 16) : ℝ) := by positivity
  have h6 : 0 ≤ ‖a 2 - a 1‖ ^ (-(1 / 16) : ℝ) := by positivity
  linarith

theorem rpow_le_gain {a : Fin 3 → Fin 4 → ℝ} (h : a 0 ≠ 0) :
    (1 + ‖a‖) ^ (-(1 / 16) : ℝ) ≤ gain a := by
  have h0 : ‖form 0 a‖ ≤ ‖a‖ := norm_le_pi_norm a 0
  have h1 := norm_nonneg a
  refine le_min (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) ?_
  refine le_trans ?_ (rpow_le_gainSum a 0)
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 h) (by linarith) (by norm_num)

/-! ### The tensor -/

/-- The geometric mean of the bounds with the two outer photons. -/
theorem box_le_softRatio {θ C : ℝ} (hC : 0 ≤ C) {b : ℝ}
    {a : Fin 3 → Fin 4 → ℝ} (h0 : b ≤ C * (4 * ‖a 0‖ / (1 + ‖a‖)) ^ θ)
    (h2 : b ≤ C * (4 * ‖a 2‖ / (1 + ‖a‖)) ^ θ) (hb : 0 ≤ b) :
    b ≤ C * 4 ^ θ * softRatio a ^ (θ / 2) := by
  have hr := softRatio_nonneg a
  refine (pow_le_pow_iff_left₀ hb (by positivity) two_ne_zero).1 ?_
  calc b ^ 2 ≤ C * (4 * ‖a 0‖ / (1 + ‖a‖)) ^ θ * (C * (4 * ‖a 2‖ / (1 + ‖a‖)) ^ θ) := by
        rw [pow_two]; exact mul_le_mul h0 h2 hb (by positivity)
    _ = C ^ 2 * (4 ^ 2 * softRatio a) ^ θ := by
        rw [show (4 : ℝ) ^ 2 * softRatio a = 4 * ‖a 0‖ / (1 + ‖a‖) * (4 * ‖a 2‖ / (1 + ‖a‖)) by
          rw [softRatio]; field_simp, Real.mul_rpow (by positivity) (by positivity)]
        ring
    _ = _ := by
        rw [Real.mul_rpow (by norm_num) hr, mul_pow, mul_pow, ← Real.rpow_mul_natCast hr,
          ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
        push_cast
        ring_nf

/-- A larger mass of the loop makes the photon momenta smaller. -/
theorem scaled_ratio_le {t x y : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    t * x / (1 + t * y) ≤ x / (1 + y) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The interpolation between the softness and the decay. -/
theorem interpolate {θ₁ θ₂ K₁ K₂ d t R : ℝ} (h1 : 1 / 4 ≤ θ₁)
    (h2 : 1 / 16 ≤ θ₂ * (1 - 1 / (4 * θ₁))) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hR : 1 ≤ R) (hd1 : d ≤ K₁ * t ^ (θ₁ / 2)) (hd2 : d ≤ K₂ * R ^ (-θ₂)) :
    d ≤ K₁ ^ (1 / (4 * θ₁)) * K₂ ^ (1 - 1 / (4 * θ₁)) *
      (t ^ (1 / 8 : ℝ) * R ^ (-(1 / 16) : ℝ)) := by
  have hθ : 0 < θ₁ := by linarith
  set l := 1 / (4 * θ₁) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : 0 ≤ 1 - l := by
    rw [hl, sub_nonneg, div_le_one (by positivity)]; linarith
  have hR0 : 0 < R := by linarith
  calc d = d ^ l * d ^ (1 - l) := by
        rw [← Real.rpow_add_of_nonneg hd hl0 hl1, add_sub_cancel, Real.rpow_one]
    _ ≤ (K₁ * t ^ (θ₁ / 2)) ^ l * (K₂ * R ^ (-θ₂)) ^ (1 - l) := by gcongr
    _ = K₁ ^ l * K₂ ^ (1 - l) * (t ^ (1 / 8 : ℝ) * R ^ (-(θ₂ * (1 - l)))) := by
        rw [Real.mul_rpow hK₁ (by positivity), Real.mul_rpow hK₂ (by positivity),
          ← Real.rpow_mul ht, ← Real.rpow_mul hR0.le,
          show θ₁ / 2 * l = 1 / 8 by rw [hl]; field_simp; norm_num, neg_mul]
        ring
    _ ≤ _ := by
        gcongr

/-- The tensor at the momenta of the integrand, with the mass of the loop. -/
theorem BoxBounds.on_path {θ₁ θ₂ : ℝ} (hB : BoxBounds θ₁ θ₂) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ M : ℝ, 1 ≤ M → ∀ a : Fin 3 → Fin 4 → ℝ, a 0 ≠ 0 → ∀ ν,
      ‖box (((M⁻¹ : ℝ) : ℂ) • photon fun j => path (a j)) ν‖ ≤ C * soft a ∧
      ‖box (((M⁻¹ : ℝ) : ℂ) • photon fun j => path (a j)) ν -
        box (((M⁻¹ : ℝ) : ℂ) • photon fun j => castE (a j)) ν‖ ≤ C * (soft a * gain a) := by
  obtain ⟨C₁, h₁⟩ := hB.bound
  obtain ⟨C₂, h₂⟩ := hB.sub_real
  have hθ₁ := hB.one
  have hθ := hB.two
  have hl1 : 0 ≤ 1 - 1 / (4 * θ₁) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hθ₂ : 0 ≤ θ₂ := by
    by_contra! h
    nlinarith
  set K₁ := |C₁| * 4 ^ θ₁ with hK₁
  set K₂ := |C₂| * 4 ^ θ₂ with hK₂
  set K := (2 * K₁) ^ (1 / (4 * θ₁)) * K₂ ^ (1 - 1 / (4 * θ₁)) with hK
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨max K₁ K, le_max_of_le_left hK₁0, fun M hM a ha ν => ?_⟩
  set k := photon fun j => path (a j) with hk
  have hT : Tame k := tame_path a
  have hr : realPart k = photon fun j => castE (a j) := realPart_photon a
  have hM0 : 0 < M := by linarith
  have ht0 : 0 < M⁻¹ := by positivity
  have ht1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hTs := hT.smul ht0.le ht1
  have hR := norm_nonneg a
  have hs0 := soft_nonneg a
  have hrat := softRatio_nonneg a
  have hkR : ‖a‖ ≤ 2 * ‖realPart k‖ := by rw [hr]; exact norm_le_photon a
  -- the bound at any tame momenta which are not larger
  have hbox : ∀ k' : Fin 4 → Fin 4 → ℂ, Tame (((M⁻¹ : ℝ) : ℂ) • k') → ‖a‖ ≤ 2 * ‖k'‖ →
      ‖k' 0‖ ≤ 2 * ‖a 0‖ → ‖k' 3‖ ≤ 2 * ‖a 2‖ →
      ‖box (((M⁻¹ : ℝ) : ℂ) • k') ν‖ ≤ K₁ * softRatio a ^ (θ₁ / 2) := by
    intro k' hT' hn h0 h3
    have key (j : Fin 4) (x : ℝ) (hx : ‖k' j‖ ≤ 2 * x) (hx0 : 0 ≤ x) :
        ‖box (((M⁻¹ : ℝ) : ℂ) • k') ν‖ ≤ |C₁| * (4 * x / (1 + ‖a‖)) ^ θ₁ := by
      refine (h₁ _ hT' ν j).trans ?_
      have e1 : ‖(((M⁻¹ : ℝ) : ℂ) • k') j‖ = M⁻¹ * ‖k' j‖ := by
        rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have e2 : ‖((M⁻¹ : ℝ) : ℂ) • k'‖ = M⁻¹ * ‖k'‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      rw [e1, e2]
      have h : M⁻¹ * ‖k' j‖ / (1 + M⁻¹ * ‖k'‖) ≤ 4 * x / (1 + ‖a‖) := by
        refine (scaled_ratio_le ht0 ht1 (norm_nonneg _) (norm_nonneg _)).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg (k' j), norm_nonneg k']
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) h (by linarith))
        (by positivity) (abs_nonneg _)
    exact box_le_softRatio (abs_nonneg _) (key 0 _ h0 (norm_nonneg _)) (key 3 _ h3 (norm_nonneg _))
      (norm_nonneg _)
  have hre (j : Fin 4) : ‖realPart k j‖ = photonSize a j := by rw [hr, norm_photon_castE]
  have hb1 : ‖box (((M⁻¹ : ℝ) : ℂ) • k) ν‖ ≤ K₁ * softRatio a ^ (θ₁ / 2) :=
    hbox k hTs (hkR.trans (by linarith [norm_realPart_le_norm k]))
      ((hT.norm_le_real 0).trans_eq (by rw [hre]; rfl))
      ((hT.norm_le_real 3).trans_eq (by rw [hre]; rfl))
  have hb2 : ‖box (((M⁻¹ : ℝ) : ℂ) • realPart k) ν‖ ≤ K₁ * softRatio a ^ (θ₁ / 2) := by
    refine hbox (realPart k) ((tame_real hT).smul ht0.le ht1) hkR ?_ ?_
    · rw [hre]; change ‖a 0‖ ≤ _; linarith [norm_nonneg (a 0)]
    · rw [hre]; change ‖a 2‖ ≤ _; linarith [norm_nonneg (a 2)]
  constructor
  · refine hb1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity)
      (le_max_of_le_left hK₁0))
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp hrat (softRatio_le_one a) (by linarith)
      (fun _ h => by exfalso; linarith)
  · rw [← hr]
    have hd2 : ‖box (((M⁻¹ : ℝ) : ℂ) • k) ν - box (((M⁻¹ : ℝ) : ℂ) • realPart k) ν‖ ≤
        K₂ * (1 + ‖a‖) ^ (-θ₂) := by
      have h := h₂ _ hTs ν
      rw [realPart_smul] at h
      refine h.trans ?_
      have e1 : ‖((M⁻¹ : ℝ) : ℂ) • k - ((M⁻¹ : ℝ) : ℂ) • realPart k‖ =
          M⁻¹ * ‖k - realPart k‖ := by
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have e2 : ‖((M⁻¹ : ℝ) : ℂ) • k‖ = M⁻¹ * ‖k‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have h2 : ‖k - realPart k‖ ≤ 2 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).2 hT.norm_sub_real_le_two
      rw [e1, e2]
      have h3 : M⁻¹ * ‖k - realPart k‖ / (1 + M⁻¹ * ‖k‖) ≤ 4 * (1 + ‖a‖)⁻¹ := by
        refine (scaled_ratio_le ht0 ht1 (norm_nonneg _) (norm_nonneg _)).trans ?_
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg (k - realPart k), norm_realPart_le_norm k, norm_nonneg k]
      calc _ ≤ |C₂| * (4 * (1 + ‖a‖)⁻¹) ^ θ₂ :=
            mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) h3 hθ₂)
              (by positivity) (abs_nonneg _)
        _ = _ := by
            rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity), hK₂]
            ring
    have hd1 : ‖box (((M⁻¹ : ℝ) : ℂ) • k) ν - box (((M⁻¹ : ℝ) : ℂ) • realPart k) ν‖ ≤
        2 * K₁ * softRatio a ^ (θ₁ / 2) :=
      (norm_sub_le_of_le hb1 hb2).trans_eq (by ring)
    refine (interpolate hθ₁ hθ (by positivity) hK₂0 (norm_nonneg _) hrat (by linarith)
      hd1 hd2).trans ?_
    rw [← soft_eq, ← hK]
    have hg := rpow_le_gain ha
    refine mul_le_mul (le_max_right _ _) (by gcongr) (by positivity) (le_max_of_le_left hK₁0)

/-! ### The photons -/

theorem norm_prod_four_sub_le {φ ψ : Fin 4 → ℂ} {p : Fin 4 → ℝ} {g : ℝ} (h : ∀ j, ‖φ j‖ ≤ p j)
    (h' : ∀ j, ‖ψ j‖ ≤ p j) (hd : ∀ j, ‖φ j - ψ j‖ ≤ p j * g) :
    ‖∏ j, φ j - ∏ j, ψ j‖ ≤ 4 * ((∏ j, p j) * g) := by
  have hp (j : Fin 4) : 0 ≤ p j := (norm_nonneg _).trans (h j)
  have hm {x y : ℂ} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) : ‖x * y‖ ≤ r * s := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  simp only [Fin.prod_univ_four]
  have e : φ 0 * φ 1 * φ 2 * φ 3 - ψ 0 * ψ 1 * ψ 2 * ψ 3 =
      (φ 0 - ψ 0) * φ 1 * φ 2 * φ 3 + ψ 0 * (φ 1 - ψ 1) * φ 2 * φ 3 +
        ψ 0 * ψ 1 * (φ 2 - ψ 2) * φ 3 + ψ 0 * ψ 1 * ψ 2 * (φ 3 - ψ 3) := by ring
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (hm (hm (hm (hd 0) (h 1)) (h 2)) (h 3)) (hm (hm (hm (h' 0) (hd 1)) (h 2)) (h 3)))
    (hm (hm (hm (h' 0) (h' 1)) (hd 2)) (h 3))) (hm (hm (hm (h' 0) (h' 1)) (h' 2)) (hd 3))).trans_eq
    ?_
  ring

/-- The product of the photon propagators without its constant. -/
noncomputable def photonProd (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  (‖a 0‖ ^ 2 * ‖a 1 - a 0‖ ^ 2 * ‖a 2 - a 1‖ ^ 2 * ‖a 2‖ ^ 2)⁻¹

theorem photons_on_path : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ Λ : ℝ, 0 ≤ μ → μ ≤ Λ →
    ∀ a : Fin 3 → Fin 4 → ℝ, (∀ i, form i a ≠ 0) →
      ‖∏ j, photonReg μ Λ (sqC (photon (fun j => castE (a j)) j))‖ ≤ C * photonProd a ∧
      ‖∏ j, photonReg μ Λ (sqC (photon (fun j => path (a j)) j)) -
        ∏ j, photonReg μ Λ (sqC (photon (fun j => castE (a j)) j))‖ ≤
          C * (photonProd a * gain a) := by
  obtain ⟨C, hC⟩ := photonReg_bound
  set K := |C| * 2 + 2 with hK
  have hC0 := abs_nonneg C
  have hCle := le_abs_self C
  refine ⟨4 * K ^ 4, by positivity, fun μ Λ hμ hΛ a ha => ?_⟩
  set k := photon fun j => path (a j) with hk
  have hT : Tame k := tame_path a
  have hr : realPart k = photon fun j => castE (a j) := realPart_photon a
  have hre (j : Fin 4) : ‖realPart k j‖ = photonSize a j := by rw [hr, norm_photon_castE]
  have hq (j : Fin 4) : 0 < photonSize a j ∧ min 1 (photonSize a j)⁻¹ ≤ gain a := by
    fin_cases j
    exacts [⟨norm_pos_iff.2 (ha 0), min_inv_le_gain ha 0⟩,
      ⟨norm_pos_iff.2 (ha 3), min_inv_le_gain ha 3⟩, ⟨norm_pos_iff.2 (ha 4), min_inv_le_gain ha 4⟩,
      ⟨norm_pos_iff.2 (ha 2), min_inv_le_gain ha 2⟩]
  have hle (j : Fin 4) : photonSize a j ≤ ‖k j‖ := by rw [← hre]; exact norm_realPart_le k j
  have hk0 (j : Fin 4) : k j ≠ 0 := norm_pos_iff.1 ((hq j).1.trans_le (hle j))
  have hr0 (j : Fin 4) : realPart k j ≠ 0 := norm_pos_iff.1 (by rw [hre]; exact (hq j).1)
  set p : Fin 4 → ℝ := fun j => K * (photonSize a j ^ 2)⁻¹ with hp
  have hp0 (j : Fin 4) : 0 ≤ (photonSize a j ^ 2)⁻¹ := by positivity
  have hprod : ∏ j, p j = K ^ 4 * photonProd a := by
    simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, photonProd, Fin.prod_univ_four]
    rfl
  have h1 (j : Fin 4) : ‖photonReg μ Λ (sqC (k j))‖ ≤ p j := by
    refine (norm_photonReg_le hT (hk0 j) hμ hΛ).trans ?_
    have := (hq j).1
    calc _ ≤ 2 / photonSize a j ^ 2 := by gcongr; exact hle j
      _ ≤ _ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (hp0 j)
  have h2 (j : Fin 4) : ‖photonReg μ Λ (sqC (realPart k j))‖ ≤ p j := by
    refine (norm_photonReg_le (tame_real hT) (hr0 j) hμ hΛ).trans ?_
    rw [hre, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (hp0 j)
  have h3 (j : Fin 4) : ‖photonReg μ Λ (sqC (k j)) - photonReg μ Λ (sqC (realPart k j))‖ ≤
      p j * gain a := by
    have hn : 0 < ‖k j‖ := norm_pos_iff.2 (hk0 j)
    have hs := (hq j).1
    have h4 : ‖k j - realPart k j‖ / ‖k j‖ ≤ 2 * gain a := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hq j).2 (by norm_num))
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine le_min ?_ ?_
      · rw [div_le_iff₀ hn]
        have := norm_sub_le (k j) (realPart k j)
        linarith [norm_realPart_le k j]
      · rw [div_eq_mul_inv]
        exact mul_le_mul (hT.norm_sub_real_le_two j) (inv_anti₀ hs (hle j)) (by positivity)
          (by norm_num)
    refine (hC k hT j (hk0 j) μ Λ hμ hΛ).2.trans ?_
    calc _ ≤ |C| * (photonSize a j ^ 2)⁻¹ * (2 * gain a) := by
          rw [div_eq_mul_inv C]
          refine mul_le_mul (mul_le_mul hCle ?_ (by positivity) hC0) h4 (by positivity)
            (by positivity)
          exact inv_anti₀ (by positivity) (by gcongr; exact hle j)
      _ ≤ _ := by
          have := mul_nonneg (hp0 j) (gain_nonneg a)
          simp only [hp, hK]
          nlinarith
  have hP : 0 ≤ photonProd a := by unfold photonProd; positivity
  rw [← hr]
  constructor
  · rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => h2 j).trans ?_
    rw [hprod]
    have : 0 ≤ K ^ 4 * photonProd a := by positivity
    linarith
  · refine (norm_prod_four_sub_le h1 h2 h3).trans_eq ?_
    rw [hprod]; ring

/-! ### The integrand -/

/-- The combination of the leading line in `leadReg`. -/
noncomputable def leadProj (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) : ℂ :=
  1 / 4 * lineLead a ν 0 - 1 / 12 * ∑ l : Fin 3, lineLead a ν l.succ

theorem leadReg_eq (μ Λ M : ℝ) (a : Fin 3 → Fin 4 → ℝ) : leadReg μ Λ M a =
    (∏ j, photonReg μ Λ (sqC (photon (fun j => castE (a j)) j))) *
      ∑ ν : Fin 4 → Fin 4, leadProj a ν *
        box (((M⁻¹ : ℝ) : ℂ) • photon fun j => castE (a j)) ν := rfl

theorem form_ne {a : Fin 3 → Fin 4 → ℝ} (ha : ∀ j, a j ≠ 0) (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 1)
    (i : Fin 5) : form i a ≠ 0 := by
  fin_cases i
  exacts [ha 0, ha 1, ha 2, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

/-- **The pointwise bound**, uniform in all regulators. -/
theorem kernelReg_sub_lead_of {θ₁ θ₂ : ℝ} (hB : BoxBounds θ₁ θ₂) :
    ∃ C : ℝ, ∀ μ Λ M : ℝ, 0 ≤ μ → μ ≤ Λ → 1 ≤ M →
      ∀ a : Fin 3 → Fin 4 → ℝ, (∀ j, a j ≠ 0) → a 1 ≠ a 0 → a 2 ≠ a 1 →
        ‖kernelReg μ Λ M (fun j => path (a j)) - leadReg μ Λ M a‖ ≤ C * majorant a := by
  obtain ⟨Cb, hCb, hbox⟩ := hB.on_path
  obtain ⟨Cp, hCp, hphot⟩ := photons_on_path
  obtain ⟨C₁, h₁⟩ := lineProj_bound
  obtain ⟨C₂, h₂⟩ := lineLead_bound
  obtain ⟨C₃, h₃⟩ := lineProj_sub_lead
  refine ⟨256 * (Cp * |C₁| * Cb + Cp * |C₃| * Cb + Cp * |C₂| * Cb),
    fun μ Λ M hμ hΛ hM a ha h1 h2 => ?_⟩
  obtain ⟨hp, hp'⟩ := hphot μ Λ hμ hΛ a (form_ne ha h1 h2)
  have hb (ν) := (hbox M hM a (ha 0) ν).1
  have hb' (ν) := (hbox M hM a (ha 0) ν).2
  set X := (‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹ with hX
  have hX0 : 0 ≤ X := by positivity
  have hg0 := gain_nonneg a
  have hs0 := soft_nonneg a
  have hP0 : 0 ≤ photonProd a := by unfold photonProd; positivity
  have hl₁ (ν) : ‖lineProj (fun j => path (a j)) ν‖ ≤ |C₁| * X :=
    (h₁ a ha ν).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
  have hl₂ (ν) : ‖leadProj a ν‖ ≤ |C₂| * X :=
    (h₂ a ha ν).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
  have hl₃ (ν) : ‖lineProj (fun j => path (a j)) ν - leadProj a ν‖ ≤ |C₃| * X * gain a :=
    (h₃ a ha ν).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
      (min_sum_inv_le_gain ha) (by positivity) (by positivity))
  have hm : majorant a = photonProd a * X * soft a * gain a := by
    rw [majorant, size, photonProd, hX]; ring
  rw [leadReg_eq, kernelReg, hm]
  set P := ∏ j, photonReg μ Λ (sqC (photon (fun j => path (a j)) j))
  set P' := ∏ j, photonReg μ Λ (sqC (photon (fun j => castE (a j)) j))
  set L := lineProj fun j => path (a j)
  set L' := leadProj a
  set B := box (((M⁻¹ : ℝ) : ℂ) • photon fun j => path (a j))
  set B' := box (((M⁻¹ : ℝ) : ℂ) • photon fun j => castE (a j))
  have hsum {F : (Fin 4 → Fin 4) → ℂ} {r : ℝ} (h : ∀ ν, ‖F ν‖ ≤ r) : ‖∑ ν, F ν‖ ≤ 256 * r :=
    (norm_sum_le_of_le _ fun ν _ => h ν).trans_eq (by simp)
  have hmul {x y : ℂ} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) : ‖x * y‖ ≤ r * s := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have e : P * ∑ ν, L ν * B ν - P' * ∑ ν, L' ν * B' ν =
      (P - P') * ∑ ν, L ν * B ν + P' * ∑ ν, (L ν - L' ν) * B ν +
        P' * ∑ ν, L' ν * (B ν - B' ν) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le
    (hmul hp' (hsum fun ν => hmul (hl₁ ν) (hb ν))) (hmul hp (hsum fun ν => hmul (hl₃ ν) (hb ν))))
    (hmul hp (hsum fun ν => hmul (hl₂ ν) (hb' ν)))).trans_eq ?_
  ring

/-! ### Without photon regulators -/

theorem tendsto_photonReg (s : ℂ) :
    Tendsto (fun Λ : ℝ => photonReg 0 Λ s) atTop (𝓝 s⁻¹) := by
  have h : Tendsto (fun Λ : ℝ => (s + (Λ : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f := fun Λ : ℝ => Λ ^ 2 - ‖s‖) (fun Λ => ?_)
      ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds)
    have := norm_sub_norm_le ((Λ : ℂ) ^ 2) (-s)
    rw [norm_neg, sub_neg_eq_add, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      add_comm] at this
    exact this
  simpa [photonReg] using (tendsto_const_nhds (x := s⁻¹)).sub h

/-- The leading part without photon regulators. -/
noncomputable def lead (a : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (∏ j, (sqC (photon (fun j => castE (a j)) j))⁻¹) *
    ∑ ν : Fin 4 → Fin 4, leadProj a ν * box (photon fun j => castE (a j)) ν

theorem tendsto_leadReg (a : Fin 3 → Fin 4 → ℝ) :
    Tendsto (fun Λ : ℝ => leadReg 0 Λ 1 a) atTop (𝓝 (lead a)) := by
  simp only [leadReg_eq, inv_one, ofReal_one, one_smul]
  exact (tendsto_finsetProd _ fun j _ => tendsto_photonReg _).mul_const _

theorem tendsto_kernelReg (z : Fin 3 → Fin 4 → ℂ) :
    Tendsto (fun Λ : ℝ => kernelReg 0 Λ 1 z) atTop (𝓝 (kernel z)) := by
  simp only [kernelReg, inv_one, ofReal_one, one_smul]
  exact (tendsto_finsetProd _ fun j _ => tendsto_photonReg _).mul_const _

theorem sum_lead_turn (a : Fin 3 → Fin 4 → ℝ) : ∑ n, lead (turn n a) = 0 := by
  have h := tendsto_finsetSum Finset.univ fun n (_ : n ∈ Finset.univ) => tendsto_leadReg (turn n a)
  simp only [sum_leadReg_turn] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The pointwise bound without photon regulators, with the explicit leading part. -/
theorem kernel_sub_lead_le {θ₁ θ₂ : ℝ} (hB : BoxBounds θ₁ θ₂) :
    ∃ C : ℝ, ∀ a : Fin 3 → Fin 4 → ℝ, (∀ j, a j ≠ 0) → a 1 ≠ a 0 → a 2 ≠ a 1 →
      ‖kernel (fun j => path (a j)) - lead a‖ ≤ C * majorant a := by
  obtain ⟨C, hC⟩ := kernelReg_sub_lead_of hB
  refine ⟨C, fun a ha h1 h2 => ?_⟩
  refine le_of_tendsto ((tendsto_kernelReg _).sub (tendsto_leadReg a)).norm ?_
  filter_upwards [eventually_ge_atTop 0] with Λ hΛ
  exact hC 0 Λ 1 le_rfl hΛ le_rfl a ha h1 h2

/-- **The same without photon regulators.** -/
theorem kernel_sub_lead_of {θ₁ θ₂ : ℝ} (hB : BoxBounds θ₁ θ₂) :
    ∃ (C : ℝ) (h : (Fin 3 → Fin 4 → ℝ) → ℂ), (∀ a, ∑ n, h (turn n a) = 0) ∧
      ∀ᵐ a : Fin 3 → Fin 4 → ℝ, ‖kernel (fun j => path (a j)) - h a‖ ≤ C * majorant a := by
  obtain ⟨C, hC⟩ := kernel_sub_lead_le hB
  refine ⟨C, lead, sum_lead_turn, ?_⟩
  filter_upwards [ae_form_ne] with a ha
  refine hC a (fun j => ?_) (sub_ne_zero.1 (ha 3)) (sub_ne_zero.1 (ha 4))
  fin_cases j
  exacts [ha 0, ha 1, ha 2]

end QED.FourLoop.InnerLight

end
