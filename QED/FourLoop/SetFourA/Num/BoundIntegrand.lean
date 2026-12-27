/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundPairs
public import QED.FourLoop.SetFourA.Num.BoundNumer
public import QED.FourLoop.SetFourA.Num.BoundLoopFun

/-!
# The complex integrand and its bound

`weightedC M r w s` is the continuation of the weighted integrand: `M`, `r`, `w` are complex and `s`
stands for the square root of the area factor. The powers of the lengths are combined with those of
the measure (`lengthFactor`), so that nothing is singular at ratio zero.

`norm_weightedC_le` bounds it by the estimates of its factors: the electron estimates of the three
pairs, the bounds of the loop functions, and the bound of the vacuum polarizations.
-/

@[expose] public section

open Complex Equiv

namespace QED.FourLoop.SetFourA.Num.Bound

/-! ### Definitions -/

/-- The three lengths. -/
noncomputable def sideC (M r w : ℂ) : Fin 3 → ℂ := ![r * M, M, longRatio r w * M]

/-- The three cosines; the index is the side which does not take part. -/
noncomputable def cosineC (r w : ℂ) : Fin 3 → ℂ :=
  ![cosMiddleLong r w, cosShortLong r w, cosShortMiddle r w]

/-- One if the kernel has the square of the third length in its denominator. -/
def thirdPower (i : Fin 12) : ℕ := if (i : ℕ) = 8 then 0 else 2

/-- The power of the scale. -/
def scalePower (i : Fin 12) : ℕ := if (i : ℕ) < 4 then 2 else 4

/-- The exponent of the side `k` in the assignment `σ`. -/
def sideExponent (σ : Perm (Fin 3)) (d e j : ℕ) (k : Fin 3) : ℤ :=
  (![(d : ℤ) - 3, (e : ℤ) - 3, -(j : ℤ)] : Fin 3 → ℤ) (σ.symm k)

/-- The powers of the ratios `r` and `L`, together with those of the measure. -/
noncomputable def lengthFactor (r L : ℂ) (σ : Perm (Fin 3)) (d e j : ℕ) : ℂ :=
  r ^ (sideExponent σ d e j 0 + 3).toNat * L ^ (sideExponent σ d e j 2 + 1)

/-- A numerator with the powers of the lengths, for one assignment of the three sides. -/
noncomputable def electronC (M r w : ℂ) (σ : Perm (Fin 3)) (i : Fin 12) : ℂ :=
  ((numTerms i).map fun a ↦
    a.c.eval (1 - decay (sideC M r w (σ 0)) ^ 2) (1 - decay (sideC M r w (σ 1)) ^ 2)
      (decay (sideC M r w (σ 0)) * decay (sideC M r w (σ 1)))
      (angleRemainder ((1 - decay (sideC M r w (σ 0)) ^ 2) * (1 - decay (sideC M r w (σ 1)) ^ 2))
        (decay (sideC M r w (σ 0)) * decay (sideC M r w (σ 1))) (cosineC r w (σ 2)))
      (cosineC r w (σ 2)) *
    lengthFactor r (longRatio r w) σ a.d a.e (thirdPower i)).sum

/-- The loop function for one assignment. -/
noncomputable def loopOrderC (M r w : ℂ) (σ : Perm (Fin 3)) (i : Fin 12) : ℂ :=
  loopFunC (sideC M r w (σ 0) ^ 2) (sideC M r w (σ 1) ^ 2) (sideC M r w (σ 2) ^ 2) i

/-- The sum of the vacuum polarizations. -/
noncomputable def photonSumC (M r w : ℂ) : ℂ := ∑ k, photonC (sideC M r w k ^ 2)

/-- **The complex integrand.** -/
noncomputable def weightedC (M r w s : ℂ) : ℂ :=
  s / (48 * Real.pi) *
    (∑ σ : Perm (Fin 3), ∑ i, M ^ scalePower i * electronC M r w σ i * loopOrderC M r w σ i) *
    photonSumC M r w

/-! ### The bound -/

theorem PairBound.symm {Q₁ Q₂ t : ℂ} {κ ζ T Ω : ℝ} (h : PairBound Q₁ Q₂ t κ ζ T Ω) :
    PairBound Q₂ Q₁ t κ ζ T Ω := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨h₂, h₁, ?_, h₄, ?_, ?_⟩
  · rwa [mul_comm]
  · rwa [mul_comm (decay Q₂)]
  · rwa [mul_comm (decay Q₂), mul_comm (1 - decay Q₂ ^ 2)]

/-- The electron estimates of the three pairs of sides. -/
structure ElectronBound (M r w : ℂ) (κ ζ T Ω : ℝ) : Prop where
  /-- Short and middle side. -/
  shortMiddle : PairBound (r * M) M (cosShortMiddle r w) κ ζ T Ω
  /-- Short and long side. -/
  shortLong : PairBound (r * M) (longRatio r w * M) (cosShortLong r w) κ ζ T Ω
  /-- Middle and long side. -/
  middleLong : PairBound M (longRatio r w * M) (cosMiddleLong r w) κ ζ T Ω

theorem ElectronBound.order {M r w : ℂ} {κ ζ T Ω : ℝ} (h : ElectronBound M r w κ ζ T Ω)
    (σ : Perm (Fin 3)) :
    PairBound (sideC M r w (σ 0)) (sideC M r w (σ 1)) (cosineC r w (σ 2)) κ ζ T Ω := by
  have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      PairBound (sideC M r w a) (sideC M r w b) (cosineC r w c) κ ζ T Ω := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact h.shortMiddle
      | exact h.shortMiddle.symm
      | exact h.shortLong
      | exact h.shortLong.symm
      | exact h.middleLong
      | exact h.middleLong.symm
  exact key _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))

/-- The exponents of the ratios are small. -/
theorem sideExponent_mem (σ : Perm (Fin 3)) {d e j : ℕ} (hd : d ≤ 4) (he : e ≤ 4) (hj : j ≤ 2)
    (k : Fin 3) : sideExponent σ d e j k ∈ Set.Icc (-3 : ℤ) 1 := by
  rw [sideExponent]
  generalize σ.symm k = l
  fin_cases l <;> simp <;> omega

theorem norm_lengthFactor_le {r L : ℂ} {R l : ℝ} (hR : 1 ≤ R) (hr : ‖r‖ ≤ R) (hl : 1 ≤ l)
    (hL : ‖L‖ ≤ l) (hL' : l⁻¹ ≤ ‖L‖) (σ : Perm (Fin 3)) {d e j : ℕ} (hd : d ≤ 4) (he : e ≤ 4)
    (hj : j ≤ 2) : ‖lengthFactor r L σ d e j‖ ≤ R ^ 4 * l ^ 2 := by
  have h₀ := sideExponent_mem σ hd he hj 0
  have h₂ := sideExponent_mem σ hd he hj 2
  rw [lengthFactor, norm_mul, norm_pow, norm_zpow]
  have l0 : 0 < l := by linarith
  have p : 0 < ‖L‖ := (inv_pos.2 l0).trans_le hL'
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · calc _ ≤ R ^ (sideExponent σ d e j 0 + 3).toNat := by gcongr
      _ ≤ R ^ 4 := pow_le_pow_right₀ hR (by have := h₀.2; omega)
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, n = sideExponent σ d e j 2 + 1 := ⟨_, rfl⟩
    rw [← hn]
    have n₁ : -2 ≤ n := by have := h₂.1; omega
    have n₂ : n ≤ 2 := by have := h₂.2; omega
    rcases le_total 0 n with h | h
    · calc ‖L‖ ^ n ≤ l ^ n := zpow_le_zpow_left₀ h p.le hL
        _ ≤ l ^ (2 : ℤ) := zpow_le_zpow_right₀ hl n₂
        _ = _ := by norm_cast
    · calc ‖L‖ ^ n = (‖L‖⁻¹) ^ (-n) := by rw [inv_zpow', neg_neg]
        _ ≤ l ^ (-n) := zpow_le_zpow_left₀ (by omega) (by positivity) (inv_le_of_inv_le₀ l0 hL')
        _ ≤ l ^ (2 : ℤ) := zpow_le_zpow_right₀ hl (by omega)
        _ = _ := by norm_cast

theorem numTerms_small : ∀ i, ∀ a ∈ numTerms i, a.d ≤ 4 ∧ a.e ≤ 4 := by
  intro i a ha
  have := numTerms_degree i a ha
  split_ifs at this <;> omega

/-- A sum over a list, term by term. -/
theorem norm_sum_map_le {ι : Type*} (l : List ι) (f : ι → ℂ) (g : ι → ℚ) {K : ℝ}
    (h : ∀ a ∈ l, ‖f a‖ ≤ g a * K) : ‖(l.map f).sum‖ ≤ ((l.map g).sum : ℚ) * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb])))

/-- The numerators, with `2` and `3` as bounds of the shrink factors. -/
theorem norm_electronC_le {M r w : ℂ} {κ ζ R l : ℝ} {T Ω : ℚ} (hζ : 0 ≤ ζ)
    (h : ElectronBound M r w κ ζ T Ω) (hR : 1 ≤ R) (hr : ‖r‖ ≤ R) (hl : 1 ≤ l)
    (hL : ‖longRatio r w‖ ≤ l) (hL' : l⁻¹ ≤ ‖longRatio r w‖) (σ : Perm (Fin 3)) (i : Fin 12) :
    ‖electronC M r w σ i‖ ≤ (rowSize 2 3 Ω T i : ℚ) * (R ^ 4 * l ^ 2) := by
  have hp := h.order σ
  have rest : ∀ {A : ℂ}, ‖A‖ ≤ 2 → ‖1 - A‖ ≤ ((3 : ℚ) : ℝ) := fun hA ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    push_cast
    linarith
  refine norm_sum_map_le _ _ _ fun a ha ↦ ?_
  obtain ⟨hd, he⟩ := numTerms_small i a ha
  rw [norm_mul]
  have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  have t := Poly.norm_eval_le (a := 2) (b := 3) (T := T) (Ω := Ω)
    (h2 ▸ hp.shrink_left) (h2 ▸ hp.shrink_right) (rest hp.shrink_left) (rest hp.shrink_right)
    (hp.product.trans (by linarith)) hp.remainder hp.cosine a.c
  refine mul_le_mul t ?_ (norm_nonneg _) ((norm_nonneg _).trans t)
  refine norm_lengthFactor_le hR hr hl hL hL' σ hd he ?_
  rw [thirdPower]
  split_ifs <;> norm_num

/-- The coefficients of the loop functions, with `f / |M|²` in the last eight. -/
def loopWeight (S f : ℚ) : Fin 12 → ℚ :=
  ![8, 8, 8 * S + 10, 8 * S + 10, 16 * f, 16 * f, 16 * f, 8 * f, 8 * f, 160 * f, 32 * f, 32 * f]

/-- The sum over the twelve kernels of the bounds of numerator and loop function. -/
def kernelTotal (S f T Ω : ℚ) : ℚ := ∑ i, rowSize 2 3 Ω T i * loopWeight S f i

theorem rowSize_nonneg {T Ω : ℚ} (hT : 0 ≤ T) (hΩ : 0 ≤ Ω) (i : Fin 12) : 0 ≤ rowSize 2 3 Ω T i :=
  List.sum_nonneg (by
    simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩
    exact Poly.size_nonneg (by norm_num) (by norm_num) hΩ hT a.c)

/-- **The bound of the complex integrand.** The loop functions are bounded by `Λ` times the weights,
with `1 / |M|²` in the last eight. -/
theorem norm_weightedC_le {M r w s : ℂ} {κ ζ R l G Λ P : ℝ} {S f T Ω : ℚ} (hM : M ≠ 0)
    (hζ : 0 ≤ ζ) (hT : 0 ≤ T) (hΩ : 0 ≤ Ω)
    (h : ElectronBound M r w κ ζ T Ω) (hR : 1 ≤ R) (hr : ‖r‖ ≤ R) (hl : 1 ≤ l)
    (hL : ‖longRatio r w‖ ≤ l) (hL' : l⁻¹ ≤ ‖longRatio r w‖) (hs : ‖s‖ ≤ 2 * G)
    (hloop : ∀ σ i, ‖loopOrderC M r w σ i‖ ≤
      Λ * ((loopWeight S f i : ℚ) / ‖M‖ ^ (scalePower i - 2)))
    (hP : ‖photonSumC M r w‖ ≤ P) :
    ‖weightedC M r w s‖ ≤
      2 * G / (8 * Real.pi) * (R ^ 4 * l ^ 2 * (kernelTotal S f T Ω : ℚ) * Λ * ‖M‖ ^ 2) * P := by
  have hMn : 0 < ‖M‖ := norm_pos_iff.2 hM
  have hpi := Real.pi_pos
  have term : ∀ σ i, ‖M ^ scalePower i * electronC M r w σ i * loopOrderC M r w σ i‖ ≤
      R ^ 4 * l ^ 2 * ((rowSize 2 3 Ω T i * loopWeight S f i : ℚ) : ℝ) * Λ * ‖M‖ ^ 2 := by
    intro σ i
    have e := norm_electronC_le hζ h hR hr hl hL hL' σ i
    have hn : (0 : ℝ) ≤ (rowSize 2 3 Ω T i : ℚ) := Rat.cast_nonneg.2 (rowSize_nonneg hT hΩ i)
    have hp : ‖M‖ ^ scalePower i = ‖M‖ ^ 2 * ‖M‖ ^ (scalePower i - 2) := by
      rw [← pow_add]
      congr 1
      rw [scalePower]
      split_ifs <;> rfl
    rw [norm_mul, norm_mul, norm_pow]
    calc _ ≤ ‖M‖ ^ scalePower i * ((rowSize 2 3 Ω T i : ℚ) * (R ^ 4 * l ^ 2)) *
          (Λ * ((loopWeight S f i : ℚ) / ‖M‖ ^ (scalePower i - 2))) := by
          gcongr
          exact hloop σ i
      _ = _ := by
          rw [hp]
          push_cast
          field_simp
  have total : ‖∑ σ : Perm (Fin 3), ∑ i, M ^ scalePower i * electronC M r w σ i *
      loopOrderC M r w σ i‖ ≤
        6 * (R ^ 4 * l ^ 2 * (kernelTotal S f T Ω : ℚ) * Λ * ‖M‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (R ^ 4 * l ^ 2 * (kernelTotal S f T Ω : ℚ) * Λ * ‖M‖ ^ 2) fun σ _ ↦ ?_).trans_eq ?_
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ term σ i).trans_eq ?_)
      rw [kernelTotal, Rat.cast_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      norm_num [Nat.factorial]
  have hd : ‖(48 * Real.pi : ℂ)‖ = 48 * Real.pi := by
    rw [norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hpi.le]
  have hsn := (norm_nonneg s).trans hs
  rw [weightedC, norm_mul, norm_mul, norm_div, hd]
  calc _ ≤ 2 * G / (48 * Real.pi) *
        (6 * (R ^ 4 * l ^ 2 * (kernelTotal S f T Ω : ℚ) * Λ * ‖M‖ ^ 2)) * P := by
        gcongr
        exact mul_nonneg (div_nonneg hsn (by positivity)) ((norm_nonneg _).trans total)
    _ = _ := by
        field_simp
        ring

end QED.FourLoop.SetFourA.Num.Bound
