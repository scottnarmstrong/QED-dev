/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundLoopFun
public import QED.FourLoop.SetFourA.Num.BoundCore
public import QED.FourLoop.SetFourA.Num.BoundEdge

/-!
# The twelve loop functions in the four complex domains

The squares of the three lengths are `(r M)²`, `M²` and `((1 + r w) M)²` (`lengthSquares`), and one
of the variables `M`, `r`, `w` is complex. `LoopDomain κ U q S s` says that the denominators are at
least `κ` times real denominators with the weights `q²`, `U²`, `U²`, and that the sum of the moduli
of the squares is at most `S U²`. It is proved

* for a complex scale (`scale_loopDomain`) and a complex ratio (`ratio_loopDomain`),
* for a complex ratio near zero (`core_loopDomain`),
* for a complex angular variable (`edge_loopDomain`),

with the hypotheses of the electron estimates. `LoopDomain.norm_le` is the resulting bound of the
twelve loop functions, for all orders of the lengths.
-/

@[expose] public section

open Complex ComplexConjugate MeasureTheory
open QED.TotalProof.Lbl (feynTri)

namespace QED.FourLoop.SetFourA.Num.Bound

/-! ### Constants -/

/-- Factor of the loop denominators for a complex scale or ratio. -/
noncomputable def wideLoopFactor : ℝ := ratioFactor

/-- Factor of the loop denominators in the core and in the angular domain. -/
noncomputable def halfLoopFactor : ℝ := 1 / 2

/-- Bound for the sum of the squares for a complex scale. -/
noncomputable def scaleSquareSum : ℝ := 6

/-- Bound for the sum of the squares for a complex ratio. -/
noncomputable def ratioSquareSum : ℝ := 93 / 10

/-- Bound for the sum of the squares in the core domain. -/
noncomputable def coreSquareSum : ℝ := 29

/-- Bound for the sum of the squares in the angular domain. -/
noncomputable def edgeSquareSum : ℝ := 38

/-- Bound for the integrals of the inverse squares of the real denominators. -/
noncomputable def loopIntegralBound (U q : ℝ) : ℝ :=
  min (1 / 2) (64 * (1 + max 0 (Real.log U)) / (U ^ 2 * (1 + q ^ 2)))

/-! ### Domains -/

/-- The squares of the short, the middle and the long length. -/
noncomputable def lengthSquares (M r w : ℂ) : Fin 3 → ℂ :=
  ![(r * M) ^ 2, M ^ 2, (longRatio r w * M) ^ 2]

/-- What the bound of the loop functions needs. -/
structure LoopDomain (κ U q S : ℝ) (s : Fin 3 → ℂ) : Prop where
  /-- The factor is positive. -/
  factor_pos : 0 < κ
  /-- The factor is at most one. -/
  factor_le : κ ≤ 1
  /-- The large weight is positive. -/
  long_pos : 0 < U
  /-- The small weight is nonnegative. -/
  short_nonneg : 0 ≤ q
  /-- The small weight is at most the large one. -/
  short_le : q ≤ U
  /-- The comparison of the denominators. -/
  sides : LoopSides κ (q ^ 2) (U ^ 2) (U ^ 2) (s 0) (s 1) (s 2)
  /-- The sum of the squares. -/
  sum_le : ‖s 0‖ + ‖s 1‖ + ‖s 2‖ ≤ S * U ^ 2

theorem LoopIntegrals.swap {J u₁ u₂ u₃ : ℝ} (h : LoopIntegrals J u₁ u₂ u₃) :
    LoopIntegrals J u₁ u₃ u₂ :=
  ⟨fun _ _ _ k ↦ h.boundA _ _ _ (by tauto), fun _ _ k ↦ h.boundB _ _ (by tauto)⟩

theorem LoopIntegrals.rotate {J u₁ u₂ u₃ : ℝ} (h : LoopIntegrals J u₁ u₂ u₃) :
    LoopIntegrals J u₃ u₁ u₂ :=
  ⟨fun _ _ _ k ↦ h.boundA _ _ _ (by tauto), fun _ _ k ↦ h.boundB _ _ (by tauto)⟩

/-- **The bound of the twelve loop functions**, for all orders of the three squares. -/
theorem LoopDomain.norm_le {κ U q S : ℝ} {s : Fin 3 → ℂ} (h : LoopDomain κ U q S s)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 12) :
    ‖loopFunC (s (σ 0)) (s (σ 1)) (s (σ 2)) i‖ ≤
      κ⁻¹ ^ 3 * (loopCoeff S U i * loopIntegralBound U q) := by
  have hq : q ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ h.short_nonneg h.short_le 2
  have hw : LoopWeights U (q ^ 2) (U ^ 2) (U ^ 2) := by
    constructor <;> nlinarith [sq_nonneg q, sq_nonneg U]
  have hJ : LoopIntegrals (loopIntegralBound U q) (q ^ 2) (U ^ 2) (U ^ 2) :=
    loopIntegrals_short hq fun k ↦ le_min (Tail.integral_shortForm_le_half U q k)
      (Tail.integral_shortForm_le h.long_pos h.short_nonneg h.short_le k)
  have key : ∀ {u₁ u₂ u₃ : ℝ} {s₁ s₂ s₃ : ℂ}, LoopWeights U u₁ u₂ u₃ →
      LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃ → LoopIntegrals (loopIntegralBound U q) u₁ u₂ u₃ →
      ‖s₁‖ + ‖s₂‖ + ‖s₃‖ = ‖s 0‖ + ‖s 1‖ + ‖s 2‖ →
      ‖loopFunC s₁ s₂ s₃ i‖ ≤ κ⁻¹ ^ 3 * (loopCoeff S U i * loopIntegralBound U q) :=
    fun a b c d ↦ norm_loopFunC_le a h.factor_pos h.factor_le h.long_pos b (d ▸ h.sum_le) c i
  have hs := h.sides
  have o : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
    revert σ
    decide
  rcases o with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rw [a, b, c]
  · exact key hw hs hJ rfl
  · exact key hw.swap hs.swap hJ.swap (by ring)
  · exact key hw.rotate.rotate.swap hs.rotate.rotate.swap hJ.rotate.rotate.swap (by ring)
  · exact key hw.rotate.rotate hs.rotate.rotate hJ.rotate.rotate (by ring)
  · exact key hw.rotate hs.rotate hJ.rotate (by ring)
  · exact key hw.rotate.swap hs.rotate.swap hJ.rotate.swap (by ring)

/-! ### Comparison in a sector -/

/-- The comparison of the denominators, if the three squares lie in one sector. -/
theorem loopSides_of_sector {θ κ u₁ u₂ u₃ : ℝ} {s₁ s₂ s₃ : ℂ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi)
    (hκ : 0 ≤ κ) (hc : κ ≤ Real.cos (θ / 2)) (m₁ : s₁ ∈ Sector θ) (m₂ : s₂ ∈ Sector θ)
    (m₃ : s₃ ∈ Sector θ) (l₁ : u₁ ≤ ‖s₁‖) (l₂ : u₂ ≤ ‖s₂‖) (l₃ : u₃ ≤ ‖s₃‖) :
    LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃ := by
  refine ⟨fun a b c ha hb hc' ↦ ?_⟩
  have k := cos_mul_le_norm_one_add h₀ h₁ ha.1 hb.1 hc'.1 m₁ m₂ m₃
  rw [mul_comm s₁, mul_comm s₂, mul_comm s₃]
  refine le_trans ?_ k
  have := ha.1; have := hb.1; have := hc'.1
  calc _ ≤ κ * (1 + ‖s₁‖ * a + ‖s₂‖ * b + ‖s₃‖ * c) := by gcongr
    _ = κ * (1 + a * ‖s₁‖ + b * ‖s₂‖ + c * ‖s₃‖) := by ring
    _ ≤ _ := by gcongr

theorem LoopSides.conj {κ u₁ u₂ u₃ : ℝ} {s₁ s₂ s₃ : ℂ} (h : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃) :
    LoopSides κ u₁ u₂ u₃ (conj s₁) (conj s₂) (conj s₃) := by
  refine ⟨fun a b c ha hb hc ↦ (h.lower a b c ha hb hc).trans_eq ?_⟩
  rw [← norm_conj]
  simp

/-- The complex conjugate of all variables. -/
theorem lengthSquares_conj (M r w : ℂ) (i : Fin 3) :
    lengthSquares (conj M) (conj r) (conj w) i = conj (lengthSquares M r w i) := by
  fin_cases i <;> simp [lengthSquares, longRatio]

theorem LoopDomain.conj {κ U q S : ℝ} {M r w : ℂ}
    (h : LoopDomain κ U q S (lengthSquares (conj M) (conj r) (conj w))) :
    LoopDomain κ U q S (lengthSquares M r w) := by
  refine ⟨h.factor_pos, h.factor_le, h.long_pos, h.short_nonneg, h.short_le, ?_, ?_⟩
  · simpa only [lengthSquares_conj, conj_conj] using h.sides.conj
  · simpa only [lengthSquares_conj, norm_conj] using h.sum_le

/-- The squares of the elements of a sector. -/
theorem sq_mem_sector {d : ℝ} (h₀ : 0 ≤ d) (h₁ : 2 * d < Real.pi) {z : ℂ} (h : z ∈ Sector d) :
    z ^ 2 ∈ Sector (2 * d) := by
  rw [pow_two, two_mul]
  exact sector_mul h₀ h₀ (by linarith) h h

/-! ### The scale -/

private theorem scale_upper {M : ℂ} (hM : 0 < ‖M‖) (hre : ratioFactor * ‖M‖ ≤ M.re)
    (hi : 0 ≤ M.im) {r w : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    LoopDomain wideLoopFactor ‖M‖ (r * ‖M‖) scaleSquareSum (lengthSquares M r w) := by
  have hκ : (0 : ℝ) < ratioFactor := by norm_num [ratioFactor]
  have hMr : 0 < M.re := (mul_pos hκ hM).trans_le hre
  have a₀ : 0 ≤ arg M := arg_nonneg_iff.2 hi
  have a₁ : arg M < Real.pi / 2 := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hMr))).2
  have hp := Real.pi_pos
  have mM : M ∈ Sector (arg M) := mem_sector_of_arg (by linarith) a₀ le_rfl
  have m₂ := sq_mem_sector a₀ (by linarith) mM
  have e₁ : ((r : ℂ) * M) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * M ^ 2 := by push_cast; ring
  have e₃ : (longRatio r w * M) ^ 2 = (((1 + r * w) ^ 2 : ℝ) : ℂ) * M ^ 2 := by
    rw [longRatio]; push_cast; ring
  have hL : 1 ≤ 1 + r * w := by have := mul_nonneg hr₀.le h₀; linarith
  have hL' : 1 + r * w ≤ 2 := by have := mul_le_of_le_one_right hr₀.le h₁; linarith
  have n₁ : ‖((r : ℂ) * M) ^ 2‖ = r ^ 2 * ‖M‖ ^ 2 := by
    rw [e₁, norm_mul, norm_real, Real.norm_of_nonneg (sq_nonneg r), norm_pow]
  have n₃ : ‖(longRatio r w * M) ^ 2‖ = (1 + r * w) ^ 2 * ‖M‖ ^ 2 := by
    rw [e₃, norm_mul, norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_pow]
  refine ⟨hκ, by norm_num [wideLoopFactor, ratioFactor], hM, by positivity,
    mul_le_of_le_one_left hM.le hr₁, ?_, ?_⟩
  · refine loopSides_of_sector (θ := 2 * arg M) (by linarith) (by linarith) hκ.le ?_ ?_ m₂ ?_ ?_ ?_
      ?_
    · rw [mul_div_cancel_left₀ _ two_ne_zero, cos_arg (norm_pos_iff.1 hM), wideLoopFactor,
        le_div_iff₀ hM]
      exact hre
    · change ((r : ℂ) * M) ^ 2 ∈ _
      rw [e₁]
      exact sector_smul (sq_nonneg r) m₂
    · change (longRatio r w * M) ^ 2 ∈ _
      rw [e₃]
      exact sector_smul (sq_nonneg _) m₂
    · change _ ≤ ‖((r : ℂ) * M) ^ 2‖
      rw [n₁, mul_pow]
    · change _ ≤ ‖M ^ 2‖
      rw [norm_pow]
    · change _ ≤ ‖(longRatio r w * M) ^ 2‖
      rw [n₃]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hL)
  · change ‖((r : ℂ) * M) ^ 2‖ + ‖M ^ 2‖ + ‖(longRatio r w * M) ^ 2‖ ≤ _
    rw [n₁, n₃, norm_pow, scaleSquareSum]
    have k₁ : r ^ 2 ≤ 1 := pow_le_one₀ hr₀.le hr₁
    have k₂ : (1 + r * w) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) hL' 2
    nlinarith [sq_nonneg ‖M‖]

/-- **The loop denominators for a complex scale.** -/
theorem scale_loopDomain {M : ℂ} (hM : 0 < ‖M‖) (hre : ratioFactor * ‖M‖ ≤ M.re) {r w : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    LoopDomain wideLoopFactor ‖M‖ (r * ‖M‖) scaleSquareSum (lengthSquares M r w) := by
  rcases le_total 0 M.im with h | h
  · exact scale_upper hM hre h hr₀ hr₁ h₀ h₁
  · refine LoopDomain.conj ?_
    have := scale_upper (M := conj M) (by rwa [norm_conj]) (by rwa [norm_conj, conj_re])
      (by rw [conj_im]; linarith) hr₀ hr₁ h₀ h₁
    simpa only [norm_conj, conj_ofReal] using this

/-! ### The ratio -/

theorem norm_longRatio_le {R : ℝ} {r w : ℂ} (hr : ‖r‖ ≤ R) (hw : ‖w‖ ≤ 1) :
    ‖longRatio r w‖ ≤ 1 + R := by
  rw [longRatio]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul]
  have := mul_le_of_le_one_right (norm_nonneg r) hw
  linarith

private theorem norm_unit {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : ‖(w : ℂ)‖ ≤ 1 := by
  rwa [norm_real, Real.norm_of_nonneg h₀]

private theorem ratio_upper {M : ℝ} (hM : 1 ≤ M) {r : ℂ} (h : 0 ≤ arg r)
    (harg : arg r ≤ turnBound) (hrR : ‖r‖ ≤ ratioBound) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    LoopDomain wideLoopFactor M (min 1 ‖r‖ * M) ratioSquareSum (lengthSquares M r w) := by
  have hκ : (0 : ℝ) < ratioFactor := by norm_num [ratioFactor]
  have hM0 : 0 < M := by linarith
  have ht := turnBound_lt
  have ht₀ := turnBound_pos
  have hp := Real.pi_pos
  have mr : r ∈ Sector turnBound := mem_sector_of_arg (by linarith) h harg
  have mL : longRatio r w ∈ Sector turnBound := by
    rw [longRatio, mul_comm]
    exact sector_add (by simpa using ofReal_mem_sector turnBound zero_le_one) (sector_smul h₀ mr)
  have hre := re_nonneg_of_mem_sector ht₀ ht mr
  have hL : 1 ≤ ‖longRatio r w‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [longRatio_re]
    have := mul_nonneg hre h₀
    linarith
  have hL' := norm_longRatio_le hrR (norm_unit h₀ h₁)
  have nM : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM0.le]
  have hm₀ : 0 ≤ min 1 ‖r‖ := le_min zero_le_one (norm_nonneg r)
  refine ⟨hκ, by norm_num [wideLoopFactor, ratioFactor], hM0, by positivity,
    mul_le_of_le_one_left hM0.le (min_le_left _ _), ?_, ?_⟩
  · refine loopSides_of_sector (θ := 2 * turnBound) (by linarith) (by linarith) hκ.le ?_ ?_ ?_ ?_
      ?_ ?_ ?_
    · rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact ratioFactor_le_cos ht₀.le le_rfl
    · refine sq_mem_sector ht₀.le (by linarith) ?_
      rw [mul_comm]
      exact sector_smul hM0.le mr
    · exact sq_mem_sector ht₀.le (by linarith) (ofReal_mem_sector _ hM0.le)
    · refine sq_mem_sector ht₀.le (by linarith) ?_
      rw [mul_comm]
      exact sector_smul hM0.le mL
    · change _ ≤ ‖(r * (M : ℂ)) ^ 2‖
      rw [norm_pow, norm_mul, nM]
      gcongr
      exact min_le_right _ _
    · change _ ≤ ‖(M : ℂ) ^ 2‖
      rw [norm_pow, nM]
    · change _ ≤ ‖(longRatio r w * (M : ℂ)) ^ 2‖
      rw [norm_pow, norm_mul, nM]
      exact pow_le_pow_left₀ hM0.le (le_mul_of_one_le_left hM0.le hL) 2
  · change ‖(r * (M : ℂ)) ^ 2‖ + ‖(M : ℂ) ^ 2‖ + ‖(longRatio r w * (M : ℂ)) ^ 2‖ ≤ _
    simp only [norm_pow, norm_mul, nM, mul_pow]
    rw [ratioSquareSum]
    rw [ratioBound] at hrR hL'
    have k₁ : ‖r‖ ^ 2 ≤ (147 / 100) ^ 2 := by gcongr
    have k₂ : ‖longRatio r w‖ ^ 2 ≤ (1 + 147 / 100) ^ 2 := by gcongr
    nlinarith [sq_nonneg M]

/-- **The loop denominators for a complex ratio.** -/
theorem ratio_loopDomain {M : ℝ} (hM : 1 ≤ M) {r : ℂ} (harg : |arg r| ≤ turnBound)
    (hrR : ‖r‖ ≤ ratioBound) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    LoopDomain wideLoopFactor M (min 1 ‖r‖ * M) ratioSquareSum (lengthSquares M r w) := by
  obtain ⟨a, b⟩ := abs_le.1 harg
  rcases le_total 0 (arg r) with h | h
  · exact ratio_upper hM h b hrR h₀ h₁
  · refine LoopDomain.conj ?_
    have ne : arg r ≠ Real.pi := by have := Real.pi_pos; linarith
    have e : arg (conj r) = -arg r := by simp [arg_conj, ne]
    have := ratio_upper hM (r := conj r) (by rw [e]; linarith) (by rw [e]; linarith)
      (by rwa [norm_conj]) h₀ h₁
    simpa only [norm_conj, conj_ofReal] using this

/-! ### Near ratio zero -/

/-- **The loop denominators near ratio zero.** -/
theorem core_loopDomain {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ha₁ : a ≤ 1) (haM : a * M ≤ 1)
    {r : ℂ} (hr : CoreRatio a r) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    LoopDomain halfLoopFactor (M / 2) 0 coreSquareSum (lengthSquares M r w) := by
  have nM : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM.le]
  have hr' : ‖r‖ ≤ 59 / 50 := hr.norm_le.trans (by linarith)
  have hL' := norm_longRatio_le hr' (norm_unit h₀ h₁)
  refine ⟨by norm_num [halfLoopFactor], by norm_num [halfLoopFactor], by positivity, le_rfl,
    by positivity, ⟨fun α β γ hα hβ hγ ↦ ?_⟩, ?_⟩
  · obtain ⟨hw₁, hw₂⟩ := hr.scaled ha ha₁ h₀ h₁
    change _ ≤ ‖1 + (r * (M : ℂ)) ^ 2 * α + (M : ℂ) ^ 2 * β + (longRatio r w * (M : ℂ)) ^ 2 * γ‖
    refine le_trans ?_ (re_le_norm _)
    have e : (1 + (r * (M : ℂ)) ^ 2 * α + (M : ℂ) ^ 2 * β +
        (longRatio r w * (M : ℂ)) ^ 2 * γ).re = 1 + M ^ 2 * (r.re ^ 2 - r.im ^ 2) * α +
        M ^ 2 * β + M ^ 2 * ((1 + r.re * w) ^ 2 - (r.im * w) ^ 2) * γ := by
      rw [← longRatio_re, ← longRatio_im]
      simp only [pow_two, add_re, one_re, mul_re, mul_im, ofReal_re, ofReal_im]
      ring
    rw [e, halfLoopFactor]
    have i₁ : (r.im * M) ^ 2 ≤ (23 / 50) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hM]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc _ ≤ 23 / 50 * a * M := by gcongr; exact hr.im_le
        _ = 23 / 50 * (a * M) := by ring
        _ ≤ _ := by linarith
    have i₂ : (r.im * w) ^ 2 ≤ (23 / 50) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hw₂ 2
    have i₃ : (41 / 50) ^ 2 ≤ (1 + r.re * w) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have p₁ : (r.im * M) ^ 2 * α ≤ (23 / 50) ^ 2 * (1 / 4) :=
      mul_le_mul i₁ hα.2 hα.1 (by norm_num)
    have p₂ : 0 ≤ (r.re * M) ^ 2 * α := mul_nonneg (sq_nonneg _) hα.1
    have p₃ : 0 ≤ M ^ 2 * β := mul_nonneg (sq_nonneg _) hβ.1
    have p₄ : M ^ 2 * γ * (1 / 8) ≤ M ^ 2 * γ * ((1 + r.re * w) ^ 2 - (r.im * w) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hγ.1)
      linarith
    nlinarith
  · change ‖(r * (M : ℂ)) ^ 2‖ + ‖(M : ℂ) ^ 2‖ + ‖(longRatio r w * (M : ℂ)) ^ 2‖ ≤ _
    simp only [norm_pow, norm_mul, nM, mul_pow]
    rw [coreSquareSum]
    have k₁ : ‖r‖ ^ 2 ≤ (59 / 50) ^ 2 := by gcongr
    have k₂ : ‖longRatio r w‖ ^ 2 ≤ (1 + 59 / 50) ^ 2 := by gcongr
    nlinarith [sq_nonneg M]

/-! ### The angular variable -/

private theorem edge_upper {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) (hi : 0 ≤ (longRatio r w).im) :
    LoopDomain halfLoopFactor (M / 2) (r * (M / 2)) edgeSquareSum (lengthSquares M r w) := by
  have hp := Real.pi_pos
  have nM : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM.le]
  have nr : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h₀.le]
  have hL := h.long_norm_ge h₀.le h₁
  have hL' := h.long_norm_le h₀.le h₁
  have mL : longRatio r w ∈ Sector (Real.pi / 3) := by
    rw [mem_sector_iff (by positivity) (by linarith), Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    refine ⟨hi, ?_⟩
    have a := h.long_re h₀.le h₁
    have b := (abs_le.1 (h.long_im h₀.le h₁)).2
    have c : (17 / 10 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [mul_le_mul a c (by norm_num) (by linarith)]
  refine ⟨by norm_num [halfLoopFactor], by norm_num [halfLoopFactor], by positivity,
    by positivity, mul_le_of_le_one_left (by positivity) h₁, ?_, ?_⟩
  · refine loopSides_of_sector (θ := 2 * (Real.pi / 3)) (by positivity) (by linarith)
      (by norm_num [halfLoopFactor]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_pi_div_three, halfLoopFactor]
    · refine sq_mem_sector (by positivity) (by linarith) ?_
      exact_mod_cast ofReal_mem_sector _ (mul_nonneg h₀.le hM.le)
    · exact sq_mem_sector (by positivity) (by linarith) (ofReal_mem_sector _ hM.le)
    · refine sq_mem_sector (by positivity) (by linarith) ?_
      rw [mul_comm]
      exact sector_smul hM.le mL
    · change _ ≤ ‖((r : ℂ) * (M : ℂ)) ^ 2‖
      rw [norm_pow, norm_mul, nM, nr]
      gcongr
      linarith
    · change _ ≤ ‖(M : ℂ) ^ 2‖
      rw [norm_pow, nM]
      gcongr
      linarith
    · change _ ≤ ‖(longRatio r w * (M : ℂ)) ^ 2‖
      rw [norm_pow, norm_mul, nM]
      gcongr
      nlinarith
  · change ‖((r : ℂ) * (M : ℂ)) ^ 2‖ + ‖(M : ℂ) ^ 2‖ + ‖(longRatio r w * (M : ℂ)) ^ 2‖ ≤ _
    simp only [norm_pow, norm_mul, nM, nr, mul_pow]
    rw [edgeSquareSum]
    have k₁ : r ^ 2 ≤ 1 := pow_le_one₀ h₀.le h₁
    have k₂ : ‖longRatio r w‖ ^ 2 ≤ (27 / 10) ^ 2 := by gcongr
    nlinarith [sq_nonneg M]

theorem EdgeAngle.conj {M : ℝ} {w : ℂ} (h : EdgeAngle M w) : EdgeAngle M (conj w) :=
  ⟨by simpa using h.re_ge, by simpa using h.re_le, by simpa using h.excess, by simpa using h.im_le⟩

/-- **The loop denominators for a complex angular variable.** -/
theorem edge_loopDomain {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) :
    LoopDomain halfLoopFactor (M / 2) (r * (M / 2)) edgeSquareSum (lengthSquares M r w) := by
  rcases le_total 0 (longRatio r w).im with hi | hi
  · exact edge_upper hM h h₀ h₁ hi
  · refine LoopDomain.conj ?_
    have := edge_upper hM h.conj h₀ h₁ (by
      simp only [longRatio, add_im, one_im, im_ofReal_mul, conj_im] at hi ⊢
      linarith)
    simpa only [conj_ofReal] using this

end QED.FourLoop.SetFourA.Num.Bound
