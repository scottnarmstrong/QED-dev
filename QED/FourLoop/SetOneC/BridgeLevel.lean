/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeEdge

/-!
# The squared energy as a variable on the triangle

At momenta `0 < K` and `0 < L` the function `levelS` on the triangle is the squared energy `s` of
the pair of electron lines, `a d s = 1 + (1 - a - d) (d K + a L)`. The map `(a, d) ↦ (a, s)` is a
bijection onto the region `a (1 - a) s > 1`. So an integral over the triangle is an integral over
`s > 4` of an integral over `a` between the two roots of `a (1 - a) s = 1`
(`integral_level`).
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS QED.ChainProof.SetCK

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The squared energy on the triangle. -/
def levelS (K L a d : ℝ) : ℝ := (1 + (1 - a - d) * (d * K + a * L)) / (a * d)

/-- The square of the derivative factor, as a function of `a` and `s`. -/
def radicand (K L a s : ℝ) : ℝ :=
  ((s + K + L) * a - K) ^ 2 + 4 * K * (1 + a * (1 - a) * L)

/-- The derivative factor `(1 + a (1 - a) L) / d + K d` of the map to the squared energy. -/
def levelRho (K L a s : ℝ) : ℝ := √(radicand K L a s)

/-- The image of the triangle. -/
def levelDom : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo (0 : ℝ) 1 ∧ 1 < z.1 * (1 - z.1) * z.2}

theorem measurableSet_levelDom : MeasurableSet levelDom :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt measurable_const (by fun_prop : Measurable fun z : ℝ × ℝ =>
      z.1 * (1 - z.1) * z.2))

section Map

variable {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
include hK hL

theorem levelRho_eq {a d : ℝ} (h : (a, d) ∈ ksUTri) :
    levelRho K L a (levelS K L a d) = K * d + (1 + a * (1 - a) * L) / d := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have h4 : 0 < 1 - a := by linarith
  have e : radicand K L a (levelS K L a d) = (K * d + (1 + a * (1 - a) * L) / d) ^ 2 := by
    unfold radicand levelS
    field_simp
    ring
  rw [levelRho, e, Real.sqrt_sq (by positivity)]

theorem levelRho_pos {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : 0 < levelRho K L a s := by
  have h4 : 0 < 1 - a := by linarith [ha.2]
  have h1 := ha.1
  refine Real.sqrt_pos.2 ?_
  unfold radicand
  positivity

/-- The second weight from `a` and `s`. -/
theorem level_inverse {a d : ℝ} (h : (a, d) ∈ ksUTri) :
    2 * K * d = levelRho K L a (levelS K L a d) - ((levelS K L a d + K + L) * a - K) := by
  rw [levelRho_eq hK hL h]
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  unfold levelS
  field_simp
  ring

theorem injOn_level : InjOn (fun p : ℝ × ℝ => (p.1, levelS K L p.1 p.2)) ksUTri := by
  rintro ⟨a, d⟩ hp ⟨a', d'⟩ hp' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have e1 := level_inverse hK hL hp
  have e2 := level_inverse hK hL hp'
  rw [h, ← e2] at e1
  rw [mul_left_cancel₀ (by positivity) e1]

theorem image_level : (fun p : ℝ × ℝ => (p.1, levelS K L p.1 p.2)) '' ksUTri = levelDom := by
  ext ⟨a, s⟩
  constructor
  · rintro ⟨⟨a', d⟩, ⟨h1, h2, h3⟩, h⟩
    simp only [Prod.mk.injEq] at h h1 h2 h3
    obtain ⟨rfl, rfl⟩ := h
    have h4 : 0 < 1 - a' - d := by linarith
    refine ⟨⟨h1, by linarith⟩, ?_⟩
    simp only [levelS]
    have e : a' * (1 - a') * ((1 + (1 - a' - d) * (d * K + a' * L)) / (a' * d)) =
        1 + (1 - a' - d) * (1 + (1 - a') * (d * K + a' * L)) / d := by
      field_simp
      ring
    have h5 : 0 < 1 - a' := by linarith
    rw [e]
    have : 0 < (1 - a' - d) * (1 + (1 - a') * (d * K + a' * L)) / d := by positivity
    linarith
  · rintro ⟨ha, hs⟩
    simp only at ha hs
    have a0 := ha.1
    have a1 : 0 < 1 - a := by linarith [ha.2]
    have s0 : 0 < s := by
      by_contra h
      have := mul_nonneg (mul_pos a0 a1).le (neg_nonneg.2 (not_lt.1 h))
      linarith
    have r0 : 0 ≤ radicand K L a s := by
      unfold radicand
      positivity
    have r1 : levelRho K L a s ^ 2 = radicand K L a s := Real.sq_sqrt r0
    have rp := levelRho_pos (s := s) hK hL ha
    generalize levelRho K L a s = ρ at *
    set X := (s + K + L) * a - K with hX
    have hr : ρ ^ 2 = X ^ 2 + 4 * K * (1 + a * (1 - a) * L) := r1
    have h1 : X < ρ := by
      refine lt_of_pow_lt_pow_left₀ 2 rp.le ?_
      rw [hr]
      have : 0 < 4 * K * (1 + a * (1 - a) * L) := by positivity
      linarith
    have h2 : ρ < 2 * K * (1 - a) + X := by
      have h3 : 0 < 2 * K * (1 - a) + X := by
        have : 2 * K * (1 - a) + X = K * (1 - a) + (s + L) * a := by rw [hX]; ring
        rw [this]
        positivity
      refine lt_of_pow_lt_pow_left₀ 2 h3.le ?_
      rw [hr, hX]
      nlinarith [mul_pos hK (sub_pos.2 hs)]
    have hd : 0 < (ρ - X) / (2 * K) := div_pos (by linarith) (by positivity)
    refine ⟨(a, (ρ - X) / (2 * K)), ⟨a0, hd, ?_⟩, ?_⟩
    · simp only
      have : (ρ - X) / (2 * K) < 1 - a := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    · simp only [Prod.mk.injEq, true_and]
      have hdeq : 2 * K * ((ρ - X) / (2 * K)) = ρ - X := by field_simp
      generalize (ρ - X) / (2 * K) = d at *
      obtain rfl : ρ = 2 * K * d + X := by linarith
      rw [levelS, div_eq_iff (by positivity)]
      have h5 : 4 * K * (K * d ^ 2 + X * d - (1 + a * (1 - a) * L)) = 0 := by
        linear_combination hr
      have h6 := (mul_eq_zero.1 h5).resolve_left (by positivity)
      rw [hX] at h6
      linear_combination -h6

theorem hasFDerivAt_level {p : ℝ × ℝ} (hp : p ∈ ksUTri) : ∃ c : ℝ,
    HasFDerivAt (fun p : ℝ × ℝ => (p.1, levelS K L p.1 p.2))
      (coordMat 1 0 c (-(levelRho K L p.1 (levelS K L p.1 p.2) / (p.1 * p.2)))) p := by
  obtain ⟨a, d⟩ := p
  have hr := levelRho_eq hK hL hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3 ⊢
  have h4 : a * d ≠ 0 := by positivity
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => levelS K L p.1 p.2) (a, d) := by
    unfold levelS
    fun_prop (disch := exact h4)
  have i := hasDerivAt_id' d
  have ds : HasDerivAt (fun d => levelS K L a d)
      (-(levelRho K L a (levelS K L a d) / (a * d))) d := by
    unfold levelS
    refine (((((i.const_sub (1 - a)).fun_mul ((i.mul_const K).add_const (a * L))).const_add
      1).fun_div (i.const_mul a) h4)).congr_deriv ?_
    rw [← levelS, hr]
    field_simp
    ring
  refine ⟨deriv (fun a => levelS K L a d) a, coord_hasFDerivAt_mat differentiableAt_fst
    (hasDerivAt_id' a) (hasDerivAt_const d a) hdiff ?_ ds⟩
  have : DifferentiableAt ℝ (fun a => levelS K L a d) a :=
    DifferentiableAt.comp (g := fun p : ℝ × ℝ => levelS K L p.1 p.2) (f := fun a => (a, d)) a
      hdiff (by fun_prop)
  exact this.hasDerivAt

end Map

/-! ### The change of variables -/

/-- Half of the distance factor of the roots of `a (1 - a) s = 1`: the velocity `√(1 - 4 / s)`. -/
def velocity (s : ℝ) : ℝ := √(1 - 4 / s)

theorem velocity_mem {s : ℝ} (hs : 4 < s) : velocity s ∈ Ioo (0 : ℝ) 1 ∧
    velocity s ^ 2 = 1 - 4 / s := by
  have h0 : 0 < s := by linarith
  have h1 : 4 / s < 1 := (div_lt_one h0).2 hs
  have h2 : 0 < 4 / s := by positivity
  exact ⟨⟨Real.sqrt_pos.2 (by linarith), (Real.sqrt_lt' one_pos).2 (by linarith)⟩,
    Real.sq_sqrt (by linarith)⟩

theorem levelDom_slice (s : ℝ) : {a | (a, s) ∈ levelDom} =
    if 4 < s then Ioo ((1 - velocity s) / 2) ((1 + velocity s) / 2) else ∅ := by
  ext a
  split_ifs with hs
  · obtain ⟨⟨b0, b1⟩, hb⟩ := velocity_mem hs
    have h0 : 0 < s := by linarith
    have e : a * (1 - a) * s - 1 = s * (velocity s ^ 2 - (2 * a - 1) ^ 2) / 4 := by
      rw [hb]
      field_simp
      ring
    constructor
    · rintro ⟨-, h⟩
      simp only at h
      have h2 : 0 < s * (velocity s ^ 2 - (2 * a - 1) ^ 2) := by linarith
      have h3 := (mul_pos_iff_of_pos_left h0).1 h2
      have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq
        (by linarith : (2 * a - 1) ^ 2 < velocity s ^ 2) b0.le)
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have h3 : (2 * a - 1) ^ 2 < velocity s ^ 2 :=
        sq_lt_sq' (by linarith) (by linarith)
      have h4 := mul_pos h0 (sub_pos.2 h3)
      simp only
      linarith
  · simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, h⟩
    simp only at h1 h2 h
    have h3 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    have h4 : 0 < a * (1 - a) := mul_pos h1 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (not_lt.1 hs) h4.le
    linarith

/-- **The integral over the triangle in the variables `a` and `s`.** -/
theorem integral_level {K L : ℝ} (hK : 0 < K) (hL : 0 < L) {F : ℝ × ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hF : IntegrableOn F ksUTri) (e : ∀ a d, (a, d) ∈ ksUTri →
      F (a, d) = levelRho K L a (levelS K L a d) / (a * d) * h a (levelS K L a d)) :
    IntegrableOn (fun s => ∫ a in ((1 - velocity s) / 2)..((1 + velocity s) / 2), h a s)
        (Ioi 4) ∧
      ∫ p in ksUTri, F p =
        ∫ s in Ioi (4 : ℝ), ∫ a in ((1 - velocity s) / 2)..((1 + velocity s) / 2), h a s := by
  choose! c hc using fun (p : ℝ × ℝ) (hp : p ∈ ksUTri) => hasFDerivAt_level hK hL hp
  set f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun p =>
    coordMat 1 0 (c p) (-(levelRho K L p.1 (levelS K L p.1 p.2) / (p.1 * p.2))) with hf'
  have hder : ∀ p ∈ ksUTri, HasFDerivWithinAt (fun p : ℝ × ℝ => (p.1, levelS K L p.1 p.2))
      (f' p) ksUTri p := fun p hp => (hc p hp).hasFDerivWithinAt
  have hpt : ∀ p ∈ ksUTri, |(f' p).det| • (fun z : ℝ × ℝ => h z.1 z.2) (p.1, levelS K L p.1 p.2) =
      F p := fun p hp => by
    obtain ⟨a, d⟩ := p
    have hr : 0 < levelRho K L a (levelS K L a d) :=
      levelRho_pos hK hL ⟨hp.1, by have := hp.2.1; have := hp.2.2; simp only at *; linarith⟩
    have h1 : 0 < a := hp.1
    have h2 : 0 < d := hp.2.1
    rw [hf', det_coordMat, e a d hp, one_mul, zero_mul, sub_zero, abs_neg,
      abs_of_pos (by positivity), smul_eq_mul]
  have i : IntegrableOn (fun z : ℝ × ℝ => h z.1 z.2) levelDom := by
    rw [← image_level hK hL, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_tri hder (injOn_level hK hL)]
    exact hF.congr_fun (fun p hp => (hpt p hp).symm) measurableSet_tri
  have v : ∫ p in ksUTri, F p = ∫ z in levelDom, h z.1 z.2 := by
    rw [← image_level hK hL, integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_tri hder (injOn_level hK hL)]
    exact setIntegral_congr_fun measurableSet_tri fun p hp => (hpt p hp).symm
  have i' : Integrable (levelDom.indicator fun z : ℝ × ℝ => h z.1 z.2) (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_levelDom).2 i
  have sl : ∀ s, ∫ a, levelDom.indicator (fun z : ℝ × ℝ => h z.1 z.2) (a, s) =
      (Ioi (4 : ℝ)).indicator
        (fun s => ∫ a in ((1 - velocity s) / 2)..((1 + velocity s) / 2), h a s) s := fun s => by
    have h1 : (fun a => levelDom.indicator (fun z : ℝ × ℝ => h z.1 z.2) (a, s)) =
        {a | (a, s) ∈ levelDom}.indicator fun a => h a s := rfl
    rw [h1, levelDom_slice, indicator_apply]
    simp only [mem_Ioi]
    split_ifs with hs
    · obtain ⟨⟨b0, b1⟩, -⟩ := velocity_mem hs
      rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo]
    · simp
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi]
    exact i'.integral_prod_right.congr (Filter.Eventually.of_forall sl)
  · rw [v, ← integral_indicator measurableSet_levelDom,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_symm _ i',
      ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Filter.Eventually.of_forall sl)

end

end QED.FourLoop.DressedLoop.Bridge

end
