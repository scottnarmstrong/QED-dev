/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeVertex

/-!
# The vertex class as an integral over the triangle

The four sides of the rectangle in `integral_slice` are brought to the triangle
`0 < a`, `0 < d`, `a + d < 1` by reflections. There the cross term is `± a d`, the same as for
the self-energy class. The result is `integral_densB`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- **The vertex class on the triangle**: the sum of the four boundary values. -/
def vertexDens (s L : ℝ) (p : ℝ × ℝ) : ℝ :=
  crossPrim p.1 s L (1 - p.2) (p.1 * p.2) - crossPrim p.1 s L p.2 (-(p.1 * p.2)) -
    crossPrim (1 - p.1) s L (1 - p.2) (-(p.1 * p.2)) + crossPrim (1 - p.1) s L p.2 (p.1 * p.2)

theorem densB_eq (s L : ℝ) (z : Weights) :
    densB s L z = z.2.1 * crossDens z.2.1 s L (dB z) (crossB z) := by
  unfold densB poleB primB crossDens rootB gapB crossT
  ring

theorem integral_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {f1 f2 f3 f4 : α → ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    ∫ x, (f1 x - f2 x - f3 x + f4 x) ∂μ =
      ∫ x, f1 x ∂μ - ∫ x, f2 x ∂μ - ∫ x, f3 x ∂μ + ∫ x, f4 x ∂μ := by
  have e1 := integral_add ((h1.sub h2).sub h3) h4
  have e2 := integral_sub (h1.sub h2) h3
  have e3 := integral_sub h1 h2
  simp only [Pi.sub_apply] at e1 e2 e3
  rw [e1, e2, e3]

section

variable {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L)
include hs hL

theorem crossT_bound {a d X : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (hX : X ^ 2 ≤ d * (1 - d) * (a * (1 - a))) : |crossT a s L d X| ≤ 2 * L := by
  have A := admissible ha hs hX
  have h1 := A.root_le hL.le
  have h2 := A.root_nonneg hL.le
  have h3 : root (coefN d s) (a * (1 - a)) (s * X ^ 2) L ≤ 2 * L :=
    h1.trans (div_le_self (by linarith) (by linarith [mul_nonneg A.pos.le hL.le]))
  have h4 : |X| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    have e1 : d * (1 - d) ≤ 1 := by nlinarith [hd.1, hd.2, mul_nonneg hd.1 hd.1]
    have e2 : a * (1 - a) ≤ 1 := by nlinarith [ha.1, ha.2, sq_nonneg (a - 1 / 2)]
    nlinarith [A.pos]
  rw [crossT, abs_mul, abs_of_nonneg h2]
  calc |X| * _ ≤ 1 * (2 * L) := mul_le_mul h4 h3 h2 zero_le_one
    _ = _ := one_mul _

/-- The primitive in the cross term is bounded at fixed momenta. -/
theorem crossPrim_bound : ∃ C, ∀ a d X : ℝ, a ∈ Ioo (0 : ℝ) 1 → d ∈ Icc (0 : ℝ) 1 →
    X ^ 2 ≤ d * (1 - d) * (a * (1 - a)) → |crossPrim a s L d X| ≤ C := by
  have c1 : Continuous fun z : ℝ × ℝ × ℝ => crossPoly z.1 z.2.1 s L z.2.2 := by
    unfold crossPoly
    fun_prop
  have c2 : Continuous (anglePrim s L) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_anglePrim hs hL t).continuousAt
  have k2 : IsCompact (Icc (-(2 * L)) (2 * L)) := isCompact_Icc
  have k1 : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-(2 * L)) (2 * L)) :=
    isCompact_Icc.prod (isCompact_Icc.prod k2)
  obtain ⟨C1, h1⟩ := k1.exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨C2, h2⟩ := k2.exists_bound_of_continuousOn c2.continuousOn
  refine ⟨C1 + C2, fun a d X ha hd hX => ?_⟩
  have A := admissible ha hs hX
  have hD := A.den_ge hL.le
  have ht := abs_le.1 (crossT_bound hs hL ha hd hX)
  have b1 := h1 (a, d, crossT a s L d X) ⟨Ioo_subset_Icc_self ha, hd, ht⟩
  have b2 := h2 _ ht
  rw [Real.norm_eq_abs] at b1 b2
  refine (abs_add_le _ _).trans (add_le_add ?_ b2)
  rw [abs_div, abs_of_pos (by linarith : 0 < coefN d s + a * (1 - a) * L)]
  exact (div_le_self (abs_nonneg _) hD).trans b1

theorem measurable_crossPrim {P : Type*} [MeasurableSpace P] {a d X : P → ℝ} (ha : Measurable a)
    (hd : Measurable d) (hX : Measurable X) :
    Measurable fun p => crossPrim (a p) s L (d p) (X p) := by
  have c2 : Continuous (anglePrim s L) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_anglePrim hs hL t).continuousAt
  have h1 : Measurable fun p => crossT (a p) s L (d p) (X p) := by
    unfold crossT coefN
    exact hX.mul (measurable_root (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have h2 := c2.measurable.comp h1
  unfold crossPrim crossPoly coefN
  exact Measurable.add (by fun_prop) h2

/-- Each side is integrable over the triangle. -/
theorem integrableOn_side {a d X : ℝ × ℝ → ℝ} (ha : Measurable a) (hd : Measurable d)
    (hX : Measurable X) (h : ∀ p ∈ ksUTri, a p ∈ Ioo (0 : ℝ) 1 ∧ d p ∈ Icc (0 : ℝ) 1 ∧
      X p ^ 2 ≤ d p * (1 - d p) * (a p * (1 - a p))) :
    IntegrableOn (fun p => crossPrim (a p) s L (d p) (X p)) ksUTri := by
  obtain ⟨C, hC⟩ := crossPrim_bound hs hL
  exact integrableOn_tri_of_bound (measurable_crossPrim hs hL ha hd hX) fun p hp =>
    hC _ _ _ (h p hp).1 (h p hp).2.1 (h p hp).2.2

theorem integrableOn_sides :
    IntegrableOn (fun p : ℝ × ℝ => crossPrim p.1 s L (1 - p.2) (p.1 * p.2)) ksUTri ∧
    IntegrableOn (fun p : ℝ × ℝ => crossPrim p.1 s L p.2 (-(p.1 * p.2))) ksUTri ∧
    IntegrableOn (fun p : ℝ × ℝ => crossPrim (1 - p.1) s L (1 - p.2) (-(p.1 * p.2))) ksUTri ∧
    IntegrableOn (fun p : ℝ × ℝ => crossPrim (1 - p.1) s L p.2 (p.1 * p.2)) ksUTri := by
  have key : ∀ p ∈ ksUTri, p.1 ∈ Ioo (0 : ℝ) 1 ∧ 1 - p.1 ∈ Ioo (0 : ℝ) 1 ∧
      p.2 ∈ Icc (0 : ℝ) 1 ∧ 1 - p.2 ∈ Icc (0 : ℝ) 1 ∧
      (p.1 * p.2) ^ 2 ≤ p.2 * (1 - p.2) * (p.1 * (1 - p.1)) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h2.le, by linarith⟩,
      ⟨by linarith, by linarith⟩, ?_⟩
    have h4 : p.1 * p.2 ≤ (1 - p.2) * (1 - p.1) := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 (mul_pos h1 h2).le
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine integrableOn_side hs hL (by fun_prop) (by fun_prop) (by fun_prop) fun p hp => ?_ <;>
    obtain ⟨h1, h2, h3, h4, h5⟩ := key p hp
  · exact ⟨h1, h4, by linarith⟩
  · exact ⟨h1, h3, by linarith⟩
  · exact ⟨h2, h4, by linarith⟩
  · exact ⟨h2, h3, by linarith⟩

theorem integrableOn_vertexDens : IntegrableOn (vertexDens s L) ksUTri := by
  obtain ⟨i1, i2, i3, i4⟩ := integrableOn_sides hs hL
  exact ((i1.sub i2).sub i3).add i4

theorem integrableOn_densB : IntegrableOn (densB s L) domB := by
  refine ((integrable_weightB 80).mul_const (√L)).mono'
    ((measurable_densB s).comp (by fun_prop : Measurable fun z : Weights => (L, z))
      |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_domB] with z hz
  exact (nodeB hs one_pos hz).dens_bound' hL

/-- **The vertex class as an integral over the triangle.** -/
theorem integral_densB : ∫ z in domB, densB s L z = ∫ p in ksUTri, vertexDens s L p := by
  obtain ⟨i1, i2, i3, i4⟩ := integrableOn_sides hs hL
  have iB : Integrable (densB s L)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict ksUTri)) := by
    rw [← domB_eq]
    exact integrableOn_densB hs hL
  -- the inner integral in the variable `w = a β`
  have inner : ∀ p ∈ ksUTri, ∫ b in Ioo (0 : ℝ) 1, densB s L (b, p) =
      ∫ w in (0 : ℝ)..p.1, crossDens p.1 s L (p.2 + w) (w - p.1 * (p.2 + w)) := fun p _ => by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun w => crossDens p.1 s L (p.2 + w) (w - p.1 * (p.2 + w))) p.1
    rw [mul_zero, mul_one] at h
    rw [← h, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Filter.Eventually.of_forall fun b => densB_eq s L (b, p))
  have iC : IntegrableOn (fun p : ℝ × ℝ =>
      ∫ w in (0 : ℝ)..p.1, crossDens p.1 s L (p.2 + w) (w - p.1 * (p.2 + w))) ksUTri :=
    IntegrableOn.congr_fun (f := fun p => ∫ b in Ioo (0 : ℝ) 1, densB s L (b, p))
      iB.integral_prod_right inner measurableSet_tri
  rw [domB_eq, integral_prod_symm _ iB, setIntegral_congr_fun measurableSet_tri inner,
    integral_tri iC]
  have toI : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → ∀ f : ℝ → ℝ,
      ∫ d in Ioo (0 : ℝ) (1 - a), f d = ∫ d in (0 : ℝ)..(1 - a), f d := fun {a} ha f => by
    rw [intervalIntegral.integral_of_le (by linarith [ha.2]), integral_Ioc_eq_integral_Ioo]
  -- the four sides after the reflections
  set S1 : ℝ → ℝ := fun a => ∫ d in Ioo (0 : ℝ) (1 - a), crossPrim a s L (1 - d) (a * d) with hS1
  set S2 : ℝ → ℝ := fun a => ∫ d in Ioo (0 : ℝ) (1 - a), crossPrim a s L d (-(a * d)) with hS2
  set S3 : ℝ → ℝ := fun a => ∫ d in Ioo (0 : ℝ) (1 - a),
    crossPrim (1 - a) s L (1 - d) (-(a * d)) with hS3
  set S4 : ℝ → ℝ := fun a => ∫ d in Ioo (0 : ℝ) (1 - a), crossPrim (1 - a) s L d (a * d) with hS4
  have j1 : IntegrableOn S1 (Ioo 0 1) := integrableOn_slice i1
  have j2 : IntegrableOn S2 (Ioo 0 1) := integrableOn_slice i2
  have j3 : IntegrableOn S3 (Ioo 0 1) := integrableOn_slice i3
  have j4 : IntegrableOn S4 (Ioo 0 1) := integrableOn_slice i4
  have refl_int : ∀ {S : ℝ → ℝ}, IntegrableOn S (Ioo 0 1) →
      IntegrableOn (fun a => S (1 - a)) (Ioo 0 1) := fun {S} h => by
    have h1 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h).comp_sub_left 1
    simp only [sub_zero, sub_self] at h1
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h1.symm
  have refl_eq : ∀ S : ℝ → ℝ, ∫ a in Ioo (0 : ℝ) 1, S (1 - a) = ∫ a in Ioo (0 : ℝ) 1, S a :=
    fun S => by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left]
      simp
  have lhs : ∀ a ∈ Ioo (0 : ℝ) 1, ∫ d in Ioo (0 : ℝ) (1 - a),
      (∫ w in (0 : ℝ)..a, crossDens a s L (d + w) (w - a * (d + w))) =
      S1 a - S2 a - S3 (1 - a) + S4 (1 - a) := fun a ha => by
    have ha' : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    rw [toI ha, integral_slice ha hs hL]
    simp only [hS1, hS2, hS3, hS4]
    rw [toI ha, toI ha, toI ha', toI ha', sub_sub_cancel]
    congr 1
    · congr 1
      · congr 1
        have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - a)
          (fun d => crossPrim a s L (1 - d) (a * d)) (1 - a)
        rw [sub_zero, sub_self] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun v _ => ?_
        congr 1 <;> ring
      · have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := a)
          (fun d => crossPrim a s L (1 - d) (-((1 - a) * d))) a
        rw [sub_zero, sub_self] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun v _ => ?_
        congr 1 <;> ring
    · refine intervalIntegral.integral_congr fun v _ => ?_
      congr 1
      ring
  rw [setIntegral_congr_fun measurableSet_Ioo lhs,
    integral_four j1 j2 (refl_int j3) (refl_int j4), refl_eq S3, refl_eq S4]
  unfold vertexDens
  rw [integral_four i1 i2 i3 i4, integral_tri i1, integral_tri i2, integral_tri i3,
    integral_tri i4]

end

end

end QED.FourLoop.DressedLoop.Bridge

end
