/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeEnergy

/-!
# The two classes at zero external momentum

At `K = 0` the root on the triangle is `L / (1 + a (1 - a) L)`, so the integral over the triangle
is an integral of a rational function. The value is `loopDensity_zero`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The coefficient of `d` in the integrand at zero momentum. -/
def zeroOne (L a q : ℝ) : ℝ :=
  q ^ 3 * (-2 * a ^ 5 + 4 * a ^ 4 - 2 * a ^ 3 - 6 * a ^ 3 / L + 4 * a ^ 2 / L + 2 * a / L) +
    q ^ 2 * (-8 * a ^ 3 + 11 * a ^ 2 - 3 * a - 10 * a / L + 6 / L) + q * (6 - 10 * a)

/-- The coefficient of `d ^ 2` in the integrand at zero momentum. -/
def zeroTwo (L a q : ℝ) : ℝ :=
  q ^ 4 * (2 * a ^ 7 - 4 * a ^ 6 + 2 * a ^ 5 + 6 * a ^ 5 / L - 4 * a ^ 4 / L - 2 * a ^ 3 / L) +
    q ^ 3 * (8 * a ^ 5 - 46 * a ^ 4 / 3 + 22 * a ^ 3 / 3 + 16 * a ^ 3 / L - 18 * a ^ 2 / L -
      4 * a / L) +
    q ^ 2 * (12 * a ^ 3 - 22 * a ^ 2 + 5 * a + 14 * a / L - 12 / L) + q * (8 * a - 14)

/-- The coefficient of `d ^ 3` in the integrand at zero momentum. -/
def zeroThree (L a q : ℝ) : ℝ :=
  q ^ 4 * (2 * a ^ 6 - 2 * a ^ 5 - 8 * a ^ 5 / (3 * L) + 26 * a ^ 4 / (3 * L) +
      10 * a ^ 3 / (3 * L)) +
    q ^ 3 * (8 * a ^ 4 - 44 * a ^ 3 / 9 - 8 * a ^ 3 / L + 16 * a ^ 2 / L + 2 * a / L) +
    q ^ 2 * (12 * a ^ 2 - 2 * a - 8 * a / L + 6 / L) + 8 * q

/-- The denominator at zero momentum. -/
def zeroDen (L a : ℝ) : ℝ := 1 + a * (1 - a) * L

theorem anglePrim_zero {L : ℝ} (hL : 0 < L) (t : ℝ) :
    anglePrim 0 L t = 16 * (t ^ 3 / 9 - t) := by
  have h : ∀ τ, HasDerivAt (fun t : ℝ => 16 * (t ^ 3 / 9 - t)) (angleSlope 0 L τ) τ := fun τ => by
    refine ((((hasDerivAt_pow 3 τ).div_const 9).fun_sub (hasDerivAt_id' τ)).const_mul
      16).congr_deriv ?_
    unfold angleSlope
    have := hL.ne'
    field_simp
    push_cast
    ring
  rw [anglePrim, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => h τ)
    (continuous_angleSlope le_rfl hL).continuousOn.intervalIntegrable]
  ring

theorem zeroDen_pos {L a : ℝ} (hL : 0 < L) (ha : a ∈ Icc (0 : ℝ) 1) : 0 < zeroDen L a := by
  have h1 : 0 ≤ 1 - a := by linarith [ha.2]
  have h2 := ha.1
  unfold zeroDen
  positivity

/-- The integrand at zero momentum is a polynomial in the second weight. -/
theorem zero_integrand {L a d : ℝ} (hL : 0 < L) (h : (a, d) ∈ ksUTri) :
    densA 0 L (a, d) / 8 + vertexDens 0 L (a, d) / 16 = zeroOne L a (L / zeroDen L a) * d +
      zeroTwo L a (L / zeroDen L a) * d ^ 2 + zeroThree L a (L / zeroDen L a) * d ^ 3 := by
  have h1 : 0 < a := h.1
  have h2 : 0 < d := h.2.1
  have h3 : a + d < 1 := h.2.2
  have Z0 := zeroDen_pos (a := a) hL ⟨h1.le, by linarith⟩
  have eD : coefN d 0 + a * (1 - a) * L = zeroDen L a := by unfold coefN zeroDen; ring
  have rel := rootA_eq le_rfl hL h1.le h2.le h3.le
  have eq : rootA 0 (a, d) L = L / zeroDen L a := by
    rw [eq_div_iff Z0.ne']
    unfold zeroDen
    linear_combination -rel
  have em := rootA_mul_gapA le_rfl hL h1.le h2.le h3.le
  have eg : rootA 0 (a, d) L / gapA 0 (a, d) L = rootA 0 (a, d) L ^ 2 / L := by
    have g0 := gapA_pos le_rfl hL h1.le h2.le h3.le
    rw [div_eq_div_iff g0.ne' hL.ne']
    linear_combination -(rootA 0 (a, d) L) * em
  have v2 : densA 0 L (a, d) = (1 - a - d) * numerA 0 a d (rootA 0 (a, d) L) *
      (rootA 0 (a, d) L / gapA 0 (a, d) L) + primA (a, d) (rootA 0 (a, d) L) := by
    rw [densA, poleA]
    ring
  have eZ : ∀ X : ℝ, X / zeroDen L a = X * (L / zeroDen L a) / L := fun X => by
    field_simp
  rw [v2, eg, vertexDens_eq, anglePrim_zero hL, eD, eZ, eq]
  generalize L / zeroDen L a = q
  unfold numerA primA vertexNum zeroOne zeroTwo zeroThree
  field_simp
  ring

/-- The integral over the second weight at zero momentum. -/
def zeroSlice (L a : ℝ) : ℝ :=
  zeroOne L a (L / zeroDen L a) * ((1 - a) ^ 2 / 2) +
    zeroTwo L a (L / zeroDen L a) * ((1 - a) ^ 3 / 3) +
      zeroThree L a (L / zeroDen L a) * ((1 - a) ^ 4 / 4)

theorem zero_slice {L a : ℝ} (hL : 0 < L) (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∫ d in Ioo (0 : ℝ) (1 - a), (densA 0 L (a, d) / 8 + vertexDens 0 L (a, d) / 16) =
      zeroSlice L a := by
  have h1 : 0 ≤ 1 - a := by linarith [ha.2]
  rw [setIntegral_congr_fun measurableSet_Ioo fun d hd => zero_integrand hL (mem_tri.2 ⟨ha, hd⟩),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow, zeroSlice]
  push_cast
  ring

/-- The primitive at zero momentum. -/
def zeroPrim (L a : ℝ) : ℝ :=
  (1 - 2 * a) * (-(2 * L ^ 2 + 13 * L + 26) / (4 * (L + 4) ^ 2) / zeroDen L a +
    (3 * L ^ 2 - 8 * L - 8) / (72 * L * (L + 4)) / zeroDen L a ^ 2 +
      1 / (36 * L) / zeroDen L a ^ 3) - (a + L * (a ^ 2 / 2 - a ^ 3 / 3)) / (6 * L)

/-- The derivative of the primitive. -/
def zeroPrim' (L a : ℝ) : ℝ :=
  -2 * (-(2 * L ^ 2 + 13 * L + 26) / (4 * (L + 4) ^ 2) / zeroDen L a +
    (3 * L ^ 2 - 8 * L - 8) / (72 * L * (L + 4)) / zeroDen L a ^ 2 +
      1 / (36 * L) / zeroDen L a ^ 3) -
    (1 - 2 * a) ^ 2 * L * (-(2 * L ^ 2 + 13 * L + 26) / (4 * (L + 4) ^ 2) / zeroDen L a ^ 2 +
    2 * ((3 * L ^ 2 - 8 * L - 8) / (72 * L * (L + 4))) / zeroDen L a ^ 3 +
      3 * (1 / (36 * L)) / zeroDen L a ^ 4) - zeroDen L a / (6 * L)

theorem hasDerivAt_zeroPrim {L a : ℝ} (hL : 0 < L) (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (zeroPrim L) (zeroPrim' L a) a := by
  have Z0 := (zeroDen_pos hL ha).ne'
  have i := hasDerivAt_id' a
  have dZ : HasDerivAt (zeroDen L) ((1 - 2 * a) * L) a :=
    (((i.fun_mul (i.const_sub 1)).mul_const L).const_add 1).congr_deriv (by ring)
  have dp : HasDerivAt (fun a : ℝ => (a + L * (a ^ 2 / 2 - a ^ 3 / 3)) / (6 * L))
      (zeroDen L a / (6 * L)) a := by
    refine ((i.fun_add (((((hasDerivAt_pow 2 a).div_const 2).fun_sub
      ((hasDerivAt_pow 3 a).div_const 3))).const_mul L)).div_const (6 * L)).congr_deriv ?_
    unfold zeroDen
    push_cast
    ring
  unfold zeroPrim zeroPrim'
  generalize -(2 * L ^ 2 + 13 * L + 26) / (4 * (L + 4) ^ 2) = c1
  generalize (3 * L ^ 2 - 8 * L - 8) / (72 * L * (L + 4)) = c2
  generalize 1 / (36 * L) = c3
  have d1 := (hasDerivAt_const a c1).fun_div dZ Z0
  have d2 := (hasDerivAt_const a c2).fun_div (dZ.fun_pow 2) (pow_ne_zero 2 Z0)
  have d3 := (hasDerivAt_const a c3).fun_div (dZ.fun_pow 3) (pow_ne_zero 3 Z0)
  refine ((((i.const_mul 2).const_sub 1).fun_mul ((d1.fun_add d2).fun_add d3)).fun_sub
    dp).congr_deriv ?_
  generalize zeroDen L a / (6 * L) = w
  generalize zeroDen L a = Z at *
  push_cast
  field_simp
  ring

theorem zeroSlice_symm {L a : ℝ} (hL : 0 < L) (ha : a ∈ Ioo (0 : ℝ) 1) :
    zeroSlice L a + zeroSlice L (1 - a) = 2 * (zeroPrim' L a +
      (-3 * (L + 2) / (2 * (L + 4) ^ 2) * (zeroDen L a)⁻¹ - (23 * L - 6) / (36 * L))) := by
  have Z0 := (zeroDen_pos hL (Ioo_subset_Icc_self ha)).ne'
  have e : zeroDen L (1 - a) = zeroDen L a := by unfold zeroDen; ring
  have h4 : L + 4 ≠ 0 := by positivity
  simp only [zeroSlice, e]
  unfold zeroOne zeroTwo zeroThree zeroPrim'
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = zeroDen L a := ⟨_, rfl⟩
  rw [← hZ] at Z0 ⊢
  have hZ' : Z = 1 + a * (1 - a) * L := hZ
  have hL' := hL.ne'
  field_simp
  rw [hZ']
  ring

theorem continuousOn_zeroSlice {L : ℝ} (hL : 0 < L) : ContinuousOn (zeroSlice L) (Icc 0 1) := by
  have h : ContinuousOn (fun a => L / zeroDen L a) (Icc 0 1) :=
    continuousOn_const.div (by unfold zeroDen; fun_prop) fun a ha => (zeroDen_pos hL ha).ne'
  unfold zeroSlice zeroOne zeroTwo zeroThree
  fun_prop

/-- **The two classes at zero external momentum.** -/
theorem loopDensity_zero {L : ℝ} (hL : 0 < L) : loopDensity 0 L =
    (L ^ 2 + 4 * L + 12 - 6 * (L + 2) * bubble L) / (4 * (L + 4) ^ 2) := by
  have iA := integrableOn_densA hL le_rfl
  have iB := integrableOn_vertexDens le_rfl hL
  have iAB : IntegrableOn (fun p => densA 0 L p / 8 + vertexDens 0 L p / 16) ksUTri :=
    (iA.div_const 8).add (iB.div_const 16)
  have h4 : L + 4 ≠ 0 := by positivity
  rw [loopDensity, integral_densB le_rfl hL, ← integral_div, ← integral_div,
    ← integral_add (iA.div_const 8) (iB.div_const 16), integral_tri iAB,
    setIntegral_congr_fun measurableSet_Ioo fun a ha => zero_slice hL ha,
    integral_symmetrize (continuousOn_zeroSlice hL) fun a ha => zeroSlice_symm hL ha]
  have cD : ContinuousOn (zeroDen L) (Icc 0 1) := by unfold zeroDen; fun_prop
  have c1 : ContinuousOn (zeroPrim' L) (Icc 0 1) := by
    unfold zeroPrim'
    have hne : ∀ a ∈ Icc (0 : ℝ) 1, zeroDen L a ≠ 0 := fun a ha => (zeroDen_pos hL ha).ne'
    fun_prop (disch := first | assumption | exact fun a ha => pow_ne_zero _ (hne a ha))
  have c2 : ContinuousOn (fun a => (zeroDen L a)⁻¹) (Icc 0 1) :=
    cD.inv₀ fun a ha => (zeroDen_pos hL ha).ne'
  have i1 : IntegrableOn (zeroPrim' L) (Ioo 0 1) :=
    (c1.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun a => -3 * (L + 2) / (2 * (L + 4) ^ 2) * (zeroDen L a)⁻¹) (Ioo 0 1) :=
    ((c2.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).const_mul _
  have i3 : IntegrableOn (fun _ : ℝ => (23 * L - 6) / (36 * L)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp) (by simp)
  have e1 : ∫ a in Ioo (0 : ℝ) 1, zeroPrim' L a = zeroPrim L 1 - zeroPrim L 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a ha => ?_) ?_
    · rw [uIcc_of_le zero_le_one] at ha
      exact hasDerivAt_zeroPrim hL ha
    · refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le zero_le_one]
  have e2 : ∫ a in Ioo (0 : ℝ) 1, (zeroDen L a)⁻¹ = bubble L := rfl
  have e3 := integral_add i1 (i2.sub i3)
  simp only [Pi.sub_apply] at e3
  rw [e3, integral_sub i2 i3, integral_const_mul, e1, e2]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul, zeroPrim, zeroDen]
  have := hL.ne'
  field_simp
  ring

end

end QED.FourLoop.DressedLoop.Bridge

end
