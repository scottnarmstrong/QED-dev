/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeGauss

/-!
# The two classes over the triangle

The theorem of Gauss for the field `(fluxP, fluxQ)`: the values on the three edges are two
logarithms (`bubble`) and the integral of `edgeDens`. The result is `integral_classes`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

section Point

variable {K L : ℝ} (hK : 0 < K) (hL : 0 < L)

section

include hK hL

theorem continuousOn_fluxP : ContinuousOn (fun p : ℝ × ℝ => fluxP K L p.1 p.2) closedTri := by
  have hq := continuousOn_rootA hK.le hL
  have hA : Continuous (anglePrim K L) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_anglePrim hK.le hL t).continuousAt
  have hp : ContinuousOn (fun p : ℝ × ℝ => fluxP1 K L p.1 p.2 (rootA K p L) /
      (L + K * (p.1 * p.2 * rootA K p L) ^ 2)) closedTri := by
    unfold fluxP1
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p _ => (plus_pos hL hK.le _).ne'
  have h0 : ContinuousOn (fun p : ℝ × ℝ => fluxP0 K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxP0
    fun_prop
  unfold fluxP
  fun_prop

theorem continuousOn_fluxQ : ContinuousOn (fun p : ℝ × ℝ => fluxQ K L p.1 p.2) closedTri := by
  have hq := continuousOn_rootA hK.le hL
  have hp : ContinuousOn (fun p : ℝ × ℝ => fluxQ1 K L p.1 p.2 (rootA K p L) /
      (L + K * (p.1 * p.2 * rootA K p L) ^ 2)) closedTri := by
    unfold fluxQ1
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p _ => (plus_pos hL hK.le _).ne'
  have h0 : ContinuousOn (fun p : ℝ × ℝ => fluxQ0 K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxQ0
    fun_prop
  unfold fluxQ
  fun_prop

theorem continuousOn_rootDerivs :
    ContinuousOn (fun p : ℝ × ℝ => rootFst K L p.1 p.2) closedTri ∧
      ContinuousOn (fun p : ℝ × ℝ => rootSnd K L p.1 p.2) closedTri := by
  have hq := continuousOn_rootA hK.le hL
  unfold rootFst rootSnd
  constructor <;>
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      (minus_pos hK.le hL hp.1 hp.2.1 hp.2.2).ne'

theorem continuousOn_flux' : ContinuousOn (fun p : ℝ × ℝ => fluxP' K L p.1 p.2) closedTri ∧
    ContinuousOn (fun p : ℝ × ℝ => fluxQ' K L p.1 p.2) closedTri := by
  have hq := continuousOn_rootA hK.le hL
  obtain ⟨h1, h2⟩ := continuousOn_rootDerivs hK hL
  have hA : Continuous (anglePrim K L) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_anglePrim hK.le hL t).continuousAt
  have hS := continuous_angleSlope hK.le hL
  have p0 : ∀ p : ℝ × ℝ, (L + K * (p.1 * p.2 * rootA K p L) ^ 2) ^ 2 ≠ 0 := fun p =>
    (pow_pos (plus_pos hL hK.le _) 2).ne'
  have a1 : ContinuousOn (fun p : ℝ × ℝ => fluxP0x K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxP0x; fun_prop
  have a2 : ContinuousOn (fun p : ℝ × ℝ => fluxP0q K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxP0q; fun_prop
  have a3 : ContinuousOn (fun p : ℝ × ℝ => fluxP1x K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxP1x; fun_prop
  have a4 : ContinuousOn (fun p : ℝ × ℝ => fluxP1q K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxP1q; fun_prop
  have a5 : ContinuousOn (fun p : ℝ × ℝ => fluxP1 K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxP1; fun_prop
  have b1 : ContinuousOn (fun p : ℝ × ℝ => fluxQ0x K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxQ0x; fun_prop
  have b2 : ContinuousOn (fun p : ℝ × ℝ => fluxQ0q K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxQ0q; fun_prop
  have b3 : ContinuousOn (fun p : ℝ × ℝ => fluxQ1x K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxQ1x; fun_prop
  have b4 : ContinuousOn (fun p : ℝ × ℝ => fluxQ1q K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxQ1q; fun_prop
  have b5 : ContinuousOn (fun p : ℝ × ℝ => fluxQ1 K L p.1 p.2 (rootA K p L)) closedTri := by
    unfold fluxQ1; fun_prop
  constructor
  · unfold fluxP'
    exact (((a1.add (a2.mul h1)).add (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p _ => p0 p)).div_const _).sub (by fun_prop)
  · unfold fluxQ'
    exact ((b1.add (b2.mul h2)).add (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p _ => p0 p)).div_const _

end

theorem integral_reflect (f : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, f (1 - x) = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left]
  simp

/-- An integral over `(0, 1)` from the symmetrization of the integrand. -/
theorem integral_symmetrize {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x + f (1 - x) = 2 * g x) :
    ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in Ioo (0 : ℝ) 1, g x := by
  have hf' : ContinuousOn (fun x => f (1 - x)) (Icc 0 1) :=
    hf.comp (by fun_prop) fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have i1 : IntegrableOn f (Ioo 0 1) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun x => f (1 - x)) (Ioo 0 1) :=
    (hf'.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have e := integral_add i1 i2
  rw [integral_reflect, setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul] at e
  linarith

/-- The logarithm of the one-loop bubble at the squared Euclidean momentum `K`. -/
def bubble (K : ℝ) : ℝ := ∫ x in Ioo (0 : ℝ) 1, (1 + x * (1 - x) * K)⁻¹

theorem continuousOn_bubble {K : ℝ} (hK : 0 ≤ K) :
    ContinuousOn (fun x : ℝ => (1 + x * (1 - x) * K)⁻¹) (Icc 0 1) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have := mul_nonneg (mul_nonneg hx.1 h1) hK
  linarith

theorem integral_bubble_sub {K : ℝ} (hK : 0 ≤ K) (c : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, (48 * (1 + x * (1 - x) * K)⁻¹ - c) = 48 * bubble K - c := by
  have i : IntegrableOn (fun x : ℝ => 48 * (1 + x * (1 - x) * K)⁻¹) (Ioo 0 1) :=
    (((continuousOn_bubble hK).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self).const_mul 48
  rw [integral_sub i (integrableOn_const (by simp) (by simp)), integral_const_mul, bubble]
  simp

include hK hL

theorem edge_fst : ∫ x in Ioo (0 : ℝ) 1, fluxP K L 0 x = 48 * bubble K -
    (-256 * L ^ 2 + 384 * K - 600 * K * L + 192 * K ^ 2) / (3 * K * L) := by
  rw [← integral_bubble_sub hK.le]
  refine integral_symmetrize ((continuousOn_fluxP hK hL).comp (f := fun x : ℝ => ((0 : ℝ), x))
    (by fun_prop) fun x hx => ⟨le_rfl, hx.1, by simpa using hx.2⟩) fun x hx => ?_
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have rel := rootA_eq hK.le hL le_rfl hx.1.le (by linarith : (0 : ℝ) + x ≤ 1)
  have e : rootA K (0, 1 - x) L = rootA K (0, x) L := by
    simp only [rootA, coefN]
    ring_nf
  have hp : 0 < 1 + x * (1 - x) * K := by
    have := mul_pos (mul_pos hx.1 h1) hK
    linarith
  have hq : rootA K (0, x) L * (1 + x * (1 - x) * K) = L := by linear_combination -rel
  have key := fluxP_edge hL.ne' hq
  have hz : anglePrim K L 0 = 0 := by simp [anglePrim]
  simp only [fluxP, e, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, hz, sub_zero]
  rw [← add_div, key, eq_div_of_mul_eq hp.ne' hq]
  field_simp
  ring

theorem edge_snd : ∫ x in Ioo (0 : ℝ) 1, fluxQ K L x 0 = 48 * bubble L -
    (-624 * L - 144 * L ^ 2 - 712 * K * L) / (3 * K * L) := by
  rw [← integral_bubble_sub hL.le]
  refine integral_symmetrize ((continuousOn_fluxQ hK hL).comp (f := fun x : ℝ => (x, (0 : ℝ)))
    (by fun_prop) fun x hx => ⟨hx.1, le_rfl, by simpa using hx.2⟩) fun x hx => ?_
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have rel := rootA_eq hK.le hL hx.1.le le_rfl (by linarith : x + (0 : ℝ) ≤ 1)
  have e : rootA K (1 - x, 0) L = rootA K (x, 0) L := by
    simp only [rootA, coefN]
    ring_nf
  have hp : 0 < 1 + x * (1 - x) * L := by
    have := mul_pos (mul_pos hx.1 h1) hL
    linarith
  have hq : rootA K (x, 0) L * (1 + x * (1 - x) * L) = L := by linear_combination -rel
  have key := fluxQ_edge (K := K) hL.ne' hq
  simp only [fluxQ, e, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  rw [← add_div, key, eq_div_of_mul_eq hp.ne' hq]
  field_simp
  ring

theorem continuousOn_edgeDens : ContinuousOn (edgeDens K L) (Icc 0 1) := by
  have hq : ContinuousOn (fun x : ℝ => rootA K (x, 1 - x) L) (Icc 0 1) :=
    (continuousOn_rootA hK.le hL).comp (f := fun x : ℝ => (x, 1 - x)) (by fun_prop)
      fun x hx => ⟨hx.1, by simpa using hx.2, by simp⟩
  unfold edgeDens
  fun_prop

theorem edge_hyp_point {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    fluxP K L x (1 - x) + fluxQ K L x (1 - x) + (fluxP K L (1 - x) x + fluxQ K L (1 - x) x) =
      2 * (-8 * edgeDens K L x +
        (624 * L + 400 * L ^ 2 - 384 * K + 1552 * K * L - 192 * K ^ 2) / (3 * K * L)) := by
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have rel := rootA_eq hK.le hL hx.1.le h1 (by linarith : x + (1 - x) ≤ 1)
  have e : rootA K (1 - x, x) L = rootA K (x, 1 - x) L := by
    simp only [rootA, coefN]
    ring_nf
  have e1 : (1 - x) * x = x * (1 - x) := by ring
  obtain ⟨q, hq⟩ : ∃ q, q = rootA K (x, 1 - x) L := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = L + K * (x * (1 - x) * q) ^ 2 := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by rw [hp]; exact (plus_pos hL hK.le _).ne'
  have key := flux_edge (K := K) (L := L) (x := x) hp hp0 (by rw [hq]; linear_combination rel)
  have z1 : 1 - x - (1 - x) = 0 := sub_self _
  have z2 : 1 - (1 - x) - x = 0 := by ring
  have f1 : fluxP K L x (1 - x) =
      (fluxP0 K L x (1 - x) q + fluxP1 K L x (1 - x) q / p) / (3 * K * L) := by
    rw [fluxP, z1, zero_mul, mul_zero, sub_zero, ← hq, ← hp]
  have f2 : fluxP K L (1 - x) x =
      (fluxP0 K L (1 - x) x q + fluxP1 K L (1 - x) x q / p) / (3 * K * L) := by
    rw [fluxP, z2, zero_mul, mul_zero, sub_zero, e, e1, ← hq, ← hp]
  have f3 : fluxQ K L x (1 - x) =
      (fluxQ0 K L x (1 - x) q + fluxQ1 K L x (1 - x) q / p) / (3 * K * L) := by
    rw [fluxQ, ← hq, ← hp]
  have f4 : fluxQ K L (1 - x) x =
      (fluxQ0 K L (1 - x) x q + fluxQ1 K L (1 - x) x q / p) / (3 * K * L) := by
    rw [fluxQ, e, e1, ← hq, ← hp]
  rw [f1, f2, f3, f4, ← add_div, ← add_div, ← add_div, key, edgeDens, ← hq]
  field_simp
  ring

theorem edge_hyp : ∫ x in Ioo (0 : ℝ) 1, (fluxP K L x (1 - x) + fluxQ K L x (1 - x)) =
    -8 * (∫ x in Ioo (0 : ℝ) 1, edgeDens K L x) +
      (624 * L + 400 * L ^ 2 - 384 * K + 1552 * K * L - 192 * K ^ 2) / (3 * K * L) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (624 * L + 400 * L ^ 2 - 384 * K + 1552 * K * L - 192 * K ^ 2) /
    (3 * K * L) := ⟨_, rfl⟩
  have h3 := fun x hx => edge_hyp_point hK hL (x := x) hx
  rw [← hc] at h3 ⊢
  have h0 := continuousOn_edgeDens hK hL
  have hc : ContinuousOn (fun x : ℝ => (x, 1 - x)) (Icc 0 1) := by fun_prop
  have hm : MapsTo (fun x : ℝ => (x, 1 - x)) (Icc 0 1) closedTri :=
    fun x hx => ⟨hx.1, by simpa using hx.2, by simp⟩
  have h1 : ContinuousOn (fun x : ℝ => fluxP K L x (1 - x)) (Icc 0 1) :=
    (continuousOn_fluxP hK hL).comp (f := fun x : ℝ => (x, 1 - x)) hc hm
  have h2 : ContinuousOn (fun x : ℝ => fluxQ K L x (1 - x)) (Icc 0 1) :=
    (continuousOn_fluxQ hK hL).comp (f := fun x : ℝ => (x, 1 - x)) hc hm
  generalize edgeDens K L = E at *
  generalize fluxP K L = P at *
  generalize fluxQ K L = Q at *
  have i : IntegrableOn (fun x : ℝ => -8 * E x) (Ioo 0 1) :=
    ((h0.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).const_mul (-8)
  have e : ∫ x in Ioo (0 : ℝ) 1, (-8 * E x + c) = -8 * (∫ x in Ioo (0 : ℝ) 1, E x) + c := by
    rw [integral_add i (integrableOn_const (by simp) (by simp)), integral_const_mul]
    simp
  rw [← e]
  refine integral_symmetrize (f := fun x => P x (1 - x) + Q x (1 - x)) (h1.add h2) fun x hx => ?_
  simp only [sub_sub_cancel]
  exact h3 x hx

theorem continuousOn_aux :
    ContinuousOn (auxOne K L) closedTri ∧ ContinuousOn (auxTwo K L) closedTri := by
  have hq := continuousOn_rootA hK.le hL
  unfold auxOne auxTwo
  constructor
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.sub (ContinuousOn.add (by fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun p _ => (plus_pos hL hK.le _).ne'))
        (by fun_prop))
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      (mul_pos hL (minus_pos hK.le hL hp.1 hp.2.1 hp.2.2)).ne'

omit hK in
theorem integrableOn_densA (hK : 0 ≤ K) : IntegrableOn (densA K L) ksUTri := by
  refine ((integrable_weightA (16 * (7 + K))).mul_const (√L)).mono'
    ((measurable_densA K).comp (by fun_prop : Measurable fun z : ℝ × ℝ => (L, z))
      |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_tri] with z hz
  exact (nodeA hK one_pos hz).dens_bound' hL

/-- **The two classes over the triangle at positive momenta.** -/
theorem integral_classes : 48 * K / L * loopDensity K L + (∫ p in ksUTri, auxOne K L p) +
    ∫ p in ksUTri, auxTwo K L p =
      80 - 48 * bubble K - 48 * bubble L - 8 * ∫ x in Ioo (0 : ℝ) 1, edgeDens K L x := by
  have iA := integrableOn_densA hL hK.le
  have iB := integrableOn_vertexDens hK.le hL
  obtain ⟨c1, c2⟩ := continuousOn_aux hK hL
  have i1 := integrableOn_tri_of_continuousOn c1
  have i2 := integrableOn_tri_of_continuousOn c2
  have iAB : IntegrableOn
      (fun p => 48 * K / L * (densA K L p / 8 + vertexDens K L p / 16)) ksUTri :=
    ((iA.div_const 8).add (iB.div_const 16)).const_mul _
  have lhs : 48 * K / L * loopDensity K L + (∫ p in ksUTri, auxOne K L p) +
      ∫ p in ksUTri, auxTwo K L p = ∫ p in ksUTri, (fluxP' K L p.1 p.2 + fluxQ' K L p.1 p.2) := by
    rw [loopDensity, integral_densB hK.le hL, ← integral_div, ← integral_div,
      ← integral_add (iA.div_const 8) (iB.div_const 16), ← integral_const_mul,
      ← integral_add iAB i1]
    refine (integral_add (iAB.add i1) i2).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_tri fun p hp => ?_
    exact divergence_eq hK hL hp.1.le hp.2.1.le hp.2.2.le
  obtain ⟨d1, d2⟩ := continuousOn_flux' hK hL
  rw [lhs, integral_div_tri (fun a d ha hd h => hasDerivAt_fluxP hK hL ha hd h)
    (fun a d ha hd h => hasDerivAt_fluxQ hK hL ha hd h) d1 d2]
  have onI : ∀ {F : ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ}, ContinuousOn F closedTri → Continuous f →
      MapsTo f (Icc 0 1) closedTri → IntegrableOn (fun x => F (f x)) (Ioo 0 1) :=
    fun hF hf hm => ((hF.comp hf.continuousOn hm).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have cP := continuousOn_fluxP hK hL
  have cQ := continuousOn_fluxQ hK hL
  have m1 : MapsTo (fun x : ℝ => (1 - x, x)) (Icc 0 1) closedTri :=
    fun x hx => ⟨by simpa using hx.2, hx.1, by simp⟩
  have m2 : MapsTo (fun x : ℝ => ((0 : ℝ), x)) (Icc 0 1) closedTri :=
    fun x hx => ⟨le_rfl, hx.1, by simpa using hx.2⟩
  have m3 : MapsTo (fun x : ℝ => (x, 1 - x)) (Icc 0 1) closedTri :=
    fun x hx => ⟨hx.1, by simpa using hx.2, by simp⟩
  have m4 : MapsTo (fun x : ℝ => (x, (0 : ℝ))) (Icc 0 1) closedTri :=
    fun x hx => ⟨hx.1, le_rfl, by simpa using hx.2⟩
  have j1 := onI cP (by fun_prop) m1
  have j1' := onI cP (by fun_prop) m3
  have j2 := onI cP (by fun_prop) m2
  have j3 := onI cQ (by fun_prop) m3
  have j4 := onI cQ (by fun_prop) m4
  have r := integral_reflect fun x => fluxP K L x (1 - x)
  simp only [sub_sub_cancel] at r
  have h3 := edge_hyp hK hL
  rw [integral_add j1' j3] at h3
  rw [integral_sub j1 j2, integral_sub j3 j4, r, edge_fst hK hL, edge_snd hK hL]
  have c0 : 3 * K * L ≠ 0 := by positivity
  have fin : (624 * L + 400 * L ^ 2 - 384 * K + 1552 * K * L - 192 * K ^ 2) / (3 * K * L) +
      (-256 * L ^ 2 + 384 * K - 600 * K * L + 192 * K ^ 2) / (3 * K * L) +
      (-624 * L - 144 * L ^ 2 - 712 * K * L) / (3 * K * L) = 80 := by
    rw [← add_div, ← add_div, div_eq_iff c0]
    ring
  linarith

end Point

end

end QED.FourLoop.DressedLoop.Bridge

end
