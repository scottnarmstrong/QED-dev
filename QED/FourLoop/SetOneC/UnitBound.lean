/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.UnitBoundLead
public import QED.FourLoop.SetOneC.Interfaces

/-!
# The two-loop density of one flavour: bounds that are uniform in the momentum

**`unitBound`** proves `UnitBoundStatement` with `β = 1/2`: the derivative of `unitDensity s u` in
`s` is at most `C u ^ (-3/2)` and its mixed derivative at most `C u ^ (-5/2)`, for all `s ≥ 0` and
`u > 0`, and both are jointly continuous.

The derivative in `s` is an integral over the parameters of the two classes. At each point it is a
term of order `1/u` plus a remainder (`hasDerivAt_nodeA`, `hasDerivAt_nodeB`). The terms of order
`1/u` add up to the one of the mass counterterm (`lead_total`), and the remainders satisfy the
bounds with an integrable weight (`tail_remA`, `tail_remB`). So
`unitDensity s u = ∫ t in 0..s, unitSlope t u` with `unitSlope` the integral of the remainders.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.ChainProof.SetAKS
open QED.Integration.Feynman (simplexSet simplexPoint isCompact_simplexSet
  measurableSet_simplexSet)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.UnitBound

noncomputable section

/-! ### The integrated remainders -/

/-- The integral of the remainder of the self-energy class. -/
def restA (s u : ℝ) : ℝ := ∫ p in square, remA p.1 p.2 s u

/-- The integral of the remainder of the vertex class. -/
def restB (s u : ℝ) : ℝ := ∫ p, remB p.1.1 p.1.2 p.2 s u ∂cube

/-- The remainder of the mass counterterm. -/
def restM (_ u : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, (1 + x) * (x ^ 2 / (u * denQ x (fun _ => 1) 0 u))

theorem integrable_edge_sq : Integrable (fun p : ℝ × ℝ => edge p.1) (volume.restrict square) := by
  rw [square_eq]
  exact integrableOn_edge.integrable.comp_fst _

theorem integrable_edge_cube : Integrable (fun p : (ℝ × ℝ) × ℝ => edge p.1.1) cube :=
  integrable_edge_sq.comp_fst _

theorem measurable_remA (u : ℝ) :
    Measurable fun p : ℝ × (ℝ × ℝ) => remA p.2.1 p.2.2 p.1 u := by
  unfold remA leadA coefA coefA' denL denS denR denQ loopA hump
  fun_prop

theorem measurable_remB (u : ℝ) :
    Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => remB p.2.1.1 p.2.1.2 p.2.2 p.1 u := by
  have hY : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => ksDYmax p.2.1.2 p.2.2 := by
    unfold ksDYmax; fun_prop
  have hE : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => numE p.2.1.1 p.2.1.2 p.2.2 := by
    unfold numE shiftB; fun_prop
  have hH : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => numH p.2.1.1 p.2.1.2 p.2.2 := by
    unfold numH shiftB; fun_prop
  have hK : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => numK p.2.1.1 p.2.1.2 p.2.2 := by
    unfold numK shiftB hump; fun_prop
  have ha : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => loopA p.2.1.2 p.1 := by
    unfold loopA hump; fun_prop
  have hA : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => loopA p.2.2 p.1 := by
    unfold loopA hump; fun_prop
  have hk : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => hump p.2.2 := by unfold hump; fun_prop
  have hl : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => hump p.2.1.2 := by unfold hump; fun_prop
  have hq : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => denQ p.2.1.1 (loopA p.2.1.2) p.1 u := by
    unfold denQ; fun_prop
  have hR : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => denR p.2.1.1 (loopA p.2.1.2) p.1 u := by
    unfold denR; fun_prop
  have hS : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) =>
      denS p.2.1.1 (ksDYmax p.2.1.2 p.2.2) (loopA p.2.1.2) (loopA p.2.2) p.1 u := by
    unfold denS; fun_prop
  have hL : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) =>
      denL p.2.1.1 (ksDYmax p.2.1.2 p.2.2) (loopA p.2.1.2) (loopA p.2.2) p.1 u := by
    unfold denL; fun_prop
  unfold remB coefB
  fun_prop

theorem tail_restA : Tail (∫ p in square, 400 * edge p.1) restA := by
  refine Tail.integral (integrable_edge_sq.const_mul 400) ?_ fun s u _ _ =>
    ((measurable_remA u).comp measurable_prodMk_left).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurable_square] with p hp using tail_remA hp.1 hp.2

theorem tail_restB : Tail (∫ p, 2080 * edge p.1.1 ∂cube) restB := by
  refine Tail.integral (integrable_edge_cube.const_mul 2080) ?_ fun s u _ _ =>
    ((measurable_remB u).comp measurable_prodMk_left).aestronglyMeasurable
  filter_upwards [cube_mem] with p hp using tail_remB hp.1 hp.2.1 hp.2.2

/-- The data of the mass counterterm. -/
theorem nodeM {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : Node x 1 (fun _ => 1) (fun _ => 1) where
  mem := hx
  pos := one_pos
  le := le_rfl
  cont := continuousOn_const
  cont' := continuousOn_const
  one _ _ := le_rfl
  one' _ _ := le_rfl

theorem tail_restM : Tail (∫ x in Ioo (0 : ℝ) 1, 2 * edge x) restM := by
  refine Tail.integral (F := fun x _ u => (1 + x) * (x ^ 2 / (u * denQ x (fun _ => 1) 0 u)))
    (integrableOn_edge.integrable.const_mul 2) ?_ fun s u _ _ =>
      Measurable.aestronglyMeasurable (by unfold denQ; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (nodeM hx).atom₄.coef (c := fun _ => 1 + x) continuousOn_const fun s _ => by
    rw [abs_of_pos (by linarith [hx.1])]
    linarith [hx.2]

/-- **The derivative of `unitDensity` in `s`.** -/
def unitSlope (s u : ℝ) : ℝ :=
  1 / 8 * restA s u + 1 / 16 * restB s u + slopeD s / 2 * restM s u

theorem exists_tail : ∃ W, Tail W unitSlope := by
  have h1 := tail_restA.coef (c := fun _ => 1 / 8) (K := 1 / 8) continuousOn_const
    fun _ _ => by norm_num
  have h2 := tail_restB.coef (c := fun _ => 1 / 16) (K := 1 / 16) continuousOn_const
    fun _ _ => by norm_num
  have h3 := tail_restM.coef (c := fun s => slopeD s / 2) (K := 2)
    (continuousOn_slopeD.div_const 2) fun s hs => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [slopeD_bound hs]
  exact ⟨_, (h1.add h2).add h3⟩

/-- The derivative in `s` of the vertex class at a point of the cube. -/
def fullB (u : ℝ) (p : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ :=
  p.1.1 * leadB p.2 t / u + layerB p.1.1 p.1.2 p.2 t u + remB p.1.1 p.1.2 p.2 t u

theorem measurable_fullB (u : ℝ) :
    Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => fullB u p.2 p.1 := by
  have h1 : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => p.2.1.1 * leadB p.2.2 p.1 / u := by
    unfold leadB loopA hump
    fun_prop
  have h2 : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => layerB p.2.1.1 p.2.1.2 p.2.2 p.1 u := by
    unfold layerB denQ loopA hump ksDYmax
    fun_prop
  exact (h1.add h2).add (measurable_remB u)

/-! ### The self-energy class -/

section Class

variable {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
include hs hu

theorem slope_nestA :
    Integrable (fun p : ℝ × ℝ => p.1⁻¹ * ksDYA 1 u p.1 s p.2 - p.1⁻¹ * ksDYA 1 u p.1 0 p.2)
      (volume.restrict square) ∧
    ∫ p in square, (p.1⁻¹ * ksDYA 1 u p.1 s p.2 - p.1⁻¹ * ksDYA 1 u p.1 0 p.2) =
      ∫ t in (0 : ℝ)..s, ∫ p in square, (leadA p.1 p.2 t / u + remA p.1 p.2 t u) := by
  have hB : Integrable (fun p : ℝ × ℝ => 128 / u + 400 * edge p.1 * u ^ (-1 - 1 / 2 : ℝ))
      (volume.restrict square) :=
    (integrable_const (128 / u)).add ((integrable_edge_sq.const_mul 400).mul_const _)
  refine integral_slope (f := fun p t => p.1⁻¹ * ksDYA 1 u p.1 t p.2)
    (G := fun p t => leadA p.1 p.2 t / u + remA p.1 p.2 t u)
    hB ?_ ?_ hs
  · have h : Measurable fun p : ℝ × (ℝ × ℝ) => leadA p.2.1 p.2.2 p.1 / u := by
      unfold leadA coefA coefA' loopA hump
      fun_prop
    have hr := measurable_remA u
    fun_prop
  · filter_upwards [ae_restrict_mem measurable_square] with p hp
    have T := tail_remA hp.1 hp.2
    have c1 : ContinuousOn (fun t => leadA p.1 p.2 t / u) (Ici 0) :=
      (continuousOn_leadA hp.2).div_const u
    have c2 := T.slice hu
    refine ⟨c1.add c2, fun t ht => ⟨hasDerivAt_nodeA hp.1 hp.2 ht hu, ?_⟩⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ (T.bound t u ht hu))
    rw [abs_div, abs_of_pos hu]
    exact div_le_div_of_nonneg_right (leadA_bound hp.1 hp.2 ht) hu.le

theorem unitNestA_eq : unitNestA s u =
    ∫ p in square, (p.1⁻¹ * ksDYA 1 u p.1 s p.2 - p.1⁻¹ * ksDYA 1 u p.1 0 p.2) := by
  have hI := (slope_nestA hs hu).1
  rw [square_eq] at hI ⊢
  rw [integral_prod _ hI]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : -(4 * (1 : ℝ) ^ 2) < s := by linarith
  have h0 : -(4 * (1 : ℝ) ^ 2) < 0 := by norm_num
  have c1 := (ksD_continuousOn_ksDYA one_pos h1 hx hu).intervalIntegrable_of_Icc
    zero_le_one (μ := volume)
  have c0 := (ksD_continuousOn_ksDYA one_pos h0 hx hu).intervalIntegrable_of_Icc
    zero_le_one (μ := volume)
  simp only [← mul_sub, integral_const_mul]
  congr 1
  rw [integral_sub (ksD_integrableOn_ksDGA one_pos h1 hx hu)
    (ksD_integrableOn_ksDGA one_pos h0 hx hu), ksD_integral_ksDGA one_pos h1 hx hu,
    ksD_integral_ksDGA one_pos h0 hx hu, ← intervalIntegral.integral_sub c1 c0,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem inner_nestA : ∫ p in square, (leadA p.1 p.2 s / u + remA p.1 p.2 s u) =
    (∫ p in square, leadA p.1 p.2 s) / u + restA s u := by
  have hI : Integrable (fun p : ℝ × ℝ => remA p.1 p.2 s u) (volume.restrict square) := by
    refine ((integrable_edge_sq.const_mul 400).mul_const (u ^ (-1 - 1 / 2 : ℝ))).mono'
      ((measurable_remA u).comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurable_square] with p hp
    exact (tail_remA hp.1 hp.2).bound s u hs hu
  rw [integral_add ((integrable_leadA hs).div_const u) hI, integral_div]
  rfl

/-! ### The vertex class -/

omit hs in
theorem fullB_point {r b w : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fullB u ((r, b), w)) (Ici 0) ∧
      ∀ t, 0 ≤ t → |fullB u ((r, b), w) t| ≤
        16 / u + 16 * (2 / (min 1 u / 2) ^ 2) + 2080 * edge r * u ^ (-1 - 1 / 2 : ℝ) := by
  have T := tail_remB hr hb hw
  have nA : ∀ t ∈ Ici (0 : ℝ), loopA w t ≠ 0 := fun t ht =>
    (zero_lt_one.trans_le (loopA_ge hw ht)).ne'
  have nq : ∀ t ∈ Ici (0 : ℝ), denQ r (loopA b) t u ^ 2 ≠ 0 := fun t ht =>
    pow_ne_zero 2 ((nodeB hr hb hw).q_pos ht hu).ne'
  have cl : ContinuousOn (fun t => leadB w t) (Ici 0) :=
    continuousOn_const.div (continuous_loopA w).continuousOn nA
  have cq : Continuous fun t => denQ r (loopA b) t u ^ 2 := by
    unfold denQ loopA; fun_prop
  have c1 : ContinuousOn (fun t => r * leadB w t / u) (Ici 0) :=
    (continuousOn_const.mul cl).div_const u
  have c2 : ContinuousOn (fun t => layerB r b w t u) (Ici 0) :=
    continuousOn_const.mul (continuousOn_const.div cq.continuousOn nq)
  refine ⟨(c1.add c2).add (T.slice hu), fun t ht => ?_⟩
  have b1 : |r * leadB w t / u| ≤ 16 / u := by
    rw [abs_div, abs_of_pos hu]
    exact div_le_div_of_nonneg_right (unit_mul hr.1.le hr.2.le (leadB_bound hw ht)) hu.le
  have b2 := layerB_bound hr hb hw ht hu
  have b3 := T.bound t u ht hu
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)

omit hs hu in
theorem integrable_fullB (u : ℝ) : Integrable (fun p : (ℝ × ℝ) × ℝ =>
    16 / u + 16 * (2 / (min 1 u / 2) ^ 2) + 2080 * edge p.1.1 * u ^ (-1 - 1 / 2 : ℝ)) cube :=
  (integrable_const (16 / u + 16 * (2 / (min 1 u / 2) ^ 2))).add
    ((integrable_edge_cube.const_mul 2080).mul_const _)

omit hs in
theorem fullB_ae : ∀ᵐ p ∂cube, ContinuousOn (fullB u p) (Ici 0) ∧ ∀ t, 0 ≤ t →
    HasDerivAt (fun t => ksDYB 1 u (ksUPtB p.1.1 p.1.2) t p.2) (fullB u p t) t ∧
      |fullB u p t| ≤ 16 / u + 16 * (2 / (min 1 u / 2) ^ 2) +
        2080 * edge p.1.1 * u ^ (-1 - 1 / 2 : ℝ) := by
  filter_upwards [cube_mem] with p hp
  have h := fullB_point hu hp.1 hp.2.1 hp.2.2
  refine ⟨h.1, fun t ht => ⟨?_, h.2 t ht⟩⟩
  exact hasDerivAt_nodeB hp.1 hp.2.1 hp.2.2 ht hu

theorem slope_nestB :
    Integrable (fun p : (ℝ × ℝ) × ℝ => ksDYB 1 u (ksUPtB p.1.1 p.1.2) s p.2 -
      ksDYB 1 u (ksUPtB p.1.1 p.1.2) 0 p.2) cube ∧
    ∫ p, (ksDYB 1 u (ksUPtB p.1.1 p.1.2) s p.2 - ksDYB 1 u (ksUPtB p.1.1 p.1.2) 0 p.2) ∂cube =
      ∫ t in (0 : ℝ)..s, ∫ p, fullB u p t ∂cube :=
  integral_slope (ν := cube) (f := fun p t => ksDYB 1 u (ksUPtB p.1.1 p.1.2) t p.2)
    (G := fullB u) (integrable_fullB u) (measurable_fullB u) (fullB_ae hu) hs

theorem inner_nestB : ∫ p, fullB u p s ∂cube =
    (∫ w in Ioo (0 : ℝ) 1, leadB w s) / u + restB s u := by
  unfold fullB
  have hI : Integrable (fun p : (ℝ × ℝ) × ℝ => remB p.1.1 p.1.2 p.2 s u) cube := by
    refine ((integrable_edge_cube.const_mul 2080).mul_const (u ^ (-1 - 1 / 2 : ℝ))).mono'
      ((measurable_remB u).comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [cube_mem] with p hp
    exact (tail_remB hp.1 hp.2.1 hp.2.2).bound s u hs hu
  have h1 : Integrable (fun p : (ℝ × ℝ) × ℝ => p.1.1 * leadB p.2 s) cube := by
    refine (integrable_const (16 : ℝ)).mono' (Measurable.aestronglyMeasurable (by
      unfold leadB loopA hump
      fun_prop)) ?_
    filter_upwards [cube_mem] with p hp
    exact unit_mul hp.1.1.le hp.1.2.le (leadB_bound hp.2.2 hs)
  have h2 := integrable_layerB hs hu
  have h12 : Integrable (fun p : (ℝ × ℝ) × ℝ => p.1.1 * leadB p.2 s / u +
      layerB p.1.1 p.1.2 p.2 s u) cube := (h1.div_const u).add h2
  rw [integral_add h12 hI, integral_add (h1.div_const u) h2, integral_div,
    integral_first, integral_layerB hs hu, restB]
  ring

omit hs in
theorem continuousOn_ksDYB {r b : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) : ContinuousOn (ksDYB 1 u (ksUPtB r b) t) (Icc 0 1) := by
  have hR : 0 < denR r (loopA b) t u :=
    (nodeB hr hb (w := 1 / 2) (by norm_num)).R_pos ht hu
  have cA : Continuous fun w => loopA w t := by unfold loopA hump; fun_prop
  have cY : Continuous fun w => ksDYmax b w := by unfold ksDYmax; fun_prop
  have cE : Continuous (numE r b) := by unfold numE shiftB; fun_prop
  have cH : Continuous (numH r b) := by unfold numH shiftB; fun_prop
  have ck : Continuous hump := by unfold hump; fun_prop
  have hA : ∀ w ∈ Icc (0 : ℝ) 1, 0 < loopA w t := fun w hw => by
    have : 0 ≤ hump w * t := mul_nonneg (mul_nonneg hw.1 (by linarith [hw.2])) ht
    unfold loopA
    linarith
  have hS : ∀ w ∈ Icc (0 : ℝ) 1, 0 < loopA w t + denR r (loopA b) t u * ksDYmax b w :=
    fun w hw => by
      have := mul_nonneg hR.le (ksD_ksDYmax_nonneg hb hw)
      linarith [hA w hw]
  have cS : Continuous fun w => loopA w t + denR r (loopA b) t u * ksDYmax b w := by fun_prop
  have cL : ContinuousOn (fun w => Real.log ((loopA w t + denR r (loopA b) t u * ksDYmax b w) /
      loopA w t)) (Icc 0 1) :=
    (cS.continuousOn.div cA.continuousOn fun w hw => (hA w hw).ne').log fun w hw =>
      (div_pos (hS w hw) (hA w hw)).ne'
  have cq : ContinuousOn (fun w => ksDYmax b w /
      (loopA w t * (loopA w t + denR r (loopA b) t u * ksDYmax b w))) (Icc 0 1) :=
    cY.continuousOn.div (by fun_prop) fun w hw => (mul_pos (hA w hw) (hS w hw)).ne'
  refine ContinuousOn.congr ?_ fun w _ => ksDYB_eq hr b w u t
  simp only [ksDJ1, ksDJ2]
  fun_prop

theorem unitNestB_eq : unitNestB s u =
    ∫ p, (ksDYB 1 u (ksUPtB p.1.1 p.1.2) s p.2 - ksDYB 1 u (ksUPtB p.1.1 p.1.2) 0 p.2) ∂cube := by
  have hI := (slope_nestB hs hu).1
  have h1 : -(4 * (1 : ℝ) ^ 2) < s := by linarith
  have h0 : -(4 * (1 : ℝ) ^ 2) < 0 := by norm_num
  have e : unitNestB s u = ∫ q in simplexSet 2, (fun x : Fin 3 → ℝ => (1 - x 2)⁻¹ *
      ((∫ w in (0 : ℝ)..1, ksDYB 1 u x s w) - ∫ w in (0 : ℝ)..1, ksDYB 1 u x 0 w))
        (simplexPoint q) := by
    refine setIntegral_congr_ae (measurableSet_simplexSet 2) ?_
    have h := QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (⟨0, two_pos⟩ : Fin 2)
    filter_upwards [h.mem_iff] with q hq hqs
    have hq' : q ∈ openSimplex 2 := hq.mp hqs
    have a1 := ksD_ksDGB_aux one_pos h1 hq' hu
    have a0 := ksD_ksDGB_aux one_pos h0 hq' hu
    rw [integral_sub (a1.1.integrableOn_compact (isCompact_simplexSet 2))
      (a0.1.integrableOn_compact (isCompact_simplexSet 2)), a1.2, a0.2]
  rw [e]
  refine (ksU_integral_simplex_eq (fun x : Fin 3 → ℝ => (1 - x 2)⁻¹ *
    ((∫ w in (0 : ℝ)..1, ksDYB 1 u x s w) - ∫ w in (0 : ℝ)..1, ksDYB 1 u x 0 w))).trans ?_
  unfold cube at hI ⊢
  rw [integral_prod _ hI]
  refine setIntegral_congr_fun measurable_square fun p hp => ?_
  have c1 := (continuousOn_ksDYB hu hp.1 hp.2 hs).intervalIntegrable_of_Icc zero_le_one
    (μ := volume)
  have c0 := (continuousOn_ksDYB hu hp.1 hp.2 le_rfl).intervalIntegrable_of_Icc zero_le_one
    (μ := volume)
  simp only
  rw [ksU_ksUPtB_two, ← mul_assoc, mul_inv_cancel₀ hp.1.1.ne', one_mul,
    ← intervalIntegral.integral_sub c1 c0, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-! ### The density -/

omit hs in
theorem massShare_eq : massShare u = 3 / 2 / u - restM s u := by
  have T : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < x ^ 2 + (1 - x) * u := fun x hx => by
    have := mul_pos (sub_pos.2 hx.2) hu
    positivity
  have hI : IntegrableOn (fun x => (1 + x) * (x ^ 2 / (u * denQ x (fun _ => 1) 0 u)))
      (Ioo 0 1) := by
    refine ((integrableOn_edge.integrable.const_mul 2).mul_const (u ^ (-1 - 1 / 2 : ℝ))).mono'
      (Measurable.aestronglyMeasurable (by unfold denQ; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := (nodeM hx).atom₄.bound 0 u le_rfl hu
    have hx1 := hx.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 + x), mul_assoc]
    have := hx.2
    gcongr
    linarith
  have hc : IntegrableOn (fun x : ℝ => 1 / u + x * (1 / u)) (Ioo 0 1) :=
    ((by fun_prop : Continuous fun x : ℝ => 1 / u + x * (1 / u)).continuousOn
      (s := Icc 0 1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h2 := integral_unit_affine (1 / u) (1 / u)
  rw [massShare, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    show 3 / 2 / u = 1 / u + 1 / u / 2 by ring, ← h2, restM, ← integral_sub hc hI]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h := (T x hx).ne'
  simp only [denQ, mul_one]
  field_simp
  ring

/-- **The density as an integral of its derivative.** -/
theorem unitDensity_eq : unitDensity s u = ∫ t in (0 : ℝ)..s, unitSlope t u := by
  obtain ⟨WA, TA⟩ : ∃ W, Tail W restA := ⟨_, tail_restA⟩
  obtain ⟨WB, TB⟩ : ∃ W, Tail W restB := ⟨_, tail_restB⟩
  have hsub : uIcc (0 : ℝ) s ⊆ Ici 0 := fun t ht => by
    rw [uIcc_of_le hs] at ht
    exact ht.1
  have slice : ∀ {W : ℝ} {f : ℝ → ℝ → ℝ}, Tail W f →
      IntervalIntegrable (fun t => f t u) volume 0 s := fun T =>
    ((T.slice hu).mono hsub).intervalIntegrable
  have cD := (continuousOn_slopeD.mono hsub).intervalIntegrable (μ := volume)
  have iA : IntervalIntegrable (fun t => ∫ p in square, (leadA p.1 p.2 t / u + remA p.1 p.2 t u))
      volume 0 s := by
    have c : ContinuousOn (fun t => ∫ p in square, leadA p.1 p.2 t) (Ici 0) := by
      refine continuousOn_slope (B := fun _ => 128) (integrable_const _) ?_ ?_
      · unfold leadA coefA coefA' loopA hump
        fun_prop
      · filter_upwards [ae_restrict_mem measurable_square] with p hp
        exact ⟨continuousOn_leadA hp.2, fun t ht => leadA_bound hp.1 hp.2 ht⟩
    refine (((c.mono hsub).intervalIntegrable.div_const u).add (slice TA)).congr fun t ht => ?_
    exact (inner_nestA (hsub (uIoc_subset_uIcc ht)) hu).symm
  have iB : IntervalIntegrable (fun t => ∫ p, fullB u p t ∂cube) volume 0 s := by
    have c : ContinuousOn (fun t => ∫ w in Ioo (0 : ℝ) 1, leadB w t) (Ici 0) := by
      refine continuousOn_slope (G := leadB) (B := fun _ => 16) (integrable_const _) ?_ ?_
      · unfold leadB loopA hump
        fun_prop
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        exact ⟨continuousOn_const.div (continuous_loopA w).continuousOn fun t ht =>
          (zero_lt_one.trans_le (loopA_ge hw ht)).ne', fun t ht => leadB_bound hw ht⟩
    refine (((c.mono hsub).intervalIntegrable.div_const u).add (slice TB)).congr fun t ht => ?_
    exact (inner_nestB (hsub (uIoc_subset_uIcc ht)) hu).symm
  rw [unitDensity, unitClasses, unitNestA_eq hs hu, unitNestB_eq hs hu, (slope_nestA hs hu).2,
    (slope_nestB hs hu).2, ksDm_eq hs, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (iA.const_mul 2) iB, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (((iA.const_mul 2).add iB).div_const 16)
      ((cD.const_mul _).div_const 2)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht0 := hsub ht
  rw [inner_nestA ht0 hu, inner_nestB ht0 hu, massShare_eq hu (s := t), unitSlope]
  linear_combination 1 / (16 * u) * lead_total ht0

end Class

end

end QED.FourLoop.DressedLoop.UnitBound

namespace QED.FourLoop.DressedLoop

open UnitBound

/-- **The estimates for the two-loop density of one flavour**, with the exponent `β = 1/2`. -/
theorem unitBound : UnitBoundStatement := by
  obtain ⟨W, T⟩ := exists_tail
  have hW : 0 ≤ W := by
    have := (abs_nonneg _).trans (T.bound 0 1 le_rfl one_pos)
    simpa using this
  refine ⟨4 * W, 1 / 2, by norm_num, by norm_num, unitSlope, fun s u => deriv (unitSlope s) u,
    T.cont, T.dcont, fun s u hs hu => ⟨?_, T.has hs hu, ?_, ?_⟩⟩
  · -- the slope extended to a continuous function of all `t`
    have c : Continuous fun t => unitSlope (max 0 t) u :=
      T.cont.comp_continuous (f := fun t => (max 0 t, u)) (by fun_prop)
        fun t => ⟨le_max_left _ _, hu⟩
    have h := (c.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt (s := Ici 0)
    simp only [max_eq_right hs] at h
    refine h.congr_of_mem (fun t ht => ?_) hs
    rw [unitDensity_eq ht hu]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ht] at hx
    simp only [max_eq_right hx.1]
  · have := Real.rpow_nonneg hu.le (-1 - 1 / 2 : ℝ)
    refine (T.bound s u hs hu).trans ?_
    gcongr
    linarith
  · have h := T.slope s u hs hu
    rw [show (-2 - 1 / 2 : ℝ) = -1 - 1 / 2 - 1 by norm_num, Real.rpow_sub hu, Real.rpow_one,
      ← mul_div_assoc, le_div_iff₀ hu, mul_comm]
    exact h

end QED.FourLoop.DressedLoop

end
