/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces

/-!
# Group I(c): the value from the interface statements

The six statements `NestedVertexStatement` (N1), `SpectrumStatement` (N2),
`PolarizationValueStatement` (N3), `SlopeStatement` (D), `PairingStatement` (P) and
`DecouplingStatement` (H) of `QED.FourLoop.SetOneC.Interfaces` together imply that `dressedVertex`
has the vertex value `coefficientIc` (`vertexValue_of_interfaces`), hence the group statement
(`isOrderNinePhotonShareLimit_Ic_of_interfaces`). All six are proved, and
`QED.FourLoop.SetOneC.GroupTheorem` applies this file to their proofs. The proof removes the
regulators in the order of `VertexValue`: `ε`, then the momentum transfer, then the photon
regulators at fixed fermion regulators, then the fermion regulators.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine QED.ChainProof.SetAKS
open QED.ChainPilot.KS (Physical VertexValue)
open QED.ChainPilot.Dispersion (Current HasSpectrum MetricLimit)
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density weight_int)
open QED.ChainPilot.Same.Folded (profile mass supported mass_pos)
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.TwoLoop.VPHalfAtAssembly (vpT)
open QED.ChainProof.HCValue (outerAt)
open QED.Chain.ChainB (photonVar_pos)
open scoped Real

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {X : Params} {f : ℝ → ℝ} {a b s : ℝ}

/-! ### The pairing -/

/-- The squared mass at a point of the triangle. -/
def blend (x y z : ℝ) (l : Fin 2 → ℝ) : ℝ :=
  x * simplexPoint l 0 + y * simplexPoint l 1 + z * simplexPoint l 2

theorem blend_ge {x y z c : ℝ} (hx : c ≤ x) (hy : c ≤ y) (hz : c ≤ z) {l : Fin 2 → ℝ}
    (hl : l ∈ simplexSet 2) : c ≤ blend x y z l := by
  obtain ⟨h0, h1⟩ := QED.Integration.Feynman.simplexPoint_mem_stdSimplex hl
  rw [Fin.sum_univ_three] at h1
  have e : c = c * simplexPoint l 0 + c * simplexPoint l 1 + c * simplexPoint l 2 := by
    rw [← mul_add, ← mul_add, h1, mul_one]
  rw [e, blend]
  gcongr <;> exact h0 _

theorem continuous_point (i : Fin 3) : Continuous fun l : Fin 2 → ℝ => simplexPoint l i :=
  QED.TwoLoop.VPHalfAtLimit.continuous_simplexPoint_apply i

theorem measurable_simplex : MeasurableSet (simplexSet 2) :=
  (QED.Integration.Feynman.isCompact_simplexSet 2).measurableSet

theorem aemeasurable_knots (hf : ContinuousOn f (Ioi 0)) {x y : ℝ → ℝ} (hx : Measurable x)
    (hy : Measurable y) (h0 : ∀ T, 0 < T → 0 < x T ∧ 0 < y T) :
    AEStronglyMeasurable (fun v => knots f (x (mass v)) (y (mass v)) (mass v)) QFT.Corner.μ := by
  let g := (Ioi (0 : ℝ)).indicator f
  have hg : Measurable g := by
    have := (hf.measurable_piecewise continuousOn_const measurableSet_Ioi (g := fun _ => (0 : ℝ)))
    convert this using 1
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [g, hu]
  have hm : Measurable mass := by unfold mass; fun_prop
  have hb : Measurable fun p : ℝ × (Fin 2 → ℝ) =>
      g (blend (x (mass p.1)) (y (mass p.1)) (mass p.1) p.2) := by
    refine hg.comp ?_
    have h (i : Fin 3) : Measurable fun p : ℝ × (Fin 2 → ℝ) => simplexPoint p.2 i :=
      (continuous_point i).measurable.comp measurable_snd
    unfold blend
    exact (((hx.comp (hm.comp measurable_fst)).mul (h 0)).add
      ((hy.comp (hm.comp measurable_fst)).mul (h 1))).add ((hm.comp measurable_fst).mul (h 2))
  refine (hb.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (simplexSet 2))).aestronglyMeasurable.congr ?_
  filter_upwards [QFT.Corner.inside] with v hv
  have hT := mass_pos hv
  refine setIntegral_congr_fun measurable_simplex fun l hl => ?_
  have hp := h0 _ hT
  have : 0 < blend (x (mass v)) (y (mass v)) (mass v) l :=
    lt_of_lt_of_le (lt_min (lt_min hp.1 hp.2) hT)
      (blend_ge ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) hl)
  exact indicator_of_mem (show blend _ _ _ _ ∈ Ioi (0 : ℝ) from this) f

theorem aemeasurable_pairing (hf : ContinuousOn f (Ioi 0)) (ha : 0 < a) (hb : 0 < b) :
    AEStronglyMeasurable (fun v => innerPairing f a b (mass v)) QFT.Corner.μ := by
  have hc (c : ℝ) : Measurable fun _ : ℝ => c := measurable_const
  exact ((((aemeasurable_knots hf (hc b) (hc b) fun _ _ => ⟨hb, hb⟩).const_mul (b ^ 2)).sub
    ((aemeasurable_knots hf (hc a) (hc b) fun _ _ => ⟨ha, hb⟩).const_mul (2 * a * b))).add
    ((aemeasurable_knots hf (hc a) (hc a) fun _ _ => ⟨ha, ha⟩).const_mul (a ^ 2))).neg

/-- The pairing depends continuously on a parameter of the density. -/
theorem continuousOn_knots {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Ioi 0))
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ContinuousOn (fun s => knots (g s) x y z) (Ici 0) := by
  have hbl : Continuous (blend x y z) := by
    unfold blend
    exact ((continuous_const.mul (continuous_point 0)).add
      (continuous_const.mul (continuous_point 1))).add (continuous_const.mul (continuous_point 2))
  obtain ⟨c, hc, hcx, hcy, hcz⟩ : ∃ c, 0 < c ∧ c ≤ x ∧ c ≤ y ∧ c ≤ z :=
    ⟨min (min x y) z, lt_min (lt_min hx hy) hz, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have h : Continuous (Function.uncurry fun s l => g (max 0 s) (max c (blend x y z l))) := by
    refine hg.comp_continuous (f := fun p : ℝ × (Fin 2 → ℝ) =>
      (max 0 p.1, max c (blend x y z p.2))) ?_ fun p => ⟨le_max_left _ _, lt_max_of_lt_left hc⟩
    exact (continuous_const.max continuous_fst).prodMk
      (continuous_const.max (hbl.comp continuous_snd))
  have hi := continuous_parametric_integral_of_continuous (μ := volume) h
    (QED.Integration.Feynman.isCompact_simplexSet 2)
  refine hi.continuousOn.congr fun s (hs : 0 ≤ s) =>
    setIntegral_congr_fun measurable_simplex fun l hl => ?_
  change g s (blend x y z l) = g (max 0 s) (max c (blend x y z l))
  rw [max_eq_right (blend_ge hcx hcy hcz hl), max_eq_right hs]

theorem continuousOn_pairing {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Ioi 0)) (ha : 0 < a) (hb : 0 < b) {T : ℝ}
    (hT : 0 < T) : ContinuousOn (fun s => innerPairing (g s) a b T) (Ici 0) :=
  (((continuousOn_const.mul (continuousOn_knots hg hb hb hT)).sub
    (continuousOn_const.mul (continuousOn_knots hg ha hb hT))).add
    (continuousOn_const.mul (continuousOn_knots hg ha ha hT))).neg

theorem small_large : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2 := by
  have h1 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with
      a h h' using ⟨h, h'⟩
  filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with p hp using ⟨hp.1.1, hp.1.2, hp.2⟩

/-! ### The dressed polarization at fixed fermion regulators -/

/-- The two-loop density does not depend on the photon regulators. -/
theorem twoLoopDensity_photon (X : Params) (a b : ℝ) :
    twoLoopDensity { X with mγ := a, Λ := b } = twoLoopDensity X := rfl

theorem density_photon (X : Params) (a b : ℝ) :
    density { X with mγ := a, Λ := b } = density X := rfl

attribute [local irreducible] twoLoopDensity

/-- What `SlopeStatement` and `PairingStatement` give at fixed fermion regulators. The squared
photon regulators are `a ≤ 1 ≤ b`, in units of the electron mass. -/
structure Fixed (X : Params) (B r : ℝ) : Prop where
  nonneg : 0 ≤ B
  degree : 0 ≤ r ∧ r < 2
  slope : ContinuousOn (Function.uncurry (densitySlope X)) (Ici 0 ×ˢ Ioi 0)
  bound : ∀ s a b T, 0 ≤ s → 0 < a → a ≤ 1 → 1 ≤ b → 4 ≤ T →
    |innerPairing (densitySlope X s) a b T| ≤ B * (1 + s) ^ r
  limit : ∀ s T, 0 ≤ s → 4 ≤ T → Tendsto
    (fun p : ℝ × ℝ => innerPairing (densitySlope X s) p.1 p.2 T) (𝓝[>] 0 ×ˢ atTop)
    (𝓝 (∫ u in Ioi T, twoLoopDensity X s u))

theorem exists_fixed (hD : SlopeStatement) (hP : PairingStatement) (hX : Regulated X) :
    ∃ B r, Fixed X B r := by
  obtain ⟨hc, hF, K, r, β, hK, hr, hβ, hβ1, hb⟩ := hD X hX
  obtain ⟨C, hC, h⟩ := hP β hβ hβ1
  have key (s : ℝ) (hs : 0 ≤ s) := h (twoLoopDensity X s) (densitySlope X s) (K * (1 + s) ^ r)
    (by positivity) (fun u hu => ((hF s hs).1 u hu).hasDerivAt) (hF s hs).2
    (hc.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hs, hu⟩)
    (fun u hu => hb s u hs hu)
  refine ⟨C * K, max r 0, by positivity, ⟨le_max_right _ _, max_lt hr two_pos⟩, hc,
    fun s a b T hs ha ha1 hb1 hT => ?_, fun s T hs hT => (key s hs T hT).2⟩
  refine ((key s hs T hT).1 a b ha ha1 hb1).trans ?_
  have h1 : T ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h2 : (1 + s) ^ r ≤ (1 + s) ^ max r 0 :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  calc C * (K * (1 + s) ^ r) * T ^ (-β) ≤ C * (K * (1 + s) ^ max r 0) * 1 := by gcongr
    _ = _ := by ring

/-- The dressed polarization at squared photon regulators `a`, `b`. -/
def polAt (X : Params) (a b s : ℝ) : ℝ :=
  ∫ v, density X v * innerPairing (densitySlope X s) a b (mass v) ∂QFT.Corner.μ

/-- The total variation of the bubble weight. -/
def total (X : Params) : ℝ := ∫ v, |density X v| ∂QFT.Corner.μ

variable {B r : ℝ}

theorem Fixed.slopeAt (h : Fixed X B r) (hs : 0 ≤ s) :
    ContinuousOn (densitySlope X s) (Ioi 0) :=
  h.slope.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨hs, hu⟩

theorem Fixed.pointwise (h : Fixed X B r) (hs : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    ∀ᵐ v ∂QFT.Corner.μ, ‖density X v * innerPairing (densitySlope X s) a b (mass v)‖ ≤
      |density X v| * (B * (1 + s) ^ r) := by
  filter_upwards [QFT.Corner.inside] with v hv
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.bound s a b _ hs ha ha1 hb (supported hv)) (abs_nonneg _)

theorem Fixed.meas (h : Fixed X B r) (hX : Regulated X) (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b) :
    AEStronglyMeasurable (fun v => density X v * innerPairing (densitySlope X s) a b (mass v))
      QFT.Corner.μ :=
  (weight_int hX).aestronglyMeasurable.mul (aemeasurable_pairing (h.slopeAt hs) ha hb)

theorem Fixed.polAt_le (h : Fixed X B r) (hX : Regulated X) (hs : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) : |polAt X a b s| ≤ total X * B * (1 + s) ^ r := by
  have hi := (weight_int hX).abs.mul_const (B * (1 + s) ^ r)
  refine (norm_integral_le_of_norm_le hi (h.pointwise hs ha ha1 hb)).trans_eq ?_
  rw [integral_mul_const, total, mul_assoc]

theorem Fixed.polAt_cont (h : Fixed X B r) (hX : Regulated X) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) : ContinuousOn (polAt X a b) (Ici 0) := by
  have hb0 := one_pos.trans_le hb
  intro s₀ hs₀
  have hs₀' : (0 : ℝ) ≤ s₀ := hs₀
  refine continuousWithinAt_of_dominated
    (bound := fun v => |density X v| * (B * (1 + (s₀ + 1)) ^ r)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact h.meas hX hs ha hb0
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one s₀))] with s (hs : 0 ≤ s) hs1
    filter_upwards [h.pointwise hs ha ha1 hb] with v hv
    have hs1 : s ≤ s₀ + 1 := le_of_lt hs1
    have := h.nonneg
    have := h.degree.1
    refine hv.trans ?_
    gcongr
  · exact (weight_int hX).abs.mul_const _
  · filter_upwards [QFT.Corner.inside] with v hv
    exact continuousWithinAt_const.mul
      (continuousOn_pairing h.slope ha hb0 (mass_pos hv) s₀ hs₀)

theorem Fixed.polAt_lim (h : Fixed X B r) (hX : Regulated X) (hs : 0 ≤ s) :
    Tendsto (fun p : ℝ × ℝ => polAt X p.1 p.2 s) (𝓝[>] 0 ×ˢ atTop) (𝓝 (decoupledPol X s)) := by
  have hev := small_large
  refine tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
    (fun v => |density X v| * (B * (1 + s) ^ r)) ?_ ?_ ((weight_int hX).abs.mul_const _) ?_
  · filter_upwards [hev] with p hp
    exact h.meas hX hs hp.1 (one_pos.trans_le hp.2.2)
  · filter_upwards [hev] with p hp
    exact h.pointwise hs hp.1 hp.2.1 hp.2.2
  · filter_upwards [QFT.Corner.inside] with v hv
    exact (h.limit s _ hs (supported hv)).const_mul _

/-! ### The outer integral -/

/-- The variable of the outer integral covers the momenta: `1 + y² / (1 - y) ≤ 1 / (1 - y)`. -/
theorem one_add_le {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 1 + photonVar y ≤ (1 - y)⁻¹ := by
  have h : 0 < 1 - y := sub_pos.mpr hy.2
  rw [photonVar, ← sub_nonneg, show (1 - y)⁻¹ - (1 + y ^ 2 / (1 - y)) = y by field_simp; ring]
  exact hy.1.le

theorem outer_le {y r F C : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : |F| ≤ C * (1 + photonVar y) ^ r) : ‖(1 - y) * F‖ ≤ C * (1 - y) ^ (1 - r) := by
  have h0 : 0 < 1 - y := sub_pos.mpr hy.2
  have hp := (photonVar_pos hy).le
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos h0, Real.norm_eq_abs]
  calc (1 - y) * |F| ≤ (1 - y) * (C * ((1 - y)⁻¹) ^ r) := by
        gcongr
        exact h.trans (by gcongr; exact one_add_le hy)
    _ = C * (1 - y) ^ (1 - r) := by
        rw [Real.inv_rpow h0.le, Real.rpow_sub h0, Real.rpow_one]
        ring

theorem outer_int {r : ℝ} (hr : r < 2) (C : ℝ) :
    IntegrableOn (fun y : ℝ => C * (1 - y) ^ (1 - r)) (Ioo 0 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (show -1 < 1 - r by linarith)).comp_sub_left 1
  simp only [sub_zero, sub_self] at h
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h.symm).const_mul C

/-- The value of the vertex at zero momentum transfer, at squared photon regulators `a`, `b`. -/
def valueAt (X : Params) (a b : ℝ) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 1, (1 - y) *
    ((photonVar y * (1 / (photonVar y + a) - 1 / (photonVar y + b))) ^ 2 *
      polAt X a b (photonVar y))

/-- The value without photon regulators. -/
def valueDecoupled (X : Params) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 1, (1 - y) * decoupledPol X (photonVar y)

theorem photon_mem {x : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ x * (1 / (x + a) - 1 / (x + b)) ∧ x * (1 / (x + a) - 1 / (x + b)) ≤ 1 := by
  have h1 : 1 / (x + b) ≤ 1 / (x + a) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 0 ≤ 1 / (x + b) := by have := ha.trans_le hab; positivity
  have h3 : x * (1 / (x + a)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  exact ⟨mul_nonneg hx.le (by linarith), by nlinarith⟩

theorem photon_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ × ℝ => (x * (1 / (x + p.1) - 1 / (x + p.2))) ^ 2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 1) := by
  have h1 : Tendsto (fun a : ℝ => 1 / (x + a)) (𝓝[>] 0) (𝓝 (1 / (x + 0))) := by
    have : ContinuousAt (fun a : ℝ => 1 / (x + a)) 0 :=
      continuousAt_const.div (by fun_prop) (by simpa using hx.ne')
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun b : ℝ => 1 / (x + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h := (((h1.comp tendsto_fst).sub (h2.comp tendsto_snd)).const_mul x).pow 2
  have e : (x * (1 / (x + 0) - 0)) ^ 2 = 1 := by field_simp; ring
  rw [e] at h
  exact h

theorem continuousOn_photonVar : ContinuousOn photonVar (Ioo 0 1) := by
  unfold photonVar
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => (sub_pos.mpr hy.2).ne'

theorem Fixed.outer_meas (h : Fixed X B r) (hX : Regulated X) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) : AEStronglyMeasurable (fun y => (1 - y) *
      ((photonVar y * (1 / (photonVar y + a) - 1 / (photonVar y + b))) ^ 2 *
        polAt X a b (photonVar y))) (volume.restrict (Ioo 0 1)) := by
  have hb0 := one_pos.trans_le hb
  have hp : ContinuousOn (fun y => polAt X a b (photonVar y)) (Ioo 0 1) :=
    (h.polAt_cont hX ha ha1 hb).comp continuousOn_photonVar fun y hy => (photonVar_pos hy).le
  have hq (c : ℝ) (hc : 0 < c) : ContinuousOn (fun y => 1 / (photonVar y + c)) (Ioo 0 1) :=
    continuousOn_const.div (continuousOn_photonVar.add continuousOn_const) fun y hy =>
      (add_pos (photonVar_pos hy) hc).ne'
  exact ((continuousOn_const.sub continuousOn_id).mul
    (((continuousOn_photonVar.mul ((hq a ha).sub (hq b hb0))).pow 2).mul hp)).aestronglyMeasurable
      measurableSet_Ioo

theorem total_nonneg (X : Params) : 0 ≤ total X := integral_nonneg fun _ => abs_nonneg _

/-- **Removal of the photon regulators** at fixed fermion regulators. -/
theorem Fixed.valueAt_lim (h : Fixed X B r) (hX : Regulated X) :
    Tendsto (fun p : ℝ × ℝ => valueAt X p.1 p.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (valueDecoupled X)) := by
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
    (fun y => total X * B * (1 - y) ^ (1 - r)) ?_ ?_ (outer_int h.degree.2 _) ?_
  · filter_upwards [small_large] with p hp
    exact h.outer_meas hX hp.1 hp.2.1 hp.2.2
  · filter_upwards [small_large] with p hp
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    have hx := photonVar_pos hy
    refine outer_le hy h.degree.1 (mul_nonneg (total_nonneg X) h.nonneg) ?_
    obtain ⟨h0, h1⟩ := photon_mem hx hp.1 (hp.2.1.trans hp.2.2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)).trans
      (h.polAt_le hX hx.le hp.1 hp.2.1 hp.2.2)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    have hx := photonVar_pos hy
    simpa only [one_mul] using ((photon_lim hx).mul (h.polAt_lim hX hx.le)).const_mul (1 - y)

theorem Fixed.decoupled_meas (h : Fixed X B r) (hX : Regulated X) :
    AEStronglyMeasurable (fun y => (1 - y) * decoupledPol X (photonVar y))
      (volume.restrict (Ioo 0 1)) := by
  have hev := small_large
  obtain ⟨p, hp⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually hev)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n y => (1 - y) *
      ((photonVar y * (1 / (photonVar y + (p (n + N)).1) - 1 / (photonVar y + (p (n + N)).2))) ^ 2 *
        polAt X (p (n + N)).1 (p (n + N)).2 (photonVar y))) (fun n => ?_) ?_
  · obtain ⟨h0, h1, h2⟩ := hN (n + N) (Nat.le_add_left _ _)
    exact h.outer_meas hX h0 h1 h2
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    have hx := photonVar_pos hy
    have := ((photon_lim hx).mul (h.polAt_lim hX hx.le)).const_mul (1 - y)
    rw [one_mul] at this
    exact this.comp (hp.comp (tendsto_add_atTop_nat N))

/-- **Removal of the fermion regulators.** -/
theorem valueDecoupled_lim (hD : SlopeStatement) (hP : PairingStatement)
    (hH : DecouplingStatement) :
    Tendsto valueDecoupled fermionRemoval (𝓝 coefficientIc) := by
  obtain ⟨⟨C, r, hr, hb⟩, hl⟩ := hH
  have hreg : ∀ᶠ X in fermionRemoval, Regulated X := mem_inf_of_right (mem_principal_self _)
  have : fermionRemoval.IsCountablyGenerated := by unfold fermionRemoval; infer_instance
  refine tendsto_integral_filter_of_dominated_convergence (l := fermionRemoval)
    (fun y => |C| * (1 - y) ^ (1 - max r 0)) ?_ ?_ (outer_int (max_lt hr two_pos) _) ?_
  · filter_upwards [hreg] with X hX
    obtain ⟨B, r, h⟩ := exists_fixed hD hP hX
    exact h.decoupled_meas hX
  · filter_upwards [hb] with X hX
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    have hx := (photonVar_pos hy).le
    refine outer_le hy (le_max_right _ _) (abs_nonneg _) ((hX _ hx).trans ?_)
    refine mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (le_max_left _ _)) (by positivity) (abs_nonneg _)
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy =>
      (hl _ (photonVar_pos hy).le).const_mul _

/-! ### The photon function and the momentum transfer -/

/-- The photon regulators of `X` in the range used here. -/
structure Small (X : Params) : Prop where
  low : X.mγ ≤ X.m
  high : X.m ≤ X.Λ

theorem Small.ratios (h : Small X) (hX : Physical X) :
    0 < X.mγ ^ 2 / X.m ^ 2 ∧ X.mγ ^ 2 / X.m ^ 2 ≤ 1 ∧ 1 ≤ X.Λ ^ 2 / X.m ^ 2 := by
  have h1 := hX.hm
  have h2 := hX.hγ
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ h2.le h.low 2
  · rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ h1.le h.high 2

theorem photonFunction_of_pos {K : ℝ} (hK : 0 < K) : photonFunction X K =
    X.e ^ 6 / (64 * π ^ 6) * polAt X (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2) (K / X.m ^ 2) * K *
      photonD X.mγ X.Λ K ^ 2 := by
  rw [photonFunction, ite_eq_left hK]
  rfl

theorem Fixed.photon_cont (h : Fixed X B r) (hX : Physical X) (hs : Small X) :
    ContinuousOn (photonFunction X) (Ioi 0) := by
  obtain ⟨h0, h1, h2⟩ := hs.ratios hX
  have hm := hX.hm
  have hp : ContinuousOn (fun K => polAt X (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2) (K / X.m ^ 2))
      (Ioi 0) :=
    (h.polAt_cont hX.toRegulated h0 h1 h2).comp (continuousOn_id.div_const _) fun K hK =>
      (div_pos hK (pow_pos hm 2)).le
  exact (((continuousOn_const.mul hp).mul continuousOn_id).mul
    ((QED.ChainProof.SetANestedAt.continuousOn_photonD hX.hγ hX.hL).pow 2)).congr
      fun K hK => photonFunction_of_pos hK

theorem photon_meas (h : ContinuousOn (photonFunction X) (Ioi 0)) :
    Measurable (photonFunction X) := by
  have := h.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Ioi
  convert this using 1
  funext K
  by_cases hK : 0 < K
  · rw [piecewise_eq_of_mem _ _ _ (mem_Ioi.mpr hK)]
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using hK), photonFunction, ite_eq_right hK]

theorem Fixed.photon_bound (h : Fixed X B r) (hX : Physical X) (hs : Small X) :
    ∃ C, ∀ K, 0 ≤ K → |photonFunction X K| ≤ C := by
  obtain ⟨h0, h1, h2⟩ := hs.ratios hX
  have hm := hX.hm
  have hg := hX.hγ
  have hL := hX.hΛ
  set M := total X * B
  have hM : 0 ≤ M := mul_nonneg (total_nonneg X) h.nonneg
  refine ⟨X.e ^ 6 / (64 * π ^ 6) * (M * (1 / X.mγ ^ 2 + 2 / X.m ^ 2 + X.Λ ^ 2 / X.m ^ 4)),
    fun K hK => ?_⟩
  rcases hK.eq_or_lt with rfl | hK
  · rw [photonFunction, ite_eq_right (lt_irrefl _), abs_zero]
    positivity
  have hx : 0 ≤ K / X.m ^ 2 := by positivity
  have hp := h.polAt_le hX.toRegulated hx h0 h1 h2
  have hr : (1 + K / X.m ^ 2) ^ r ≤ (1 + K / X.m ^ 2) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + K / X.m ^ 2 by linarith)
      h.degree.2.le).trans_eq (Real.rpow_two _)
  obtain ⟨hd, hd1⟩ := QED.Chain.ChainB.photonD_bounds hg hX.hL.le hK.le
  have hD0 : 0 ≤ photonD X.mγ X.Λ K := nonneg_of_mul_nonneg_right hd hK
  have hD1 : photonD X.mγ X.Λ K ≤ 1 / X.mγ ^ 2 := by
    have e1 : 1 / (K + X.mγ ^ 2) ≤ 1 / X.mγ ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have e2 : 0 ≤ 1 / (K + X.Λ ^ 2) := by positivity
    unfold photonD
    linarith
  have hD2 : K ^ 2 * photonD X.mγ X.Λ K ≤ X.Λ ^ 2 := by
    have e : K ^ 2 * photonD X.mγ X.Λ K =
        (X.Λ ^ 2 - X.mγ ^ 2) * (K / (K + X.mγ ^ 2) * (K / (K + X.Λ ^ 2))) := by
      unfold photonD; field_simp; ring
    have f1 : K / (K + X.mγ ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have f2 : K / (K + X.Λ ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have f3 : K / (K + X.mγ ^ 2) * (K / (K + X.Λ ^ 2)) ≤ 1 :=
      (mul_le_mul f1 f2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have f4 : 0 ≤ X.Λ ^ 2 - X.mγ ^ 2 := by nlinarith [hX.hL]
    rw [e]
    nlinarith [mul_le_of_le_one_right f4 f3, sq_nonneg X.mγ]
  have hKD : (1 + K / X.m ^ 2) ^ 2 * (K * photonD X.mγ X.Λ K ^ 2) ≤
      1 / X.mγ ^ 2 + 2 / X.m ^ 2 + X.Λ ^ 2 / X.m ^ 4 := by
    set d := photonD X.mγ X.Λ K
    have e : (1 + K / X.m ^ 2) ^ 2 * (K * d ^ 2) =
        d * (K * d) + 2 / X.m ^ 2 * ((K * d) * (K * d)) +
          1 / X.m ^ 4 * ((K ^ 2 * d) * (K * d)) := by field_simp; ring
    have g1 : d * (K * d) ≤ 1 / X.mγ ^ 2 * 1 := by gcongr
    have g2 : (K * d) * (K * d) ≤ 1 := (mul_le_mul hd1 hd1 hd zero_le_one).trans_eq (one_mul 1)
    have g3 : (K ^ 2 * d) * (K * d) ≤ X.Λ ^ 2 * 1 := by gcongr
    have g4 : 2 / X.m ^ 2 * ((K * d) * (K * d)) ≤ 2 / X.m ^ 2 * 1 := by gcongr
    have g5 : 1 / X.m ^ 4 * ((K ^ 2 * d) * (K * d)) ≤ 1 / X.m ^ 4 * (X.Λ ^ 2 * 1) := by gcongr
    rw [e]
    refine (add_le_add (add_le_add g1 g4) g5).trans_eq (by ring)
  rw [photonFunction_of_pos hK]
  set q := polAt X (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2) (K / X.m ^ 2)
  set d := photonD X.mγ X.Λ K
  have he : 0 ≤ X.e ^ 6 / (64 * π ^ 6) := by positivity
  rw [show X.e ^ 6 / (64 * π ^ 6) * q * K * d ^ 2 = X.e ^ 6 / (64 * π ^ 6) * (q * (K * d ^ 2)) by
    ring, abs_mul, abs_of_nonneg he, abs_mul, abs_of_nonneg (show 0 ≤ K * d ^ 2 by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ he
  calc |q| * (K * d ^ 2) ≤ M * (1 + K / X.m ^ 2) ^ 2 * (K * d ^ 2) := by
        gcongr
        exact hp.trans (mul_le_mul_of_nonneg_left hr hM)
    _ = M * ((1 + K / X.m ^ 2) ^ 2 * (K * d ^ 2)) := by ring
    _ ≤ _ := by gcongr

/-- The factor between the Pauli form factor and the coefficient of `(α/π)⁴`. -/
def scaled (X : Params) (Q : ℝ) : ℝ :=
  256 * π ^ 8 / X.e ^ 8 * (X.e ^ 2 * outerAt X.m Q (photonFunction X))

theorem scaled_zero (hX : Physical X) :
    scaled X 0 = valueAt X (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2) := by
  have he := hX.he
  have hm := hX.hm
  have hg := hX.hγ
  have hL := hX.hΛ
  have hπ := Real.pi_ne_zero
  rw [scaled, QED.ChainProof.HCValue.outerAt_zero, valueAt,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp only [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hx := photonVar_pos hy
  have h1 : (1 - y) ≠ 0 := (sub_pos.mpr hy.2).ne'
  have e1 : X.m ^ 2 * photonVar y / X.m ^ 2 = photonVar y := by field_simp
  have e2 : photonD X.mγ X.Λ (X.m ^ 2 * photonVar y) = 1 / X.m ^ 2 *
      (1 / (photonVar y + X.mγ ^ 2 / X.m ^ 2) - 1 / (photonVar y + X.Λ ^ 2 / X.m ^ 2)) := by
    unfold photonD
    field_simp
  have e3 : y ^ 2 = (1 - y) * photonVar y := by unfold photonVar; field_simp
  rw [photonFunction_of_pos (mul_pos (pow_pos hm 2) hx), e1, e2, e3]
  field_simp
  ring

theorem Fixed.transfer (h : Fixed X B r) (hX : Physical X) (hs : Small X) :
    Tendsto (scaled X) (𝓝[>] 0) (𝓝 (scaled X 0)) := by
  obtain ⟨C, hC⟩ := h.photon_bound hX hs
  have hc := h.photon_cont hX hs
  exact ((QED.ChainProof.HCValue.tendsto_outerAt hX.hm (photon_meas hc) hc hC).const_mul
    _).const_mul _

/-! ### The vertex -/

theorem metric_limit (hN : PolarizationValueStatement) {D : Ct} (hX : Physical X)
    (hd : lower X D) : MetricLimit
      (ChainPilot.Dispersion.dressed X (dressedPolarization X D)) (photonFunction X) := by
  intro t ht
  have hk : Minkowski.dot (ChainProof.SetANestedAt.spVec t) (ChainProof.SetANestedAt.spVec t) = t :=
    ChainProof.SetANestedAt.dot_spVec ht.le
  set k := ChainProof.SetANestedAt.spVec t
  have hk0 : 0 < Minkowski.dot k k := hk.symm ▸ ht
  have hp := ChainPilot.KS.prop_lim X hk0
  have hv := hN X D hX hd k hk0
  have hl : Tendsto (fun ε => ChainPilot.Dispersion.dressed X (dressedPolarization X D) ε k 2 2)
      (𝓝[>] 0) (𝓝 _) :=
    tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      ((hp 2 i).mul (hv i j)).mul (hp 2 j)
  convert hl using 2
  have ht' := QED.TwoLoop.VPHalfAtAssembly.sandwich_vpT X.mγ X.Λ 0
    ((X.e ^ 6 / (64 * π ^ 6) * regulatedPol X (Minkowski.dot k k / X.m ^ 2) : ℝ) : ℂ) 0 k 2 2
  simp only [QED.ChainProof.SetECtLine.photonPropagator_neg'] at ht'
  refine Eq.trans ?_ ht'.symm
  rw [photonFunction, ite_eq_left ht, hk]
  have hc : TwoLoop.Insertion.photonScalar X.mγ X.Λ 0 k = (photonD X.mγ X.Λ t : ℂ) := by
    simp [TwoLoop.Insertion.photonScalar, photonD, one_div, hk]
  rw [hc]
  simp [k, ChainProof.SetANestedAt.spVec, TwoLoop.VPUnitNested.gPhoton, Minkowski.metric,
    Minkowski.lower]
  ring

/-- **The value of group I(c) from the interface statements.** -/
theorem vertexValue_of_interfaces (h1 : NestedVertexStatement) (h2 : SpectrumStatement)
    (h3 : PolarizationValueStatement) (hD : SlopeStatement) (hP : PairingStatement)
    (hH : DecouplingStatement) {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue dressedVertex P coefficientIc := by
  intro η hη
  have hlim := (valueDecoupled_lim hD hP hH).eventually (Metric.ball_mem_nhds _ (half_pos hη))
  rw [fermionRemoval, eventually_inf_principal, eventually_comap] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
  refine ⟨N * P.m, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hN₁ hN₂ hc hc' => ?_⟩
  set Y : Params := { P with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := 1, Λ := 1 }
  have hY : Regulated Y := ⟨he, hm, one_pos, one_pos, hM₁, hM₂, hc, hc'⟩
  have hv := hN _ (le_min ((le_div_iff₀ hm).mpr hN₁.le) ((le_div_iff₀ hm).mpr hN₂.le)) Y rfl hY
  obtain ⟨B, r, hB⟩ := exists_fixed hD hP hY
  obtain ⟨δ, hδ, L, hL⟩ := QED.ChainProof.SetCRegDisp.exists_of_eventually_regRange
    ((hB.valueAt_lim hY).eventually (Metric.ball_mem_nhds _ (half_pos hη)))
  refine ⟨min P.m (P.m * min 1 δ), lt_min hm (mul_pos hm (lt_min one_pos hδ)),
    P.m * max 1 L, fun mγ Λ hγ hΛ hγ' hΛ' => ?_⟩
  set X : Params := { P with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
  have hγm : mγ < P.m := hγ'.trans_le (min_le_left _ _)
  have hmΛ : P.m < Λ := (le_mul_of_one_le_right hm.le (le_max_left _ _)).trans_lt hΛ'
  have hX : Physical X :=
    ⟨⟨he, hm, hγ, hΛ, hM₁, hM₂, hc, hc'⟩, hγm.trans hmΛ, by change mγ < 2 * P.m; linarith⟩
  have hs : Small X := ⟨hγm.le, hmΛ.le⟩
  have hT : twoLoopDensity X = twoLoopDensity Y := twoLoopDensity_photon Y mγ Λ
  have hS : densitySlope X = densitySlope Y := by funext s; rw [densitySlope, hT, densitySlope]
  have hBX : Fixed X B r := by
    refine ⟨hB.nonneg, hB.degree, ?_, ?_, ?_⟩
    · rw [hS]; exact hB.slope
    · rw [hS]; exact hB.bound
    · rw [hS, hT]; exact hB.limit
  have hVY (a b : ℝ) : valueAt X a b = valueAt Y a b := by
    unfold valueAt polAt
    rw [hS]
    rfl
  have ha : mγ ^ 2 / P.m ^ 2 < δ := by
    have h : mγ / P.m < min 1 δ := by
      rw [div_lt_iff₀ hm, mul_comm]; exact hγ'.trans_le (min_le_right _ _)
    have h0 : 0 < mγ / P.m := div_pos hγ hm
    rw [← div_pow]
    nlinarith [lt_min_iff.mp h]
  have hb : L < Λ ^ 2 / P.m ^ 2 := by
    have h : max 1 L < Λ / P.m := by rw [lt_div_iff₀ hm, mul_comm]; exact hΛ'
    rw [← div_pow]
    nlinarith [max_lt_iff.mp h]
  have hw : ‖valueAt X (mγ ^ 2 / P.m ^ 2) (Λ ^ 2 / P.m ^ 2) - valueDecoupled Y‖ < η / 2 := by
    rw [← dist_eq_norm, hVY]
    exact hL _ _ (by positivity) ha hb
  have hz : |scaled X 0 - coefficientIc| < η := by
    rw [scaled_zero hX]
    rw [Real.dist_eq] at hv
    exact (abs_sub_le _ (valueDecoupled Y) _).trans_lt ((add_lt_add hw hv).trans_eq (add_halves η))
  obtain ⟨Q, hQ, hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hBX.transfer hX hs).eventually ((continuous_abs.comp
      (continuous_id.sub continuous_const)).tendsto _ |>.eventually (gt_mem_nhds hz)))
  refine ⟨hX.toRegulated.lower_exists, fun D hd => ⟨Q, hQ, ?_⟩⟩
  rintro p' p ⟨g1, g2, g3, g4, g5, g6⟩
  have hpq : ChainProof.IsPairQ X.m p' p := ⟨g1, g2, g3, g4, g5⟩
  have hrep := (h2 X D hX hd).representation le_rfl
  obtain ⟨hV, hF⟩ := hrep.form hX.pos he le_rfl (metric_limit h3 hX hd) hpq
  have hcongr (V) : Approaches (dressedVertex X D p' p) V ↔
      Approaches (ChainPilot.Dispersion.vertex X
        (ChainPilot.Dispersion.dressed X (dressedPolarization X D)) p' p) V := by
    refine forall_congr' fun μ => forall_congr' fun i => forall_congr' fun j =>
      tendsto_congr' ((h1 X D hX hd p' p hpq).mono fun ε h =>
        congrFun (congrFun (congrFun h μ) i) j)
  refine ⟨hV.imp fun V h => (hcongr V).mpr h, fun V hVV => ?_⟩
  obtain ⟨hE, hF⟩ := hF V ((hcongr V).mp hVV)
  refine ⟨hE.exists, fun F hFF => ?_⟩
  have hval : observable X F = (scaled X (Minkowski.dot (p' - p) (p' - p)) : ℂ) := by
    rw [observable, hF F hFF, scaled]
    push_cast
    exact mul_div_right_comm _ _ _
  dsimp only
  rw [hval, ← Complex.ofReal_sub, Complex.norm_real]
  exact hq ⟨g5, g6⟩

/-- **The group statement for I(c) from the interface statements.** -/
theorem isOrderNinePhotonShareLimit_Ic_of_interfaces (h1 : NestedVertexStatement)
    (h2 : SpectrumStatement) (h3 : PolarizationValueStatement) (hD : SlopeStatement)
    (hP : PairingStatement) (hH : DecouplingStatement) :
    IsOrderNinePhotonShareLimit (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D σ => IsDressedVPShareOnShell P (electronFlavors P) D σ) coefficientIc :=
  isOrderNinePhotonShareLimit_Ic_of_value fun _ he hm =>
    vertexValue_of_interfaces h1 h2 h3 hD hP hH he hm

end

end QED.FourLoop.DressedLoop

end
