/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Nested.Statements

/-!
# A polarization on the photon of the one-loop vertex: the value

If an amplitude is the one-loop vertex with a vacuum polarization of order `e⁶` on its photon, and
this polarization has the spectral form, the limits and the bounds of
`QED.FourLoop.Nested.Statements`, then the amplitude has the vertex value
`∫₀¹ (1 - y) T(y² / (1 - y)) dy` (`vertexValue`), where `T` is the polarization without regulators
in units of `(α/π)³`. The regulators are removed in the order of `VertexValue`: `ε`, then the
momentum transfer, then the photon regulators at fixed fermion regulators, then the fermion
regulators.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical VertexValue)
open QED.ChainPilot.Dispersion (Current HasSpectrum MetricLimit)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainProof.HCValue (outerAt)
open QED.Chain.ChainB (photonVar_pos)
open QED.ChainProof.SetANestedAt (spVec dot_spVec)
open QED.FourLoop.DressedLoop (outer_le outer_int photon_mem photon_lim fermionRemoval
  continuousOn_photonVar)
open scoped Real

namespace QED.FourLoop.Nested

noncomputable section

variable {R S : Params → ℝ → ℝ} {T : ℝ → ℝ} {X : Params} {a b s C r : ℝ}

/-! ### The outer integral -/

/-- The value of the vertex at zero momentum transfer, at all regulators of `X`. -/
def valueAt (R : Params → ℝ → ℝ) (X : Params) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 1, (1 - y) * ((photonVar y * (1 / (photonVar y + X.mγ ^ 2 / X.m ^ 2) -
    1 / (photonVar y + X.Λ ^ 2 / X.m ^ 2))) ^ 2 * R X (photonVar y))

/-- `PhotonLimit` at one choice of the fermion regulators, with a nonnegative constant and
degree. -/
structure Fixed (R S : Params → ℝ → ℝ) (X : Params) (C r : ℝ) : Prop where
  nonneg : 0 ≤ C
  degree : 0 ≤ r ∧ r < 2
  cont : ∀ a b, 0 < a → a < X.m → X.m < b → ContinuousOn (R (withPhoton X a b)) (Ioi 0)
  bound : ∀ a b, 0 < a → a < X.m → X.m < b → ∀ s, 0 < s →
    |R (withPhoton X a b) s| ≤ C * (1 + s) ^ r
  limit : ∀ s, 0 < s → Tendsto (fun p : ℝ × ℝ => R (withPhoton X p.1 p.2) s) (𝓝[>] 0 ×ˢ atTop)
    (𝓝 (S X s))

theorem raise (hs : 0 < s) : C * (1 + s) ^ r ≤ |C| * (1 + s) ^ max r 0 :=
  mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
    (by positivity) (abs_nonneg _)

theorem PhotonLimit.fixed (h : PhotonLimit R S) (hX : Regulated X) : ∃ C r, Fixed R S X C r := by
  obtain ⟨C, r, hr, hb, hl⟩ := h X hX
  exact ⟨|C|, max r 0, abs_nonneg _, ⟨le_max_right _ _, max_lt hr two_pos⟩,
    fun a b h0 h1 h2 => (hb a b h0 h1 h2).1,
    fun a b h0 h1 h2 s hs => ((hb a b h0 h1 h2).2 s hs).trans (raise hs), hl⟩

theorem small_large {m : ℝ} (hm : 0 < m) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 < m ∧ m < p.2 := by
  have h1 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < m := by
    filter_upwards [Ioo_mem_nhdsGT hm] with a h using h
  filter_upwards [h1.prod_mk (eventually_gt_atTop m)] with p hp using ⟨hp.1.1, hp.1.2, hp.2⟩

/-- The squared photon regulators in units of the electron mass. -/
theorem ratios (hm : 0 < X.m) : Tendsto (fun p : ℝ × ℝ => (p.1 ^ 2 / X.m ^ 2, p.2 ^ 2 / X.m ^ 2))
    (𝓝[>] 0 ×ˢ atTop) (𝓝[>] 0 ×ˢ atTop) := by
  have h1 : Tendsto (fun a : ℝ => a ^ 2 / X.m ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous fun a : ℝ => a ^ 2 / X.m ^ 2 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      exact div_pos (pow_pos ha 2) (pow_pos hm 2)
  exact h1.prodMap ((tendsto_pow_atTop two_ne_zero).atTop_div_const (pow_pos hm 2))

theorem Fixed.outer_meas (h : Fixed R S X C r) (hm : 0 < X.m) (h0 : 0 < a) (h1 : a < X.m)
    (h2 : X.m < b) : AEStronglyMeasurable (fun y => (1 - y) *
      ((photonVar y *
        (1 / (photonVar y + a ^ 2 / X.m ^ 2) - 1 / (photonVar y + b ^ 2 / X.m ^ 2))) ^ 2 *
          R (withPhoton X a b) (photonVar y))) (volume.restrict (Ioo 0 1)) := by
  have hp : ContinuousOn (fun y => R (withPhoton X a b) (photonVar y)) (Ioo 0 1) :=
    (h.cont a b h0 h1 h2).comp continuousOn_photonVar fun y hy => photonVar_pos hy
  have hq (c : ℝ) (hc : 0 < c) :
      ContinuousOn (fun y => 1 / (photonVar y + c ^ 2 / X.m ^ 2)) (Ioo 0 1) :=
    continuousOn_const.div (continuousOn_photonVar.add continuousOn_const) fun y hy =>
      (add_pos (photonVar_pos hy) (by positivity)).ne'
  exact ((continuousOn_const.sub continuousOn_id).mul
    (((continuousOn_photonVar.mul ((hq a h0).sub (hq b (hm.trans h2)))).pow 2).mul
      hp)).aestronglyMeasurable measurableSet_Ioo

theorem Fixed.integrand_lim (h : Fixed R S X C r) (hm : 0 < X.m) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ × ℝ => (1 - y) * ((photonVar y * (1 / (photonVar y + p.1 ^ 2 / X.m ^ 2) -
      1 / (photonVar y + p.2 ^ 2 / X.m ^ 2))) ^ 2 * R (withPhoton X p.1 p.2) (photonVar y)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 ((1 - y) * S X (photonVar y))) := by
  have hx := photonVar_pos hy
  simpa only [one_mul, Function.comp_def] using
    (((photon_lim hx).comp (ratios hm)).mul (h.limit _ hx)).const_mul (1 - y)

/-- **Removal of the photon regulators** at fixed fermion regulators. -/
theorem Fixed.valueAt_lim (h : Fixed R S X C r) (hm : 0 < X.m) :
    Tendsto (fun p : ℝ × ℝ => valueAt R (withPhoton X p.1 p.2)) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (value (S X))) := by
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
    (fun y => C * (1 - y) ^ (1 - r)) ?_ ?_ (outer_int h.degree.2 _) ?_
  · filter_upwards [small_large hm] with p hp
    exact h.outer_meas hm hp.1 hp.2.1 hp.2.2
  · filter_upwards [small_large hm] with p hp
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    have hx := photonVar_pos hy
    refine outer_le hy h.degree.1 h.nonneg ?_
    have hp0 := hp.1
    have hpm : p.1 ^ 2 / X.m ^ 2 ≤ p.2 ^ 2 / X.m ^ 2 := by
      have := hp.2.1.trans hp.2.2
      gcongr
    obtain ⟨h0, h1⟩ := photon_mem hx (show 0 < p.1 ^ 2 / X.m ^ 2 by positivity) hpm
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)).trans
      (h.bound _ _ hp.1 hp.2.1 hp.2.2 _ hx)
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => h.integrand_lim hm hy

theorem Fixed.decoupled_meas (h : Fixed R S X C r) (hm : 0 < X.m) :
    AEStronglyMeasurable (fun y => (1 - y) * S X (photonVar y)) (volume.restrict (Ioo 0 1)) := by
  obtain ⟨p, hp⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually (small_large hm))
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy =>
      (h.integrand_lim hm hy).comp (hp.comp (tendsto_add_atTop_nat N)))
  obtain ⟨h0, h1, h2⟩ := hN (n + N) (Nat.le_add_left _ _)
  exact h.outer_meas hm h0 h1 h2

/-- **Removal of the fermion regulators.** -/
theorem value_lim (hR : PhotonLimit R S) (hS : FermionLimit S T) :
    Tendsto (fun X => value (S X)) fermionRemoval (𝓝 (value T)) := by
  obtain ⟨⟨C, r, hr, hb⟩, hl⟩ := hS
  have hreg : ∀ᶠ X in fermionRemoval, Regulated X := mem_inf_of_right (mem_principal_self _)
  have : fermionRemoval.IsCountablyGenerated := by unfold fermionRemoval; infer_instance
  refine tendsto_integral_filter_of_dominated_convergence (l := fermionRemoval)
    (fun y => |C| * (1 - y) ^ (1 - max r 0)) ?_ ?_ (outer_int (max_lt hr two_pos) _) ?_
  · filter_upwards [hreg] with X hX
    obtain ⟨B, r, h⟩ := hR.fixed hX
    exact h.decoupled_meas hX.hm
  · filter_upwards [hb] with X hX
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    have hx := photonVar_pos hy
    exact outer_le hy (le_max_right _ _) (abs_nonneg _) ((hX _ hx).trans (raise hx))
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy =>
      (hl _ (photonVar_pos hy)).const_mul _

/-! ### The photon function and the momentum transfer -/

/-- **The photon function**: the photon with one insertion of the polarization `R`. -/
def photonFunction (R : Params → ℝ → ℝ) (X : Params) (K : ℝ) : ℝ :=
  if 0 < K then X.e ^ 6 / (64 * π ^ 6) * R X (K / X.m ^ 2) * K * photonD X.mγ X.Λ K ^ 2 else 0

theorem photonFunction_of_pos {K : ℝ} (hK : 0 < K) : photonFunction R X K =
    X.e ^ 6 / (64 * π ^ 6) * R X (K / X.m ^ 2) * K * photonD X.mγ X.Λ K ^ 2 := ite_eq_left hK

/-- What `Fixed` gives at the photon regulators of `X` itself. -/
structure Good (R : Params → ℝ → ℝ) (X : Params) (C r : ℝ) : Prop where
  nonneg : 0 ≤ C
  degree : r < 2
  cont : ContinuousOn (R X) (Ioi 0)
  bound : ∀ s, 0 < s → |R X s| ≤ C * (1 + s) ^ r

theorem Good.photon_cont (h : Good R X C r) (hX : Physical X) :
    ContinuousOn (photonFunction R X) (Ioi 0) := by
  have hp : ContinuousOn (fun K => R X (K / X.m ^ 2)) (Ioi 0) :=
    h.cont.comp (continuousOn_id.div_const _) fun K hK => div_pos hK (pow_pos hX.hm 2)
  exact (((continuousOn_const.mul hp).mul continuousOn_id).mul
    ((QED.ChainProof.SetANestedAt.continuousOn_photonD hX.hγ hX.hL).pow 2)).congr
      fun K hK => photonFunction_of_pos hK

theorem photon_meas (h : ContinuousOn (photonFunction R X) (Ioi 0)) :
    Measurable (photonFunction R X) := by
  have := h.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Ioi
  convert this using 1
  funext K
  by_cases hK : 0 < K
  · rw [piecewise_eq_of_mem _ _ _ (mem_Ioi.mpr hK)]
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using hK), photonFunction, ite_eq_right hK]

/-- Two powers of `K` are controlled by the regulated photon. -/
theorem weight_le (hX : Physical X) {K : ℝ} (hK : 0 < K) :
    (1 + K / X.m ^ 2) ^ 2 * (K * photonD X.mγ X.Λ K ^ 2) ≤
      1 / X.mγ ^ 2 + 2 / X.m ^ 2 + X.Λ ^ 2 / X.m ^ 4 := by
  have hm := hX.hm
  have hg := hX.hγ
  have hL := hX.hΛ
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

theorem Good.photon_bound (h : Good R X C r) (hX : Physical X) :
    ∃ M, ∀ K, 0 ≤ K → |photonFunction R X K| ≤ M := by
  have hm := hX.hm
  have hg := hX.hγ
  have hL := hX.hΛ
  have hC := h.nonneg
  refine ⟨X.e ^ 6 / (64 * π ^ 6) * (C * (1 / X.mγ ^ 2 + 2 / X.m ^ 2 + X.Λ ^ 2 / X.m ^ 4)),
    fun K hK => ?_⟩
  rcases hK.eq_or_lt with rfl | hK
  · rw [photonFunction, ite_eq_right (lt_irrefl _), abs_zero]
    positivity
  have hx : 0 < K / X.m ^ 2 := by positivity
  have hr : (1 + K / X.m ^ 2) ^ r ≤ (1 + K / X.m ^ 2) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + K / X.m ^ 2 by linarith)
      h.degree.le).trans_eq (Real.rpow_two _)
  rw [photonFunction_of_pos hK]
  have hw := weight_le hX hK
  have hp := h.bound _ hx
  set q := R X (K / X.m ^ 2)
  set d := photonD X.mγ X.Λ K
  have he : 0 ≤ X.e ^ 6 / (64 * π ^ 6) := by positivity
  rw [show X.e ^ 6 / (64 * π ^ 6) * q * K * d ^ 2 = X.e ^ 6 / (64 * π ^ 6) * (q * (K * d ^ 2)) by
    ring, abs_mul, abs_of_nonneg he, abs_mul, abs_of_nonneg (show 0 ≤ K * d ^ 2 by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ he
  calc |q| * (K * d ^ 2) ≤ C * (1 + K / X.m ^ 2) ^ 2 * (K * d ^ 2) := by
        gcongr
        exact hp.trans (mul_le_mul_of_nonneg_left hr hC)
    _ = C * ((1 + K / X.m ^ 2) ^ 2 * (K * d ^ 2)) := by ring
    _ ≤ _ := by gcongr

/-- The Pauli form factor of the nested vertex at momentum transfer `Q`, times `256 π⁸ / e⁸`. -/
def scaled (R : Params → ℝ → ℝ) (X : Params) (Q : ℝ) : ℝ :=
  256 * π ^ 8 / X.e ^ 8 * (X.e ^ 2 * outerAt X.m Q (photonFunction R X))

theorem scaled_zero (hX : Physical X) : scaled R X 0 = valueAt R X := by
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

theorem Good.transfer (h : Good R X C r) (hX : Physical X) :
    Tendsto (scaled R X) (𝓝[>] 0) (𝓝 (scaled R X 0)) := by
  obtain ⟨M, hM⟩ := h.photon_bound hX
  have hc := h.photon_cont hX
  exact ((QED.ChainProof.HCValue.tendsto_outerAt hX.hm (photon_meas hc) hc hM).const_mul
    _).const_mul _

/-! ### The vertex -/

theorem metric_limit {Pol : Params → Ct → Current} (hN : EuclideanLimit Pol R) {D : Ct}
    (hX : Physical X) (hd : lower X D) :
    MetricLimit (ChainPilot.Dispersion.dressed X (Pol X D)) (photonFunction R X) := by
  intro t ht
  have hk : Minkowski.dot (spVec t) (spVec t) = t := dot_spVec ht.le
  have hp := ChainPilot.KS.prop_lim X (hk.symm ▸ ht) 2 2
  have hl := (hp.mul (hN X D hX hd t ht)).mul hp
  have off (ε : ℝ) (i : Fin 4) (hi : i ≠ 2) : ChainPilot.Spectral.prop X ε (spVec t) 2 i = 0 := by
    have : Minkowski.metric 2 i = 0 := by fin_cases i <;> simp_all [Minkowski.metric]
    simp [ChainPilot.Spectral.prop, OneLoop.photonPropagator, this]
  have e (ε : ℝ) : ChainPilot.Dispersion.dressed X (Pol X D) ε (spVec t) 2 2 =
      ChainPilot.Spectral.prop X ε (spVec t) 2 2 * Pol X D ε (spVec t) 2 2 *
        ChainPilot.Spectral.prop X ε (spVec t) 2 2 := by
    unfold ChainPilot.Dispersion.dressed ChainPilot.Spectral.sandwich
    rw [Finset.sum_eq_single 2 (fun i _ hi => by simp [off ε i hi]) (by simp),
      Finset.sum_eq_single 2 (fun i _ hi => by simp [off ε i hi]) (by simp)]
  simp only [e]
  convert hl using 2
  have hc : ChainPilot.Spectral.prop X 0 (spVec t) 2 2 = (photonD X.mγ X.Λ t : ℂ) := by
    simp [ChainPilot.Spectral.prop, OneLoop.photonPropagator, photonD, one_div, hk,
      Minkowski.metric]
  rw [photonFunction_of_pos ht, hc]
  push_cast
  ring

/-- **The value of the nested vertex.** Let `Y` be the one-loop vertex with the polarization `Pol`
on its photon. If `Pol` has the spectral form for `0 < ε ≤ 1`, tends to `R` as `ε → 0+` at spacelike
momentum, and if `R` tends to `S` without photon regulators and `S` to `T` without fermion
regulators, with the bounds of `PhotonLimit` and `FermionLimit`, then `Y` has the vertex value
`∫₀¹ (1 - y) T(y² / (1 - y)) dy`. -/
theorem vertexValue {Y : Amplitude} {Pol : Params → Ct → Current} (h₁ : IsNestedVertex Y Pol)
    (h₂ : SpectralForm Pol) (h₃ : EuclideanLimit Pol R) (hR : PhotonLimit R S)
    (hS : FermionLimit S T) {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue Y P (value T) := by
  intro η hη
  have hlim := (value_lim hR hS).eventually (Metric.ball_mem_nhds _ (half_pos hη))
  rw [fermionRemoval, eventually_inf_principal, eventually_comap] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
  refine ⟨N * P.m, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hN₁ hN₂ hc hc' => ?_⟩
  set Z : Params := { P with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := 1, Λ := 1 }
  have hZ : Regulated Z := ⟨he, hm, one_pos, one_pos, hM₁, hM₂, hc, hc'⟩
  have hv := hN _ (le_min ((le_div_iff₀ hm).mpr hN₁.le) ((le_div_iff₀ hm).mpr hN₂.le)) Z rfl hZ
  obtain ⟨C, r, hC⟩ := hR.fixed hZ
  obtain ⟨δ, hδ, L, hL⟩ := QED.ChainProof.SetCRegDisp.exists_of_eventually_regRange
    ((hC.valueAt_lim hm).eventually (Metric.ball_mem_nhds _ (half_pos hη)))
  refine ⟨min P.m δ, lt_min hm hδ, max P.m L, fun mγ Λ hγ hΛ hγ' hΛ' => ?_⟩
  set X : Params := { P with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
  have hγm : mγ < P.m := hγ'.trans_le (min_le_left _ _)
  have hmΛ : P.m < Λ := (le_max_left _ _).trans_lt hΛ'
  have hX : Physical X :=
    ⟨⟨he, hm, hγ, hΛ, hM₁, hM₂, hc, hc'⟩, hγm.trans hmΛ, by change mγ < 2 * P.m; linarith⟩
  have hG : Good R X C r := ⟨hC.nonneg, hC.degree.2, hC.cont mγ Λ hγ hγm hmΛ,
    hC.bound mγ Λ hγ hγm hmΛ⟩
  have hw : dist (valueAt R X) (value (S Z)) < η / 2 :=
    hL mγ Λ hγ (hγ'.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hΛ')
  have hz : |scaled R X 0 - value T| < η := by
    rw [scaled_zero hX, ← Real.dist_eq]
    exact (dist_triangle _ (value (S Z)) _).trans_lt ((add_lt_add hw hv).trans_eq (add_halves η))
  obtain ⟨Q, hQ, hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hG.transfer hX).eventually ((continuous_abs.comp
      (continuous_id.sub continuous_const)).tendsto _ |>.eventually (gt_mem_nhds hz)))
  refine ⟨hX.toRegulated.lower_exists, fun D hd => ⟨Q, hQ, ?_⟩⟩
  rintro p' p ⟨g1, g2, g3, g4, g5, g6⟩
  have hpq : ChainProof.IsPairQ X.m p' p := ⟨g1, g2, g3, g4, g5⟩
  obtain ⟨hV, hF⟩ := ((h₂ X D hX hd).representation le_rfl).form hX.pos he le_rfl
    (metric_limit h₃ hX hd) hpq
  have hcongr (V) : Approaches (Y X D p' p) V ↔ Approaches (ChainPilot.Dispersion.vertex X
      (ChainPilot.Dispersion.dressed X (Pol X D)) p' p) V := by
    refine forall_congr' fun μ => forall_congr' fun i => forall_congr' fun j =>
      tendsto_congr' ((h₁ X D hX hd p' p hpq).mono fun ε h =>
        congrFun (congrFun (congrFun h μ) i) j)
  refine ⟨hV.imp fun V h => (hcongr V).mpr h, fun V hVV => ?_⟩
  obtain ⟨hE, hF⟩ := hF V ((hcongr V).mp hVV)
  refine ⟨hE.exists, fun F hFF => ?_⟩
  have hval : observable X F = (scaled R X (Minkowski.dot (p' - p) (p' - p)) : ℂ) := by
    rw [observable, hF F hFF, scaled]
    push_cast
    exact mul_div_right_comm _ _ _
  dsimp only
  rw [hval, ← Complex.ofReal_sub, Complex.norm_real]
  exact hq ⟨g5, g6⟩

end

end QED.FourLoop.Nested

end
