/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayRegion
public import QED.FourLoop.SetTwoB.TwinSpaceGroup
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integrability of the spectral density with two dressed photons

The dressed photon decays at least like the power `-3/4` of the square. With the bounds of the
spectral density this gives the absolute convergence of the integral over the quadrant, which is
the hypothesis of the formula for the coefficient of group II(b).
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainPilot.Same.Folded
open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QFT.Corner (J μ inside)
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section

variable {s t u : ℝ}

/-! ### Powers -/

/-- The power `-1/4`. -/
def quart (x : ℝ) : ℝ := x ^ (-(1 / 4) : ℝ)

theorem quart_pos (hs : 0 < s) : 0 < quart s := rpow_pos_of_pos hs _

theorem quart_anti (hs : 0 < s) (h : s ≤ t) : quart t ≤ quart s :=
  rpow_le_rpow_of_nonpos hs h (by norm_num)

theorem quart_one (h : 1 ≤ s) : quart s ≤ 1 := rpow_le_one_of_one_le_of_nonpos h (by norm_num)

theorem quart_pow (hs : 0 < s) (n : ℕ) : quart s ^ n = s ^ (-(1 / 4) * n : ℝ) := by
  rw [quart, ← rpow_natCast, ← rpow_mul hs.le]

theorem quart_four (hs : 0 < s) : quart s ^ 4 = 1 / s := by
  rw [quart_pow hs, show (-(1 / 4) * ((4 : ℕ) : ℝ) : ℝ) = -1 by norm_num, rpow_neg_one, one_div]

theorem quart_two (hs : 0 < s) : quart s ^ 2 = 1 / √s := by
  have h := quart_pos hs
  have h₁ := sqrt_pos.2 hs
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [← pow_mul, quart_four hs, div_pow, sq_sqrt hs.le, one_pow]

/-! ### Dominating functions -/

/-- The dominating function of one large square. -/
def domG : ℝ → ℝ := (Ioi 1).indicator fun x => quart x ^ 5
/-- The dominating function of a bounded square. -/
def domM : ℝ → ℝ := (Ioc 0 16).indicator fun x => 1 + quart x ^ 2
/-- The dominating function of the difference of two squares. -/
def domK : ℝ → ℝ := (Ioc 0 1).indicator (fun x => quart x ^ 2) + domG

theorem quart_small (a : ℝ) : IntegrableOn (fun x => quart x ^ 2) (Ioc 0 a) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (by norm_num : (-1 : ℝ) < -(1 / 2))).1
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
  simp only
  rw [quart_pow hx.1]
  norm_num

theorem domG_int : Integrable domG := by
  refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5 / 4) : ℝ) < -1) one_pos).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  have hx : (0 : ℝ) < x := one_pos.trans hx
  simp only
  rw [quart_pow hx]
  norm_num

theorem domM_int : Integrable domM := by
  refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
  exact (integrableOn_const (by simp)).add (quart_small 16)

theorem domK_int : Integrable domK :=
  ((integrable_indicator_iff measurableSet_Ioc).2 (quart_small 1)).add domG_int

theorem domG_nn (s : ℝ) : 0 ≤ domG s :=
  indicator_nonneg (fun _ hx => pow_nonneg (quart_pos (one_pos.trans hx)).le _) s

theorem domM_nn (s : ℝ) : 0 ≤ domM s :=
  indicator_nonneg (fun _ _ => by positivity) s

theorem domK_nn (s : ℝ) : 0 ≤ domK s :=
  add_nonneg (indicator_nonneg (fun _ _ => by positivity) s) (domG_nn s)

/-- The dominating function on `0 < s < t`. -/
def dom (z : ℝ × ℝ) : ℝ :=
  domM z.1 * domG z.2 + domG z.1 * domG z.2 + domG z.1 * domK (z.2 - z.1)

theorem dom_int : Integrable dom := by
  have h₁ := domM_int.mul_prod domG_int
  have h₂ := domG_int.mul_prod domG_int
  have h₃ := (domG_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) domK_int).swap
  rw [Measure.volume_eq_prod]
  exact (h₁.add h₂).add h₃

/-! ### The dressed photon -/

theorem dressRow_decay (hs : 0 < s) (hu : u ∈ J) : dressRow s u ≤ 1 / 3 * quart s ^ 3 := by
  have h₀ := hu.1
  have hq := quart_pos hs
  have h₂ : profile 1 u ≤ 1 / 3 := by
    have := (le_abs_self _).trans (Trim.profile_le hu)
    linarith
  have h₁ := profile_nn u
  have hs' : s = 1 / quart s ^ 4 := by rw [quart_four hs, one_div_one_div]
  have h₃ : 1 / u * (1 / (s + mass u)) ≤ quart s ^ 3 := by
    generalize quart s = q at *
    have key : q * u ^ 3 ≤ u ^ 4 + 4 * q ^ 4 := by
      rcases le_total u q with h | h
      · have : q * u ^ 3 ≤ q * q ^ 3 := by gcongr
        nlinarith [pow_pos hq 4, pow_pos h₀ 4]
      · have : q * u ^ 3 ≤ u * u ^ 3 := by gcongr
        nlinarith [pow_pos hq 4]
    have e : 1 / u * (1 / (s + mass u)) = q ^ 4 * u ^ 3 / (u ^ 4 + 4 * q ^ 4) := by
      rw [hs', mass]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    calc q ^ 4 * u ^ 3 = q ^ 3 * (q * u ^ 3) := by ring
      _ ≤ _ := by gcongr
  calc dressRow s u = profile 1 u * (1 / u * (1 / (s + mass u))) := by rw [dressRow]; ring
    _ ≤ 1 / 3 * quart s ^ 3 := by
      have hm := mass_pos hu
      gcongr

/-- **Decay of the dressed photon.** -/
theorem dressing_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, 0 < s →
    0 ≤ dressing s ∧ dressing s ≤ K ∧ dressing s ≤ K * quart s ^ 3 := by
  refine ⟨4 * μ.real univ, by positivity, fun s hs => ?_⟩
  have b (c : ℝ) (h : ∀ u ∈ J, dressRow s u ≤ c) : ∫ u, dressRow s u ∂μ ≤ μ.real univ * c := by
    have := integral_mono_ae (dressRow_int hs) (integrable_const c)
      (by filter_upwards [inside] with u hu using h u hu)
    rwa [integral_const, smul_eq_mul] at this
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hq := quart_pos hs
  rw [dressing_eq]
  refine ⟨mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_), ?_, ?_⟩
  · filter_upwards [inside] with u hu using (dressRow_bound hs hu).1
  · have := b _ fun u hu => (dressRow_bound hs hu).2
    nlinarith
  · have := b _ fun u hu => dressRow_decay hs hu
    nlinarith [mul_nonneg hm (pow_pos hq 3).le]

theorem dressing_meas : StronglyMeasurable dressing := by
  have h : Measurable fun p : ℝ × ℝ => dressRow p.1 p.2 := by
    unfold dressRow
    exact ((profile_meas.comp measurable_snd).div measurable_snd).mul
      (measurable_const.div (measurable_fst.add (mass_meas.comp measurable_snd)))
  exact (h.stronglyMeasurable.integral_prod_right').const_mul 4

/-! ### The spectral density -/

/-- The integrand. -/
def body (z : ℝ × ℝ) : ℝ := rho z.1 z.2 * (dressing z.1 * dressing z.2)

theorem gap_low (hs : 0 < s) : 1 / (s + 5) ^ 2 ≤ gap 4 5 s := by
  have e : gap 4 5 s = 1 / ((s + 4) * (s + 5)) := by
    rw [gap]
    field_simp
    ring
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem quadrant_meas : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

theorem rho_meas : AEStronglyMeasurable (fun z : ℝ × ℝ => rho z.1 z.2)
    (volume.restrict quadrant) := by
  have h := (box_spectral (a := 4) (b := 4) (x := 5) (y := 5) steps le_rfl (by norm_num) le_rfl
    (by norm_num)).1.aestronglyMeasurable
  have hg : Measurable fun z : ℝ × ℝ => (gap 4 5 z.1 * gap 4 5 z.2)⁻¹ := by
    unfold gap
    fun_prop
  refine (h.mul hg.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem quadrant_meas] with z hz
  have h₁ := gap_pos (a := 4) (x := 5) hz.1 (by norm_num) (by norm_num)
  have h₂ := gap_pos (a := 4) (x := 5) hz.2 (by norm_num) (by norm_num)
  simp only [Pi.mul_apply]
  rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

theorem body_meas : AEStronglyMeasurable body (volume.restrict quadrant) :=
  rho_meas.mul ((dressing_meas.comp_measurable measurable_fst).mul
    (dressing_meas.comp_measurable measurable_snd)).aestronglyMeasurable

/-- The bounded region. -/
def corner : Set (ℝ × ℝ) := Ioc 0 16 ×ˢ Ioc 0 4096

theorem corner_int : IntegrableOn body corner := by
  obtain ⟨K, hK, hd⟩ := dressing_decay
  have hc : corner ⊆ quadrant := prod_mono Ioc_subset_Ioi_self Ioc_subset_Ioi_self
  have h := (box_spectral (a := 4) (b := 4) (x := 5) (y := 5) steps le_rfl (by norm_num) le_rfl
    (by norm_num)).1.mono_set hc
  refine (h.norm.const_mul (K ^ 2 * (4101 ^ 2) ^ 2)).mono'
    (body_meas.mono_measure (Measure.restrict_mono hc le_rfl)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  have hs : 0 < z.1 := hz.1.1
  have ht : 0 < z.2 := hz.2.1
  obtain ⟨a₀, a₁, -⟩ := hd _ hs
  obtain ⟨b₀, b₁, -⟩ := hd _ ht
  have g {x : ℝ} (hx : 0 < x) (h : x ≤ 4096) : 1 ≤ 4101 ^ 2 * gap 4 5 x := by
    have h₁ := gap_low hx
    have h₂ : 1 / (4101 : ℝ) ^ 2 ≤ 1 / (x + 5) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
    calc (1 : ℝ) = 4101 ^ 2 * (1 / 4101 ^ 2) := by norm_num
      _ ≤ _ := by gcongr; exact h₂.trans h₁
  have g₁ := g hs (hz.1.2.trans (by norm_num))
  have g₂ := g ht hz.2.2
  rw [body, norm_mul, norm_mul (rho _ _) (gap _ _ _ * _), Real.norm_of_nonneg (mul_nonneg a₀ b₀),
    Real.norm_of_nonneg (mul_nonneg (gap_nn hs (by norm_num) (by norm_num))
      (gap_nn ht (by norm_num) (by norm_num)))]
  calc ‖rho z.1 z.2‖ * (dressing z.1 * dressing z.2) ≤ ‖rho z.1 z.2‖ * (K * K) * (1 * 1) := by
        rw [mul_one, mul_one]; gcongr
    _ ≤ ‖rho z.1 z.2‖ * (K * K) * ((4101 ^ 2 * gap 4 5 z.1) * (4101 ^ 2 * gap 4 5 z.2)) := by
        gcongr
    _ = _ := by ring

theorem phi_quart (hs : 0 < s) : phi s ≤ quart s ^ 2 := by
  have h : 2 * √s ≤ disc s := by
    rw [disc]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt hs.le]
    nlinarith
  have hr := sqrt_pos.2 hs
  rw [quart_two hs, phi, div_le_div_iff₀ (by linarith) hr]
  linarith

theorem edge_quart (hu : 0 < u) : edge u = quart u ^ (if u ≤ 1 then 2 else 4) := by
  unfold edge
  split_ifs
  · rw [quart_two hu]
  · rw [quart_four hu]

/-- **The bound outside the bounded region.** -/
theorem body_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, 0 < s → s < t → (s, t) ∉ corner →
    |body (s, t)| ≤ K * dom (s, t) := by
  obtain ⟨D, hD, hd⟩ := dressing_decay
  obtain ⟨K₁, h₁, b₁⟩ := rho_tail
  obtain ⟨K₂, h₂, b₂⟩ := rho_wide
  obtain ⟨K₃, h₃, b₃⟩ := rho_near
  refine ⟨(K₁ + K₂ + K₃) * D ^ 2, by positivity, fun s t hs hst hc => ?_⟩
  have ht := hs.trans hst
  obtain ⟨a₀, a₁, a₂⟩ := hd s hs
  obtain ⟨c₀, c₁, c₂⟩ := hd t ht
  have ps := quart_pos hs
  have pt := quart_pos ht
  have pp := quart_anti hs hst.le
  have m₁ := mul_nonneg (domM_nn s) (domG_nn t)
  have m₂ := mul_nonneg (domG_nn s) (domG_nn t)
  have m₃ := mul_nonneg (domG_nn s) (domK_nn (t - s))
  have e : |body (s, t)| = |rho s t| * (dressing s * dressing t) := by
    rw [body, abs_mul, abs_of_nonneg (mul_nonneg a₀ c₀)]
  rw [e]
  rcases le_or_gt s 16 with h | h
  · have ht' : 4096 < t := by
      by_contra h'
      exact hc ⟨⟨hs, h⟩, ht, not_lt.1 h'⟩
    have q₁ := quart_one (by linarith : 1 ≤ t)
    have eM : domM s = 1 + quart s ^ 2 := indicator_of_mem (show s ∈ Ioc 0 16 from ⟨hs, h⟩) _
    have eG : domG t = quart t ^ 5 := indicator_of_mem (show t ∈ Ioi 1 by simp; linarith) _
    calc |rho s t| * (dressing s * dressing t)
        ≤ K₁ * (1 + quart s ^ 2) / t * (D * (D * quart t ^ 3)) := by
          gcongr
          exact (b₁ s t hs (.inl ⟨h, ht'⟩)).trans (by gcongr; exact phi_quart hs)
      _ = K₁ * D ^ 2 * ((1 + quart s ^ 2) * (quart t ^ 5 * quart t ^ 2)) := by
          rw [div_eq_mul_one_div, ← quart_four ht]; ring
      _ ≤ K₁ * D ^ 2 * ((1 + quart s ^ 2) * (quart t ^ 5 * 1 ^ 2)) := by gcongr
      _ = K₁ * D ^ 2 * (domM s * domG t) := by rw [eM, eG]; ring
      _ ≤ (K₁ + K₂ + K₃) * D ^ 2 * dom (s, t) := by
          simp only [dom]
          gcongr
          · linarith
          · linarith
  · have q₁ := quart_one (by linarith : 1 ≤ t)
    have q₂ := quart_one (by linarith : 1 ≤ s)
    have eS : domG s = quart s ^ 5 := indicator_of_mem (show s ∈ Ioi 1 by simp; linarith) _
    have eG : domG t = quart t ^ 5 := indicator_of_mem (show t ∈ Ioi 1 by simp; linarith) _
    rcases le_or_gt (4 * s) t with h' | h'
    · calc |rho s t| * (dressing s * dressing t)
          ≤ K₂ / t * ((D * quart s ^ 3) * (D * quart t ^ 3)) := by
            gcongr
            exact b₂ s t h h'
        _ = K₂ * D ^ 2 * (quart s ^ 3 * (quart t ^ 5 * quart t ^ 2)) := by
            rw [div_eq_mul_one_div, ← quart_four ht]; ring
        _ ≤ K₂ * D ^ 2 * (quart s ^ 3 * (quart t ^ 5 * quart s ^ 2)) := by gcongr
        _ = K₂ * D ^ 2 * (domG s * domG t) := by rw [eS, eG]; ring
        _ ≤ (K₁ + K₂ + K₃) * D ^ 2 * dom (s, t) := by
            simp only [dom]
            gcongr
            · linarith
            · linarith
    · have hu : 0 < t - s := sub_pos.2 hst
      have pu := quart_pos hu
      have pq := quart_anti hu (by linarith : t - s ≤ t)
      have key : edge (t - s) * (quart s ^ 3 * quart t ^ 3) ≤ domG s * domK (t - s) := by
        rw [eS, edge_quart hu]
        split_ifs with h₁
        · have eK : domK (t - s) = quart (t - s) ^ 2 := by
            rw [domK, Pi.add_apply, indicator_of_mem (show t - s ∈ Ioc 0 1 from ⟨hu, h₁⟩), domG,
              indicator_of_notMem (by simpa using h₁), add_zero]
          rw [eK]
          calc quart (t - s) ^ 2 * (quart s ^ 3 * quart t ^ 3)
              ≤ quart (t - s) ^ 2 * (quart s ^ 3 * quart s ^ 3) := by gcongr
            _ = quart s ^ 5 * quart (t - s) ^ 2 * quart s := by ring
            _ ≤ quart s ^ 5 * quart (t - s) ^ 2 * 1 := by gcongr
            _ = _ := mul_one _
        · have eK : domK (t - s) = quart (t - s) ^ 5 := by
            rw [domK, Pi.add_apply, indicator_of_notMem (fun h => h₁ h.2), domG,
              indicator_of_mem (show t - s ∈ Ioi 1 from not_le.1 h₁), zero_add]
          rw [eK]
          calc quart (t - s) ^ 4 * (quart s ^ 3 * quart t ^ 3)
              = quart (t - s) ^ 4 * (quart s ^ 3 * (quart t ^ 2 * quart t)) := by ring
            _ ≤ quart (t - s) ^ 4 * (quart s ^ 3 * (quart s ^ 2 * quart (t - s))) := by gcongr
            _ = _ := by ring
      have he : 0 ≤ edge (t - s) := by rw [edge_quart hu]; positivity
      calc |rho s t| * (dressing s * dressing t)
          ≤ K₃ * edge (t - s) * ((D * quart s ^ 3) * (D * quart t ^ 3)) := by
            gcongr
            exact b₃ s t h hst h'.le
        _ = K₃ * D ^ 2 * (edge (t - s) * (quart s ^ 3 * quart t ^ 3)) := by ring
        _ ≤ K₃ * D ^ 2 * (domG s * domK (t - s)) := by gcongr
        _ ≤ (K₁ + K₂ + K₃) * D ^ 2 * dom (s, t) := by
            simp only [dom]
            gcongr
            · linarith
            · linarith

/-- **Absolute convergence** of the integral of the spectral density with two dressed photons. -/
theorem spectral_integrable :
    IntegrableOn (fun z : ℝ × ℝ => rho z.1 z.2 * (dressing z.1 * dressing z.2)) quadrant := by
  change IntegrableOn body quadrant
  obtain ⟨K, hK, hb⟩ := body_bound
  have hq := quadrant_meas
  let U : Set (ℝ × ℝ) := {z | z.1 < z.2}
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hC : MeasurableSet corner := measurableSet_Ioc.prod measurableSet_Ioc
  have h₁ : IntegrableOn body (quadrant ∩ U) := by
    have a : IntegrableOn body ((quadrant ∩ U) ∩ corner) := corner_int.mono_set inter_subset_right
    have b : IntegrableOn body ((quadrant ∩ U) \ corner) := by
      refine (dom_int.const_mul K).integrableOn.mono' (body_meas.mono_measure
        (Measure.restrict_mono (sdiff_subset.trans inter_subset_left) le_rfl)) ?_
      filter_upwards [ae_restrict_mem ((hq.inter hU).diff hC)] with z hz
      exact hb z.1 z.2 hz.1.1.1 hz.1.2 hz.2
    have := a.union b
    rwa [inter_union_sdiff] at this
  have hi : IntegrableOn (U.indicator body) quadrant := by
    rw [IntegrableOn, integrable_indicator_iff hU, IntegrableOn, Measure.restrict_restrict hU,
      inter_comm]
    exact h₁
  have hw := quadrant_swap_int hi
  have hd : ∀ᵐ z : ℝ × ℝ ∂volume.restrict quadrant, z.1 ≠ z.2 := by
    refine ae_restrict_of_ae ?_
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst
      measurable_snd).compl).mpr (.of_forall fun s => ?_)
    filter_upwards [Measure.ae_ne volume s] with t ht using fun h => ht h.symm
  refine (hi.add hw).congr ?_
  filter_upwards [hd, ae_restrict_mem hq] with z hz hm
  simp only [Pi.add_apply]
  rcases lt_or_gt_of_ne hz with h | h
  · rw [indicator_of_mem (show z ∈ U from h),
      indicator_of_notMem (show z.swap ∉ U from h.not_gt), add_zero]
  · rw [indicator_of_notMem (show z ∉ U from h.not_gt),
      indicator_of_mem (show z.swap ∈ U from h), zero_add, body, body, Prod.fst_swap,
      Prod.snd_swap, rho_comm hm.1 hm.2, mul_comm (dressing z.2)]

/-- **The coefficient of group II(b)** is one quarter of the absolutely convergent integral of the
spectral density with two dressed photons over `0 < s < t`. -/
theorem coefficient_exact :
    Coefficient ((∫ z in quadrant, rho z.1 z.2 * (dressing z.1 * dressing z.2)) / 8) ∧
      (∫ z in quadrant, rho z.1 z.2 * (dressing z.1 * dressing z.2)) / 8 = half dressing :=
  group_exact spectral_integrable

/-- **Decimals of the coefficient of group II(b)** from an enclosure of the integral over `s < t`
without cutoff. -/
theorem group_decimals_exact {c q ε δ : ℝ} (hc : |half dressing - c| ≤ ε) (hb : ε + |c - q| < δ)
    {A : ℝ} (hA : Coefficient A) : |A - q| < δ := by
  rw [FourLoop.coefficient_IIb_iff.mp hA]
  exact decimals_full steps spectral_integrable hc hb

end
end QED.ChainPilot.Twin.Space.Decay
end
