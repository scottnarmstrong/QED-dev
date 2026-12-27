/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Copies

/-!
# Group I(c): the contribution of the Pauli-Villars copies to the two-loop density

`FlavourStatement` (F) and `UnitBoundStatement` (G) bound the difference between `twoLoopDensity`
and `unitDensity` by `C s n ^ (β - 1) u ^ (-1 - β)`, where `n` is the smaller of the two squared
masses of the copies (`density_remainder`). There are two contributions: the density of one flavour
rescaled to a heavy mass (`heavy`), and the electron mass counterterm, which the copies share
(`massMismatch`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {X : Params} {q : ℝ → ℝ → ℝ} {C β s u p r n : ℝ}

/-! ### The density of one flavour -/

/-- What `UnitBoundStatement` gives for the density `q s u` of one flavour. -/
structure TameDensity (q : ℝ → ℝ → ℝ) (C β : ℝ) : Prop where
  nonneg : 0 ≤ C
  pos : 0 < β
  lt_one : β < 1
  zero : ∀ u, q 0 u = 0
  momentum : ∀ s t u, 0 ≤ s → s ≤ t → 0 < u → |q t u - q s u| ≤ C * (t - s) * u ^ (-1 - β)
  photon : ∀ s u w, 0 ≤ s → 0 < u → u ≤ w → |q s w - q s u| ≤ C * s * (w - u) * u ^ (-2 - β)

theorem unitDensity_at_zero (u : ℝ) : unitDensity 0 u = 0 := by
  simp [unitDensity, unitClasses, unitNestA, unitNestB, ksDm_zero]

theorem exists_tameDensity (h : UnitBoundStatement) : ∃ C β, TameDensity unitDensity C β := by
  obtain ⟨C, β, hβ, hβ1, g, h, -, -, H⟩ := h
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (H 0 1 le_rfl one_pos).2.2.1
    simpa using this
  refine ⟨C, β, hC, hβ, hβ1, unitDensity_at_zero, fun s t u hs hst hu => ?_,
    fun s u w hs hu huw => ?_⟩
  · have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => unitDensity s u) (f' := fun s => g s u) (C := C * u ^ (-1 - β))
      (fun x hx => (H x u hx hu).1) (fun x hx => (H x u hx hu).2.2.1) hs (hs.trans hst)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at this
    exact this.trans_eq (by ring)
  · have hw := hu.trans_le huw
    have hg (x : ℝ) (hx : 0 ≤ x) : |g x w - g x u| ≤ C * u ^ (-2 - β) * (w - u) := by
      have := (convex_Icc u w).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g x) (f' := h x) (C := C * u ^ (-2 - β))
        (fun t ht => (H x t hx (hu.trans_le ht.1)).2.1.hasDerivWithinAt)
        (fun t ht => (H x t hx (hu.trans_le ht.1)).2.2.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hu ht.1 (by linarith)) hC))
        (left_mem_Icc.mpr huw) (right_mem_Icc.mpr huw)
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huw)] at this
    have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => unitDensity s w - unitDensity s u) (f' := fun s => g s w - g s u)
      (C := C * u ^ (-2 - β) * (w - u))
      (fun x hx => (H x w hx hw).1.sub (H x u hx hu).1) (fun x hx => hg x hx)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs)
    simp only [unitDensity_at_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs] at this
    exact this.trans_eq (by ring)

theorem TameDensity.le (h : TameDensity q C β) (hs : 0 ≤ s) (hu : 0 < u) :
    |q s u| ≤ C * s * u ^ (-1 - β) := by
  simpa [h.zero] using h.momentum 0 s u le_rfl hs hu

theorem TameDensity.continuousOn (h : TameDensity q C β) (hs : 0 ≤ s) :
    ContinuousOn (q s) (Ioi 0) := by
  intro u (hu : 0 < u)
  have hL : 0 ≤ C * s * (u / 2) ^ (-2 - β) := by have := h.nonneg; positivity
  have key {a b : ℝ} (ha : u / 2 < a) (hab : a ≤ b) :
      |q s b - q s a| ≤ C * s * (u / 2) ^ (-2 - β) * (b - a) := by
    have ha0 : 0 < a := (half_pos hu).trans ha
    refine (h.photon s a b hs ha0 hab).trans ?_
    have h1 : a ^ (-2 - β) ≤ (u / 2) ^ (-2 - β) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hu) ha.le (by linarith [h.pos])
    have h2 : 0 ≤ C * s * (b - a) := mul_nonneg (mul_nonneg h.nonneg hs) (sub_nonneg.mpr hab)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hl : LipschitzOnWith (Real.toNNReal (C * s * (u / 2) ^ (-2 - β))) (q s) (Ioi (u / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]
    rcases le_total a b with hab | hab
    · rw [abs_sub_comm (q s a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact key ha hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact key hb hab
  exact (hl.continuousOn.continuousAt (Ioi_mem_nhds (half_lt_self hu))).continuousWithinAt

/-! ### Rescaling to a heavy mass -/

/-- The factor `p ^ (β - 1)` is decreasing. -/
theorem ratio_le (hβ1 : β ≤ 1) (hn : 0 < n) (hp : n ≤ p) : p ^ β / p ≤ n ^ β / n := by
  have h {c : ℝ} (hc : 0 < c) : c ^ β / c = c ^ (β - 1) := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  rw [h hn, h (hn.trans_le hp)]
  exact Real.rpow_le_rpow_of_nonpos hn hp (by linarith)

/-- The density of a flavour of squared mass `p`. -/
def heavy (q : ℝ → ℝ → ℝ) (s u p : ℝ) : ℝ := q (s / p) (u / p) / p

theorem scaled_one (hu : 0 < u) (hp : 0 < p) :
    (u / p) ^ (-1 - β) = u ^ (-1 - β) * (p * p ^ β) := by
  rw [Real.div_rpow hu.le hp.le, show -1 - β = -(1 + β) by ring, Real.rpow_neg hp.le,
    div_inv_eq_mul, Real.rpow_add hp, Real.rpow_one]

theorem scaled_two (hu : 0 < u) (hp : 0 < p) :
    (u / p) ^ (-2 - β) = u ^ (-1 - β) / u * (p ^ 2 * p ^ β) := by
  have h : (u / p) ^ (-2 - β) = (u / p) ^ (-1 - β) / (u / p) := by
    rw [show -2 - β = -1 - β - 1 by ring, Real.rpow_sub (div_pos hu hp), Real.rpow_one]
  rw [h, scaled_one hu hp]
  field_simp

theorem TameDensity.heavy_le (h : TameDensity q C β) (hs : 0 ≤ s) (hu : 0 < u) (hp : 0 < p) :
    |heavy q s u p| ≤ C * s * u ^ (-1 - β) * (p ^ β / p) := by
  rw [heavy, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (h.le (div_nonneg hs hp.le) (div_pos hu hp)).trans_eq ?_
  rw [scaled_one hu hp]
  field_simp

theorem TameDensity.heavy_diff (h : TameDensity q C β) (hs : 0 ≤ s) (hu : 0 < u) (hp : 0 < p)
    (hpr : p ≤ r) (hr : r ≤ 2 * p) : |heavy q s u r - heavy q s u p| ≤
      7 * (C * s * u ^ (-1 - β) * (p ^ β / p)) * ((r - p) / p) := by
  have hr0 := hp.trans_le hpr
  have hC := h.nonneg
  have hU := Real.rpow_pos_of_pos hu (-1 - β)
  have hP := Real.rpow_pos_of_pos hp β
  have hR := Real.rpow_pos_of_pos hr0 β
  have hd : 0 ≤ r - p := sub_nonneg.mpr hpr
  have hRP : r ^ β ≤ 2 * p ^ β := by
    refine (Real.rpow_le_rpow hr0.le hr h.pos.le).trans ?_
    rw [Real.mul_rpow two_pos.le hp.le]
    refine mul_le_mul_of_nonneg_right ?_ hP.le
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two h.lt_one.le
  have hsr : s / r ≤ s / p := div_le_div_of_nonneg_left hs hp hpr
  have hur : u / r ≤ u / p := div_le_div_of_nonneg_left hu.le hp hpr
  set U := u ^ (-1 - β)
  set P := p ^ β
  set R := r ^ β
  have h1 := h.heavy_le hs hu hr0
  have h2 := h.momentum (s / r) (s / p) (u / r) (div_nonneg hs hr0.le) hsr (div_pos hu hr0)
  have h3 := h.photon (s / p) (u / r) (u / p) (div_nonneg hs hp.le) (div_pos hu hr0) hur
  rw [scaled_one hu hr0] at h2
  rw [scaled_two hu hr0] at h3
  have e : heavy q s u r - heavy q s u p = -((r - p) / p) * heavy q s u r +
      -(1 / p) * (q (s / p) (u / r) - q (s / r) (u / r)) +
      -(1 / p) * (q (s / p) (u / p) - q (s / p) (u / r)) := by
    unfold heavy; field_simp; ring
  have t1 : |-((r - p) / p) * heavy q s u r| ≤ C * s * U * (P / p) * ((r - p) / p) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hd hp.le), mul_comm]
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) (div_nonneg hd hp.le)
    exact mul_le_mul_of_nonneg_left (ratio_le h.lt_one.le hp hpr) (by positivity)
  have t2 : |-(1 / p) * (q (s / p) (u / r) - q (s / r) (u / r))| ≤
      2 * (C * s * U * (P / p)) * ((r - p) / p) := by
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hp)]
    calc _ ≤ 1 / p * (C * (s / p - s / r) * (U * (r * R))) := by gcongr
      _ = C * s * U * ((r - p) / p) / p * R := by field_simp
      _ ≤ C * s * U * ((r - p) / p) / p * (2 * P) := by gcongr
      _ = _ := by ring
  have t3 : |-(1 / p) * (q (s / p) (u / p) - q (s / p) (u / r))| ≤
      4 * (C * s * U * (P / p)) * ((r - p) / p) := by
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hp)]
    calc _ ≤ 1 / p * (C * (s / p) * (u / p - u / r) * (U / u * (r ^ 2 * R))) := by gcongr
      _ = C * s * U * ((r - p) / p) / p ^ 2 * (r * R) := by field_simp
      _ ≤ C * s * U * ((r - p) / p) / p ^ 2 * (2 * p * (2 * P)) := by gcongr
      _ = _ := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans_eq ?_)
  ring

/-! ### The mass counterterm -/

theorem ksDm_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : |ksDm b - ksDm a| ≤ b - a := by
  have hb := ha.trans hab
  have hc {c : ℝ} (hc : 0 ≤ c) : IntervalIntegrable (ksDmKer c) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (by fun_prop) (continuousOn_const.div (by fun_prop) fun t ht => ?_)
    have := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hc
    linarith
  have hk (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖ksDmKer b t - ksDmKer a t‖ ≤ (b - a) / 4 := by
    rw [uIoc_of_le zero_le_one] at ht
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
    have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hA : 1 ≤ 1 + t * (1 - t) * a := le_add_of_nonneg_right (mul_nonneg h0 ha)
    have hB : 1 ≤ 1 + t * (1 - t) * b := le_add_of_nonneg_right (mul_nonneg h0 hb)
    have e : ksDmKer b t - ksDmKer a t =
        (t * (1 - t)) ^ 2 * ((b - a) / ((1 + t * (1 - t) * b) * (1 + t * (1 - t) * a))) := by
      unfold ksDmKer
      field_simp
      ring
    have hq : (b - a) / ((1 + t * (1 - t) * b) * (1 + t * (1 - t) * a)) ≤ b - a :=
      div_le_self (sub_nonneg.mpr hab) (one_le_mul_of_one_le_of_one_le hB hA)
    have hq0 : 0 ≤ (b - a) / ((1 + t * (1 - t) * b) * (1 + t * (1 - t) * a)) :=
      div_nonneg (sub_nonneg.mpr hab) (by positivity)
    have h2 : (t * (1 - t)) ^ 2 ≤ 1 / 4 := by nlinarith
    rw [e, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hq0)]
    refine (mul_le_mul h2 hq hq0 (by norm_num)).trans_eq (by ring)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hk
  rw [ksDm, ksDm, ← mul_sub, ← intervalIntegral.integral_sub (hc hb) (hc ha), abs_mul]
  rw [Real.norm_eq_abs] at this
  norm_num at this ⊢
  linarith

theorem ksDm_abs_le {a : ℝ} (ha : 0 ≤ a) : |ksDm a| ≤ a := by
  simpa [ksDm_zero] using ksDm_diff le_rfl ha

/-- The density of the mass counterterm of a flavour of squared mass `p`. -/
def heavyMass (u p : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t ^ 2) / (p * t ^ 2 + (1 - t) * u)

theorem heavyMass_eq (hp : 0 < p) : massShare (u / p) / p = heavyMass u p := by
  rw [massShare, heavyMass, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [div_div]
  congr 1
  field_simp

theorem heavyMass_one : heavyMass u 1 = massShare u := by simp [heavyMass, massShare]

theorem massDen_pos (hp : 0 < p) (hu : 0 < u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < p * t ^ 2 + (1 - t) * u := by
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hu
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr ht.2) hu.le)

theorem massKer_integrable (hp : 0 < p) (hu : 0 < u) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) / (p * t ^ 2 + (1 - t) * u)) volume 0 1 :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ht =>
    (massDen_pos hp hu ht).ne').intervalIntegrable_of_Icc zero_le_one

theorem heavyMass_antitone (hp : 0 < p) : AntitoneOn (fun u => heavyMass u p) (Ioi 0) := by
  intro u (hu : 0 < u) w (hw : 0 < w) huw
  refine intervalIntegral.integral_mono_on zero_le_one (massKer_integrable hp hw)
    (massKer_integrable hp hu) fun t ht => ?_
  refine div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2))
    (massDen_pos hp hu ht) ?_
  have := mul_le_mul_of_nonneg_left huw (sub_nonneg.mpr ht.2)
  linarith

theorem fraction_le {a b : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 ≤ a) (hb : 0 < b) :
    a / (a + b) ≤ (a / b) ^ β := by
  have h0 : 0 ≤ a / b := div_nonneg ha hb.le
  rcases le_total (a / b) 1 with h | h
  · refine (div_le_div_of_nonneg_left ha hb (by linarith)).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_ge' h0 h hβ.le hβ1
  · exact ((div_le_one (by linarith)).mpr (by linarith)).trans (Real.one_le_rpow h hβ.le)

/-- The dependence of the counterterm density on the squared mass. -/
theorem heavyMass_diff (hβ : 0 < β) (hβ1 : β < 1) (hu : 0 < u) (hp : 0 < p) (hpr : p ≤ r) :
    |heavyMass u r - heavyMass u p| ≤ 2 / (1 - β) * u ^ (-1 - β) * (r ^ β * ((r - p) / r)) := by
  have hr := hp.trans_le hpr
  have hi : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-β)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < -β by linarith)).comp_sub_left 1
    simp only [sub_zero, sub_self] at h
    exact h.symm
  have hv : ∫ t in (0 : ℝ)..1, (1 - t) ^ (-β) = 1 / (1 - β) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-β)) 1, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
      sub_zero, show -β + 1 = 1 - β by ring]
  set c := 2 * u ^ (-1 - β) * (r ^ β * ((r - p) / r))
  have hk : ∀ t ∈ Ioo (0 : ℝ) 1, ‖(1 - t ^ 2) / (r * t ^ 2 + (1 - t) * u) -
      (1 - t ^ 2) / (p * t ^ 2 + (1 - t) * u)‖ ≤ c * (1 - t) ^ (-β) := by
    intro t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hσ : 0 < (1 - t) * u := mul_pos ht1 hu
    have hA := massDen_pos hp hu (Ioo_subset_Icc_self ht)
    have hB := massDen_pos hr hu (Ioo_subset_Icc_self ht)
    have hsq : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le)
    have hf : r * t ^ 2 / (r * t ^ 2 + (1 - t) * u) ≤ r ^ β * ((1 - t) * u) ^ (-β) := by
      refine (fraction_le hβ hβ1.le (by positivity) hσ).trans ?_
      rw [Real.div_rpow (by positivity) hσ.le, Real.mul_rpow hr.le (by positivity),
        Real.rpow_neg hσ.le, div_eq_mul_inv]
      have : (t ^ 2) ^ β ≤ 1 :=
        Real.rpow_le_one (by positivity) (pow_le_one₀ ht.1.le ht.2.le) hβ.le
      gcongr
      exact mul_le_of_le_one_right (by positivity) this
    have hg : 1 / (p * t ^ 2 + (1 - t) * u) ≤ 1 / ((1 - t) * u) :=
      one_div_le_one_div_of_le hσ (le_add_of_nonneg_left (by positivity))
    have hrp : 0 ≤ (r - p) / r := div_nonneg (sub_nonneg.mpr hpr) hr.le
    have e : (1 - t ^ 2) / (r * t ^ 2 + (1 - t) * u) - (1 - t ^ 2) / (p * t ^ 2 + (1 - t) * u) =
        -((1 - t ^ 2) * ((r - p) / r) * (r * t ^ 2 / (r * t ^ 2 + (1 - t) * u) *
          (1 / (p * t ^ 2 + (1 - t) * u)))) := by
      field_simp
      ring
    rw [e, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (2 * (1 - t)) * ((r - p) / r) *
          (r ^ β * ((1 - t) * u) ^ (-β) * (1 / ((1 - t) * u))) := by
          gcongr
          nlinarith [ht.1]
      _ = _ := by
          have e1 : u ^ (-1 - β) = u ^ (-β) / u := by
            rw [show -1 - β = -β - 1 by ring, Real.rpow_sub hu, Real.rpow_one]
          simp only [c]
          rw [Real.mul_rpow ht1.le hu.le, e1]
          field_simp
  rw [heavyMass, heavyMass, ← intervalIntegral.integral_sub (massKer_integrable hr hu)
    (massKer_integrable hp hu), ← Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hi' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi).const_mul c
  refine (norm_integral_le_of_norm_le hi'
    ((ae_restrict_mem measurableSet_Ioo).mono hk)).trans_eq ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, hv]
  simp only [c]
  ring

/-- The part of the electron mass counterterm that a copy of squared mass `p` does not cancel. -/
def massMismatch (s u p : ℝ) : ℝ := ksDm (s / p) * (heavyMass u p - heavyMass u 1)

theorem massMismatch_le (hβ : 0 < β) (hβ1 : β < 1) (hs : 0 ≤ s) (hu : 0 < u) (hp : 1 ≤ p) :
    |massMismatch s u p| ≤ 2 / (1 - β) * s * u ^ (-1 - β) * (p ^ β / p) := by
  have hp0 : 0 < p := by linarith
  have h0 : 0 < 1 - β := by linarith
  rw [massMismatch, abs_mul]
  calc _ ≤ s / p * (2 / (1 - β) * u ^ (-1 - β) * (p ^ β * ((p - 1) / p))) :=
        mul_le_mul (ksDm_abs_le (by positivity)) (heavyMass_diff hβ hβ1 hu one_pos hp)
          (abs_nonneg _) (by positivity)
    _ ≤ s / p * (2 / (1 - β) * u ^ (-1 - β) * (p ^ β * 1)) := by
        gcongr
        exact (div_le_one hp0).mpr (by linarith)
    _ = _ := by ring

theorem massMismatch_diff (hβ : 0 < β) (hβ1 : β < 1) (hs : 0 ≤ s) (hu : 0 < u) (hp : 1 ≤ p)
    (hpr : p ≤ r) : |massMismatch s u r - massMismatch s u p| ≤
      2 * (2 / (1 - β) * s * u ^ (-1 - β) * (p ^ β / p)) * ((r - p) / p) := by
  have hp0 : 0 < p := by linarith
  have hr0 := hp0.trans_le hpr
  have h0 : 0 < 1 - β := by linarith
  have hd : 0 ≤ r - p := sub_nonneg.mpr hpr
  have hsr : s / r ≤ s / p := div_le_div_of_nonneg_left hs hp0 hpr
  have h1 := ksDm_diff (div_nonneg hs hr0.le) hsr
  have h2 := heavyMass_diff hβ hβ1 hu one_pos (hp.trans hpr)
  have h3 := heavyMass_diff hβ hβ1 hu hp0 hpr
  have h4 : (r - 1) / r ≤ 1 := (div_le_one hr0).mpr (by linarith)
  have e : massMismatch s u r - massMismatch s u p =
      -(ksDm (s / p) - ksDm (s / r)) * (heavyMass u r - heavyMass u 1) +
        ksDm (s / p) * (heavyMass u r - heavyMass u p) := by
    unfold massMismatch; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  calc _ ≤ (s / p - s / r) * (2 / (1 - β) * u ^ (-1 - β) * (r ^ β * 1)) +
        s / p * (2 / (1 - β) * u ^ (-1 - β) * (r ^ β * ((r - p) / r))) := by
        refine add_le_add (mul_le_mul h1 (h2.trans ?_) (abs_nonneg _) (sub_nonneg.mpr hsr))
          (mul_le_mul (ksDm_abs_le (by positivity)) h3 (abs_nonneg _) (by positivity))
        gcongr
    _ = 2 * (2 / (1 - β) * s * u ^ (-1 - β) * (r ^ β / r)) * ((r - p) / p) := by
        field_simp
        ring
    _ ≤ _ := by
        have := ratio_le hβ1.le hp0 hpr
        gcongr

/-! ### Both contributions -/

/-- **The contribution of the copies**, from `FlavourStatement`. -/
theorem density_split (hF : FlavourStatement) (hX : Regulated X) (hs : 0 ≤ s) (hu : 0 < u) :
    twoLoopDensity X s u = unitDensity s u +
      ((X.c₁ * heavy unitDensity s u (X.M₁ ^ 2 / X.m ^ 2) +
        X.c₂ * heavy unitDensity s u (X.M₂ ^ 2 / X.m ^ 2)) +
      (X.c₁ * massMismatch s u (X.M₁ ^ 2 / X.m ^ 2) +
        X.c₂ * massMismatch s u (X.M₂ ^ 2 / X.m ^ 2)) / 2) := by
  have h := hF X hX s u hs hu
  dsimp only at h
  obtain ⟨hx, hy, -⟩ := copies_facts hX
  rw [h, massMismatch, massMismatch, ← heavyMass_eq (one_pos.trans_le hx),
    ← heavyMass_eq (one_pos.trans_le hy), heavyMass_one]
  unfold heavy unitDensity
  ring

/-- **The copies are small, uniformly in the momentum**, also when their masses are close. -/
theorem density_remainder (hF : FlavourStatement) (h : TameDensity unitDensity C β)
    (hX : Regulated X) (hs : 0 ≤ s) (hu : 0 < u) : |twoLoopDensity X s u - unitDensity s u| ≤
      (21 * C + 6 / (1 - β)) * s * (lightest X ^ β / lightest X) * u ^ (-1 - β) := by
  have hn1 := one_le_lightest hX
  have hn := one_pos.trans_le hn1
  have hβ := h.pos
  have hβ1 := h.lt_one
  have hC := h.nonneg
  have h0 : 0 < 1 - β := by linarith
  have hU := Real.rpow_pos_of_pos hu (-1 - β)
  set n := lightest X
  have a1 := copies_le (φ := heavy unitDensity s u)
    (A := 7 * (C * s * u ^ (-1 - β) * (n ^ β / n))) hX
    (fun p hp => by
      have h1 := h.heavy_le hs hu (hn.trans_le hp)
      have h2 := mul_le_mul_of_nonneg_left (ratio_le hβ1.le hn hp)
        (show 0 ≤ C * s * u ^ (-1 - β) by positivity)
      have h3 : 0 ≤ C * s * u ^ (-1 - β) * (n ^ β / n) := by positivity
      linarith)
    (fun p r hp hpr hr => by
      have hp0 := hn.trans_le hp
      refine (h.heavy_diff hs hu hp0 hpr hr).trans ?_
      have := ratio_le hβ1.le hn hp
      have : 0 ≤ (r - p) / p := div_nonneg (sub_nonneg.mpr hpr) hp0.le
      gcongr)
  have a2 := copies_le (φ := massMismatch s u)
    (A := 2 * (2 / (1 - β) * s * u ^ (-1 - β) * (n ^ β / n))) hX
    (fun p hp => by
      have h1 := massMismatch_le hβ hβ1 hs hu (hn1.trans hp)
      have h2 := mul_le_mul_of_nonneg_left (ratio_le hβ1.le hn hp)
        (show 0 ≤ 2 / (1 - β) * s * u ^ (-1 - β) by positivity)
      have h3 : 0 ≤ 2 / (1 - β) * s * u ^ (-1 - β) * (n ^ β / n) := by positivity
      linarith)
    (fun p r hp hpr _ => by
      have hp0 := hn.trans_le hp
      refine (massMismatch_diff hβ hβ1 hs hu (hn1.trans hp) hpr).trans ?_
      have := ratio_le hβ1.le hn hp
      have : 0 ≤ (r - p) / p := div_nonneg (sub_nonneg.mpr hpr) hp0.le
      gcongr)
  rw [density_split hF hX hs hu, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_two]
  refine (add_le_add a1 (div_le_div_of_nonneg_right a2 two_pos.le)).trans_eq ?_
  ring

/-- The density at fixed fermion regulators is measurable in the squared photon mass. -/
theorem density_measurable (hF : FlavourStatement) (h : TameDensity unitDensity C β)
    (hX : Regulated X) (hs : 0 ≤ s) :
    AEStronglyMeasurable (twoLoopDensity X s) (volume.restrict (Ioi 0)) := by
  obtain ⟨hx, hy, -⟩ := copies_facts hX
  have hq {p : ℝ} (hp : 0 < p) :
      AEStronglyMeasurable (fun u => heavy unitDensity s u p) (volume.restrict (Ioi 0)) :=
    (((h.continuousOn (div_nonneg hs hp.le)).comp (by fun_prop) fun u (hu : 0 < u) =>
      div_pos hu hp).div_const p).aestronglyMeasurable measurableSet_Ioi
  have hm {p : ℝ} (hp : 0 < p) :
      AEStronglyMeasurable (fun u => massMismatch s u p) (volume.restrict (Ioi 0)) :=
    (((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (heavyMass_antitone hp)).sub
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
        (heavyMass_antitone one_pos))).const_mul _).aestronglyMeasurable
  have hx0 := one_pos.trans_le hx
  have hy0 := one_pos.trans_le hy
  refine (((h.continuousOn hs).aestronglyMeasurable measurableSet_Ioi).add
    ((((hq hx0).const_mul X.c₁).add ((hq hy0).const_mul X.c₂)).add
      ((((hm hx0).const_mul X.c₁).add ((hm hy0).const_mul X.c₂)).mul_const (2⁻¹)))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [density_split hF hX hs hu]
  simp only [Pi.add_apply, div_eq_mul_inv]

end

end QED.FourLoop.DressedLoop

end
