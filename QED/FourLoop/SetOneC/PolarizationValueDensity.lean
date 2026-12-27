/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.FlavourSum
public import QED.FourLoop.SetOneC.PolarizationValueInterfaces
public import QED.FourLoop.SetOneC.PolarizationValueShare
public import QED.GradedProof.RPi4FaceIdRateCont

/-!
# The density of the two-loop polarization and the functional of its inner photon

The three two-loop graphs at a photon pair `(a, b)` together with the on-shell mass insertion are
transverse with the form factor `qPair` (`tensor_pair`). This holds for all `a, b > 0`. If the
graphs are a functional of the inner photon, differentiation in the upper mass identifies this
functional at `1 / (z + u)²` (`square_eq`): up to the mass insertion it is `qDens` times the
transverse tensor.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Complex QED.WickModel QED.OrderNine QED.Graded
open QED.GradedProof.RPi4
open QED.ChainProof.SetAKS (ksDTilt)
open QED.GradedProof.VP2 (aVA baseVA cVA aVB baseVB cVB aVC baseVC cVC)
open QED.GradedProof.SE2 (nullVec dot_nullVec)
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

variable {X : Params} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-! ### The flavours of the electron -/

theorem rep_idem (f : Fields) : leptonRep (leptonRep f) = leptonRep f := by
  rw [Flavour.rep_eq, Flavour.rep_eq]

theorem block_charge (h : Regulated X) (b : Fields) (hb : leptonRep b = b) :
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b), (flavors X).coeff f = 0 := by
  rw [Flavour.filter_all b hb]
  exact Flavour.charge_sum h

theorem block_mass (h : Regulated X) (b : Fields) (hb : leptonRep b = b) :
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b),
      (flavors X).coeff f * (flavors X).mass f ^ 2 = 0 := by
  rw [Flavour.filter_all b hb]
  exact Flavour.mass_sum h

/-! ### The mass insertion -/

/-- The limit of the two loops with a mass insertion of size one. -/
def insertion (X : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  fLim (flavors X) leptonRep X.e (fun _ => 1) k μ ν

/-- The insertions only read the weight of the electron. -/
theorem fLim_const (h : Regulated X) (δ : Fields → ℝ)
    (hk : -(4 * X.m ^ 2) < Minkowski.dot k k) :
    fLim (flavors X) leptonRep X.e δ k μ ν = (δ (.inl 0) : ℂ) * insertion X k μ ν := by
  rw [fLim_congr (flavors X) leptonRep X.e (δ' := δ (.inl 0) • fun _ => (1 : ℝ)) (fun f => by
    rw [Flavour.rep_eq]; simp)]
  exact fLim_smul (flavors X) leptonRep h.hm (Flavour.mass_ge h) rep_idem (block_charge h)
    (block_mass h) X h.he _ _ hk μ ν

/-! ### The tensor identity -/

/-- **The two-loop graphs at a photon pair, with the on-shell mass insertion, are transverse** with
form factor `qPair`, for all positive photon masses. -/
theorem tensor_pair (h : Regulated X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : -(4 * X.m ^ 2) < Minkowski.dot k k) :
    I * (twoLoopSum X a b k μ ν + (ctPair X.e X.m a b : ℂ) * insertion X k μ ν) =
      qPair (flavors X) leptonRep X.e a b (Minkowski.dot k k) * GradedProof.VP2.vpT k μ ν := by
  let Y : Params := { X with mγ := a, Λ := b }
  have hY : Regulated Y := ⟨h.he, h.hm, ha, hb, h.h₁, h.h₂, h.ha, h.hb⟩
  obtain ⟨D, hD⟩ := hY.lower_exists
  have hD : IsRenormalizedThrough Y (flavors X) D leptonRep 2 := hD
  have hm := h.hm
  have hg := Flavour.mass_ge h
  have h1 := block_charge h
  have h2 := block_mass h
  obtain ⟨Pol, hPol⟩ := exists_pol Y (flavors X) D leptonRep X.m hm hg ha hb rep_idem h1 h2 hD
  have hPol : IsPol Y (flavors X) D (4 * X.m ^ 2) Pol := hPol
  have hd := d₁_eq_d₂_of_renormalized Y (flavors X) D (n := 2) (by norm_num) h.he
    (fun g => hm.trans_le (hg g)) ha hb rep_idem hD
  have hb' := hD_of_renormalized Y (flavors X) D hD
  have ht := congrFun (congrFun (tensor_eq_ctδ Y (flavors X) D leptonRep hm hg rep_idem h1 h2
    hb' ha hb hd hPol hk) μ) ν
  have h3 := e4d₃_eq_qSum_zero Y (flavors X) D leptonRep hm hg rep_idem h1 h2 hb' ha hb hd hPol
  have h4 := qSum_eq_qPair (flavors X) leptonRep hm hg rep_idem h1 h2 Y D h.he ha hb hD hk
  have h5 := pol_eq_qSum_sub Y (flavors X) D leptonRep hm hg rep_idem h1 h2 h.he ha hb hD hPol hk
  have h0 : Pol 0 = 0 := pol_zero Y (flavors X) D (by positivity) hPol
    (hD.2 2 (by norm_num) le_rfl).2
  have hF := wCl_F_eq_fLim (flavors X) leptonRep hm hg rep_idem h1 h2 Y h.he D
    (fun f => (hb' f).2) hk μ ν
  have hw : Y.e ^ 2 * (D.dm (.inl 0) 0 - D.d₂ (.inl 0) 0) = ctPair X.e X.m a b :=
    sq_mul_dm_sub_d₂_eq_ctPair (P := Y) (Φ := flavors X) (f := .inl 0) hm ha hb
      ((hD.2 1 le_rfl (by norm_num)).1 (.inl 0) (Flavour.rep_eq _)).1
  have hF' := hF.trans (fLim_const h _ hk)
  rw [hw] at hF'
  rw [wCl_VA_eq, wCl_VB_eq, wCl_VC_eq] at ht
  change _ = qPair (flavors X) leptonRep Y.e Y.mγ Y.Λ _ * _
  rw [← h4]
  change I * ((wV (flavors X) Y.e aVA baseVA cVA Y.mγ Y.Λ k μ ν +
    wV (flavors X) Y.e aVB baseVB cVB Y.mγ Y.Λ k μ ν +
    wV (flavors X) Y.e aVC baseVC cVC Y.mγ Y.Λ k μ ν) + _) = _
  rw [← hF']
  linear_combination -ht + GradedProof.VP2.vpT k μ ν * h5 + GradedProof.VP2.vpT k μ ν * h3 -
    GradedProof.VP2.vpT k μ ν * h0

/-! ### Differentiation of a functional in the upper photon mass -/

section Pair

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {E z : Ω → ℂ} {N : Ω → ℝ} {C : ℝ}

theorem Weighs.inv_measurable (h : Weighs ρ E z N C) (u : ℝ) :
    AEStronglyMeasurable (fun w => (z w + (u : ℂ))⁻¹) ρ := by
  simpa using h.measurable_pow u 1

theorem Weighs.pair_int (h : Weighs ρ E z N C) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Integrable (fun w => E w * ((z w + (x : ℂ))⁻¹ - (z w + (y : ℂ))⁻¹)) ρ := by
  set m := min x y
  have hm : 0 < m := lt_min hx hy
  refine h.bounded (B := |y - x| * (C / min 1 m) ^ 2)
    ((h.inv_measurable x).sub (h.inv_measurable y)) fun w => ?_
  have hx0 := h.ne_zero w hx
  have hy0 := h.ne_zero w hy
  have e : (z w + (x : ℂ))⁻¹ - (z w + (y : ℂ))⁻¹ =
      ((y - x : ℝ) : ℂ) * ((z w + (x : ℂ))⁻¹ * (z w + (y : ℂ))⁻¹) := by
    push_cast
    field_simp
    ring
  have h1 := h.inv_le hm (min_le_left x y) w
  have h2 := h.inv_le hm (min_le_right x y) w
  rw [e, norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  calc _ ≤ |y - x| * ((C / min 1 m * (1 + N w)⁻¹) * (C / min 1 m * (1 + N w)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _)
          ((norm_nonneg _).trans h1)) (abs_nonneg _)
    _ = _ := by ring

/-- The functional at a photon pair is differentiable in the upper squared mass. -/
theorem Weighs.pair_deriv (h : Weighs ρ E z N C) {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => ∫ w, E w * ((z w + (x : ℂ))⁻¹ - (z w + (y : ℂ))⁻¹) ∂ρ)
      (square ρ E z u) u := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (u / 2))
    (bound := fun w => (C / min 1 (u / 2)) ^ 2 * (‖E w‖ / (1 + N w) ^ 2))
    (F' := fun v w => E w * ((z w + (v : ℂ)) ^ 2)⁻¹)
    (Ioi_mem_nhds (half_lt_self hu)) ?_ (h.pair_int hx hu) ?_ ?_ (h.int.const_mul _) ?_).2
  · filter_upwards [Ioi_mem_nhds hu] with v hv
    exact (h.pair_int hx hv).aestronglyMeasurable
  · exact (h.square_int hu).aestronglyMeasurable
  · refine Eventually.of_forall fun w v hv => ?_
    have h1 := h.inv_le (half_pos hu) (le_of_lt hv) w
    rw [norm_mul, ← inv_pow, norm_pow]
    calc _ ≤ ‖E w‖ * (C / min 1 (u / 2) * (1 + N w)⁻¹) ^ 2 := by gcongr
      _ = _ := by rw [div_eq_mul_inv (‖E w‖), ← inv_pow]; ring
  · refine Eventually.of_forall fun w v hv => ?_
    have hv0 : 0 < v := (half_pos hu).trans hv
    have h1 : HasDerivAt (fun v : ℝ => z w + (v : ℂ)) 1 v :=
      (Complex.ofRealCLM.hasDerivAt (x := v)).const_add _
    refine (((h1.inv (h.ne_zero w hv0)).const_sub _).const_mul (E w)).congr_deriv ?_
    rw [neg_div, neg_neg, one_div]

end Pair

/-! ### The densities are continuous -/

theorem sigma_continuous (e : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun u => (sigma e m u : ℂ)) (Ioi 0) := by
  have h1 : ContinuousOn (fun u : ℝ => square shellMeasure shellWeight
      (fun p => (shellHeight p : ℂ)) (u / m ^ 2)) (Ioi 0) :=
    shell_weighs.continuousOn_square.comp (by fun_prop) fun u hu => div_pos hu (pow_pos hm 2)
  refine (h1.const_smul ((-(e ^ 2 / (8 * π ^ 2 * m ^ 2)) : ℝ) : ℂ)).congr fun u hu => ?_
  have := sigma_eq e hm (div_pos hu (pow_pos hm 2))
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hm.ne')] at this
  exact this

theorem qDens_continuous (h : Regulated X) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (qDens (flavors X) leptonRep X.e X.m (ksDTilt s) s) (Ioi 0) := by
  have hk : -(2 * X.m) ^ 2 < Minkowski.dot (tiltVec (ksDTilt s) s) (tiltVec (ksDTilt s) s) := by
    rw [dot_tiltVec]
    · nlinarith [pow_pos h.hm 2]
    · rw [ksDTilt, Real.sq_sqrt (by positivity), abs_of_nonneg hs]
      linarith
  have hg := Flavour.mass_ge h
  unfold qDens
  exact continuousOn_const.mul ((((faceIdRate_continuousOn_vDens_VA (flavors X) h.hm hg X.e hk 2
    3).add (faceIdRate_continuousOn_vDens_VB (flavors X) h.hm hg X.e hk 2 3)).add
    (faceIdRate_continuousOn_vDens_VC (flavors X) h.hm hg X.e hk 2 3)).add
    (continuousOn_finsetSum _ fun g _ =>
      (sigma_continuous X.e (h.hm.trans_le (hg g))).mul continuousOn_const))

/-! ### The identification -/

/-- The density of the two-loop polarization in units of the electron mass. -/
def unitQ (X : Params) (s u : ℝ) : ℂ :=
  ((X.m ^ 2 : ℝ) : ℂ) * qDens (flavors X) leptonRep X.e X.m (ksDTilt s) s (X.m ^ 2 * u)

/-- The primitive of a continuous density in the variable `m² u`. -/
theorem scaled_deriv {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) {m x u : ℝ} (hm : 0 < m)
    (hx : 0 < x) (hu : 0 < u) :
    HasDerivAt (fun y => ∫ v in (m ^ 2 * x)..(m ^ 2 * y), f v) (((m ^ 2 : ℝ) : ℂ) * f (m ^ 2 * u))
      u := by
  have hm2 := pow_pos hm 2
  have h0 : 0 < m ^ 2 * u := mul_pos hm2 hu
  have h1 : IntervalIntegrable f volume (m ^ 2 * x) (m ^ 2 * u) :=
    (hf.mono fun t ht => (lt_min (mul_pos hm2 hx) h0).trans_le ht.1).intervalIntegrable
  have h2 := intervalIntegral.integral_hasDerivAt_right h1
    (hf.stronglyMeasurableAtFilter isOpen_Ioi _ h0) (hf.continuousAt (Ioi_mem_nhds h0))
  have h3 : HasDerivAt (fun y : ℝ => m ^ 2 * y) (m ^ 2) u := by
    simpa using (hasDerivAt_id u).const_mul (m ^ 2)
  have := h2.scomp u h3
  rwa [real_smul] at this

/-- **The functional at `1 / (z + u)²`**: with the mass insertion it is `qDens` times the transverse
tensor. -/
theorem Represents.square_eq {D : Ct} {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    {E z : Ω → ℂ} {N : Ω → ℝ} {C : ℝ} (hr : Represents X D k μ ν ρ E z N C) (h : Regulated X)
    (hk : 0 ≤ Minkowski.dot k k) {u : ℝ} (hu : 0 < u) :
    I * (square ρ E z u + (((X.m ^ 2 : ℝ) : ℂ) * (sigma X.e X.m (X.m ^ 2 * u) : ℂ)) *
        insertion X k μ ν) =
      unitQ X (Minkowski.dot k k) u * GradedProof.VP2.vpT k μ ν := by
  have hm := h.hm
  have hm2 := pow_pos hm 2
  set s := Minkowski.dot k k
  have hx : 0 < u / 2 := half_pos hu
  have hsc := sigma_continuous X.e hm
  have hqc := qDens_continuous h hk
  have d1 := ((hr.weighs.pair_deriv hx hu).add
    ((scaled_deriv hsc hm hx hu).mul_const (insertion X k μ ν))).const_mul I
  have d2 := (scaled_deriv hqc hm hx hu).mul_const (GradedProof.VP2.vpT k μ ν)
  refine d1.unique (d2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds (half_lt_self hu)] with y hy
  have hy : u / 2 < y := hy
  have hy0 := hx.trans hy
  have sq (t : ℝ) (ht : 0 < t) : (X.m * √t) ^ 2 = X.m ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt ht.le]
  have ha : 0 < X.m * √(u / 2) := mul_pos hm (Real.sqrt_pos.mpr hx)
  have hb : 0 < X.m * √y := mul_pos hm (Real.sqrt_pos.mpr hy0)
  have hab : X.m * √(u / 2) < X.m * √y :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx.le hy) hm
  have ht := tensor_pair (μ := μ) (ν := ν) h ha hb (show -(4 * X.m ^ 2) < Minkowski.dot k k by
    change _ < s; nlinarith)
  have hp := hr.pair _ _ ha hab
  have hc := ctPair_eq_integral_sigma X.e hm.ne' ha hb
  have hT : s < 2 * ksDTilt s ^ 2 := by
    rw [ksDTilt, Real.sq_sqrt (by positivity), abs_of_nonneg hk]
    linarith
  have hT0 : 0 < ksDTilt s := Real.sqrt_pos.mpr (by positivity)
  have hq := (qPair_eq_integral (flavors X) leptonRep hm (Flavour.mass_ge h) rep_idem
    (block_charge h) (block_mass h) X h.he ha hab hT0 (by nlinarith) hT).2
  rw [sq _ hx, sq _ hy0] at hp hc hq
  rw [mul_div_cancel_left₀ _ hm2.ne', mul_div_cancel_left₀ _ hm2.ne'] at hp
  rw [hq, hp, hc, ← intervalIntegral.integral_ofReal] at ht
  exact ht

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
