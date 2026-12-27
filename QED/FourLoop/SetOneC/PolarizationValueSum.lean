/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Assembly
public import QED.FourLoop.SetOneC.PolarizationValueInsertion

/-!
# The value of the dressed polarization from its functional

If the two-loop polarization and the graphs of the dressed polarization are one functional of the
inner photon (`DressedFunctionalStatement`), then the dressed polarization with its counterterms has
the value of `PolarizationValueStatement` (`polarizationValue_of_functional`). The mass insertions
of the two sides cancel, and the photon condition at a light-like momentum fixes the level-`2`
photon counterterm. `DressedFunctionalStatement` is proved as `dressedFunctionalStatement` in
`QED.FourLoop.SetOneC.PolarizationValueFinal`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Complex QED.WickModel QED.OrderNine QED.Graded
open QED.ChainProof.SetAKS (ksDTilt)
open QED.GradedProof.RPi4 (sigma qDens)
open QED.GradedProof.VP2 (vpT)
open QED.GradedProof.SE2 (nullVec dot_nullVec)
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density weight_int)
open QED.ChainPilot.Same.Folded (mass mass_pos supported)
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

variable {X : Params} {D : Ct} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-! ### The slope of the density -/

/-- The squared photon mass in units of the electron mass. -/
def lightSq (X : Params) : ℝ := X.mγ ^ 2 / X.m ^ 2

/-- The squared Pauli-Villars mass of the photon in units of the electron mass. -/
def heavySq (X : Params) : ℝ := X.Λ ^ 2 / X.m ^ 2

theorem lightSq_pos (h : Regulated X) : 0 < lightSq X := div_pos (pow_pos h.hγ 2) (pow_pos h.hm 2)

theorem heavySq_pos (h : Regulated X) : 0 < heavySq X := div_pos (pow_pos h.hΛ 2) (pow_pos h.hm 2)

/-- The derivative of `unitQ` in the squared photon mass. -/
def qSlope (X : Params) (s : ℝ) : ℝ → ℝ := deriv fun u => (unitQ X s u).re

theorem unitQ_real (h : Regulated X) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    ((unitQ X s u).re : ℂ) = unitQ X s u := by
  have hT : s < 2 * ksDTilt s ^ 2 := by
    rw [ksDTilt, Real.sq_sqrt (by positivity), abs_of_nonneg hs]
    linarith
  have hT0 : 0 < ksDTilt s := Real.sqrt_pos.mpr (by positivity)
  rw [unitQ, Flavour.qDens_eq h hT0 hs hT (mul_pos (pow_pos h.hm 2) hu), ← ofReal_mul, ofReal_re]

/-- The size of the mass insertion against `cube` of the shell. -/
def shellFactor (X : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  -(I * ((X.e ^ 2 / (8 * π ^ 2) : ℝ) : ℂ) * insertion X k μ ν)

/-- What the functional gives for the density at the squared momentum `s`. -/
structure Good (X : Params) (s : ℝ) : Prop where
  slope : ∀ u, 0 < u → HasDerivAt (fun u => (unitQ X s u).re) (qSlope X s u) u
  cont : ContinuousOn (qSlope X s) (Ioi 0)
  int : Integrable (fun v => density X v * innerPairing (qSlope X s) (lightSq X) (heavySq X)
    (mass v)) QFT.Corner.μ

/-- The dressed form factor before the photon counterterm. -/
def rawPol (X : Params) (s : ℝ) : ℝ :=
  ∫ v, density X v * innerPairing (qSlope X s) (lightSq X) (heavySq X) (mass v) ∂QFT.Corner.μ

section Functional

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {E z : Ω → ℂ} {N : Ω → ℝ} {C : ℝ}

theorem Represents.unitQ_eq (hr : Represents X D k μ ν ρ E z N C) (h : Regulated X)
    (hk : 0 ≤ Minkowski.dot k k) {u : ℝ} (hu : 0 < u) :
    unitQ X (Minkowski.dot k k) u * vpT k μ ν = I * square ρ E z u +
      shellFactor X k μ ν * square shellMeasure shellWeight (fun p => (shellHeight p : ℂ)) u := by
  have hm := h.hm.ne'
  have hm' : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← hr.square_eq h hk hu, sigma_eq X.e h.hm hu, shellFactor]
  push_cast
  field_simp

theorem Represents.unitQ_deriv (hr : Represents X D k μ ν ρ E z N C) (h : Regulated X)
    (hk : 0 ≤ Minkowski.dot k k) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => unitQ X (Minkowski.dot k k) u * vpT k μ ν) (I * cube ρ E z u +
      shellFactor X k μ ν * cube shellMeasure shellWeight (fun p => (shellHeight p : ℂ)) u) u := by
  refine (((hr.weighs.hasDerivAt hu).const_mul I).add
    ((shell_weighs.hasDerivAt hu).const_mul (shellFactor X k μ ν))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact hr.unitQ_eq h hk hv

/-- The slope of the density is the functional at `-2 / (z + u)³`. -/
theorem Represents.slope_eq (hr : Represents X D k μ ν ρ E z N C) (h : Regulated X)
    (hk : 0 ≤ Minkowski.dot k k) {u : ℝ} (hu : 0 < u)
    (hs : HasDerivAt (fun u => (unitQ X (Minkowski.dot k k) u).re)
      (qSlope X (Minkowski.dot k k) u) u) :
    I * cube ρ E z u = vpT k μ ν * (qSlope X (Minkowski.dot k k) u : ℂ) +
      -shellFactor X k μ ν * cube shellMeasure shellWeight (fun p => (shellHeight p : ℂ)) u := by
  have h1 := (hs.ofReal_comp.mul_const (vpT k μ ν)).congr_of_eventuallyEq
    (f₁ := fun u => unitQ X (Minkowski.dot k k) u * vpT k μ ν) (by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [unitQ_real h hk hv])
  linear_combination (hr.unitQ_deriv h hk hu).unique h1

/-- The functional at the regulated photon with one electron pair. -/
theorem Represents.pairing_eq [SFinite ρ] (hr : Represents X D k μ ν ρ E z N C) (h : Regulated X)
    (hk : 0 ≤ Minkowski.dot k k)
    (hs : ∀ u, 0 < u → HasDerivAt (fun u => (unitQ X (Minkowski.dot k k) u).re)
      (qSlope X (Minkowski.dot k k) u) u)
    (hc : ContinuousOn (qSlope X (Minkowski.dot k k)) (Ioi 0)) {T : ℝ} (hT : 0 < T) :
    I * ∫ w, E w * pairPhoton X (z w) T ∂ρ =
      vpT k μ ν * (innerPairing (qSlope X (Minkowski.dot k k)) (lightSq X) (heavySq X) T : ℂ) +
        -shellFactor X k μ ν * (Solitary.valueShift X T : ℂ) := by
  have ha := lightSq_pos h
  have hb := heavySq_pos h
  have e1 : ∫ w, E w * pairPhoton X (z w) T ∂ρ = pairingC (cube ρ E z) (lightSq X) (heavySq X) T :=
    (hr.weighs.pairing ha hb hT).2
  have e2 := valueShift_eq h hT
  have hc' : ContinuousOn (fun u => (qSlope X (Minkowski.dot k k) u : ℂ)) (Ioi 0) :=
    continuous_ofReal.comp_continuousOn hc
  have l1 := pairingC_linear hr.weighs.continuousOn_cube continuousOn_const I 0 ha hb hT
    (g := fun _ => 0)
  have l2 := pairingC_linear hc' shell_weighs.continuousOn_cube (vpT k μ ν)
    (-shellFactor X k μ ν) ha hb hT
  rw [e1, e2, ← pairingC_ofReal]
  refine Eq.trans ?_ (l1.symm.trans (Eq.trans ?_ l2))
  · rw [zero_mul, add_zero]
  refine pairingC_congr (fun u hu => ?_) ha hb hT
  rw [mul_zero, add_zero]
  exact hr.slope_eq h hk hu (hs u hu)

/-- The pointwise bound at the regulated photon, uniform in the pair mass. -/
theorem Weighs.pair_bound (hw : Weighs ρ E z N C) (h : Regulated X) :
    ∃ B, ∀ T, 1 ≤ T → ∀ w, ‖E w * pairPhoton X (z w) T‖ ≤ B * (‖E w‖ / (1 + N w) ^ 2) := by
  have ha := lightSq_pos h
  have hb := heavySq_pos h
  set m := min (lightSq X) (heavySq X)
  have hm : 0 < m := lt_min ha hb
  set R := C / min 1 m
  refine ⟨((heavySq X + lightSq X) * R) ^ 2 * |C|, fun T hT w => ?_⟩
  have hN := hw.nonneg w
  have hi : 0 ≤ (1 + N w)⁻¹ := by positivity
  have hi1 : (1 + N w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1 := hw.inv_le hm (min_le_left _ _ : m ≤ lightSq X) w
  have h2 := hw.inv_le hm (min_le_right _ _ : m ≤ heavySq X) w
  have h3 : ‖(z w + (T : ℂ))⁻¹‖ ≤ |C| := by
    refine (hw.inv_le one_pos hT w).trans ?_
    rw [min_self, div_one]
    calc C * (1 + N w)⁻¹ ≤ |C| * (1 + N w)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) hi
      _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) hi1
  have h4 : ‖(heavySq X : ℂ) / (z w + (heavySq X : ℂ)) -
      (lightSq X : ℂ) / (z w + (lightSq X : ℂ))‖ ≤
      (heavySq X + lightSq X) * R * (1 + N w)⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, norm_real, norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    calc _ ≤ heavySq X * (R * (1 + N w)⁻¹) + lightSq X * (R * (1 + N w)⁻¹) := by gcongr
      _ = _ := by ring
  change ‖E w * (((heavySq X : ℂ) / (z w + (heavySq X : ℂ)) -
    (lightSq X : ℂ) / (z w + (lightSq X : ℂ))) ^ 2 / (z w + (T : ℂ)))‖ ≤ _
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc _ ≤ ‖E w‖ * (((heavySq X + lightSq X) * R * (1 + N w)⁻¹) ^ 2 * |C|) := by gcongr
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; ring

/-- The functional at the regulated photon is bounded in the pair mass. -/
theorem Weighs.pairing_bounded (hw : Weighs ρ E z N C) (h : Regulated X) :
    ∃ K, ∀ T, 1 ≤ T → ‖∫ w, E w * pairPhoton X (z w) T ∂ρ‖ ≤ K := by
  obtain ⟨B, hB⟩ := hw.pair_bound h
  exact ⟨_, fun T hT => norm_integral_le_of_norm_le (hw.int.const_mul B)
    (Eventually.of_forall (hB T hT))⟩

/-- One nonzero component of the transverse tensor makes the density good. -/
theorem Represents.good [SFinite ρ] (hr : Represents X D k μ ν ρ E z N C) (h : Physical X)
    (hk : 0 ≤ Minkowski.dot k k) (hv : vpT k μ ν ≠ 0) : Good X (Minkowski.dot k k) := by
  have hR := h.toRegulated
  set s := Minkowski.dot k k with hsdef
  let F : ℝ → ℂ := fun u => (I * cube ρ E z u + shellFactor X k μ ν *
    cube shellMeasure shellWeight (fun p => (shellHeight p : ℂ)) u) / vpT k μ ν
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (fun u => (unitQ X s u).re) (F u).re u := by
    have h1 : HasDerivAt (unitQ X s) (F u) u := by
      refine ((hr.unitQ_deriv hR hk hu).div_const (vpT k μ ν)).congr_of_eventuallyEq
        (Eventually.of_forall fun v => ?_)
      exact (mul_div_cancel_right₀ _ hv).symm
    exact reCLM.hasFDerivAt.comp_hasDerivAt u h1
  have hq (u : ℝ) (hu : 0 < u) : qSlope X s u = (F u).re := (hd u hu).deriv
  have hs (u : ℝ) (hu : 0 < u) : HasDerivAt (fun u => (unitQ X s u).re) (qSlope X s u) u :=
    hq u hu ▸ hd u hu
  have hF : ContinuousOn F (Ioi 0) :=
    ((continuousOn_const.mul hr.weighs.continuousOn_cube).add
      (continuousOn_const.mul shell_weighs.continuousOn_cube)).div_const _
  have hc : ContinuousOn (qSlope X s) (Ioi 0) :=
    (continuous_re.comp_continuousOn hF).congr fun u hu => hq u hu
  refine ⟨hs, hc, ?_⟩
  obtain ⟨K, hK⟩ := hr.weighs.pairing_bounded hR
  have i1 := (weight_int hR).norm.mul_const (K / ‖vpT k μ ν‖)
  have i2 := (Solitary.integrable h).2.norm.mul_const (‖shellFactor X k μ ν‖ / ‖vpT k μ ν‖)
  refine (i1.add i2).mono' ((weight_int hR).aestronglyMeasurable.mul
    (aemeasurable_pairing hc (lightSq_pos hR) (heavySq_pos hR))) ?_
  filter_upwards [QFT.Corner.inside] with v hv'
  have hT := supported hv'
  have e := hr.pairing_eq hR hk hs hc (T := mass v) (by linarith)
  have hn : 0 < ‖vpT k μ ν‖ := norm_pos_iff.mpr hv
  have b : ‖innerPairing (qSlope X s) (lightSq X) (heavySq X) (mass v)‖ ≤
      (K + ‖shellFactor X k μ ν‖ * ‖Solitary.valueShift X (mass v)‖) / ‖vpT k μ ν‖ := by
    rw [le_div_iff₀ hn, ← norm_real, ← norm_real, ← norm_mul, ← norm_mul]
    rw [show (innerPairing (qSlope X s) (lightSq X) (heavySq X) (mass v) : ℂ) * vpT k μ ν =
      I * ∫ w, E w * pairPhoton X (z w) (mass v) ∂ρ +
        shellFactor X k μ ν * (Solitary.valueShift X (mass v) : ℂ) by linear_combination -e]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul, norm_I, one_mul]
    exact hK _ (by linarith)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq ?_
  simp only [Pi.add_apply, Solitary.massBand, norm_mul]
  ring

/-- **The graphs of the dressed polarization**: the raw form factor, and a mass insertion. -/
theorem Represents.total_eq [SFinite ρ] (hr : Represents X D k μ ν ρ E z N C) (h : Physical X)
    (hk : 0 ≤ Minkowski.dot k k) (hg : Good X (Minkowski.dot k k)) :
    I * ∫ v, (density X v : ℂ) * ∫ w, E w * pairPhoton X (z w) (mass v) ∂ρ ∂QFT.Corner.μ =
      vpT k μ ν * (rawPol X (Minkowski.dot k k) : ℂ) -
        shellFactor X k μ ν * (massTotal X : ℂ) := by
  have i1 := hg.int.ofReal (𝕜 := ℂ) |>.const_mul (vpT k μ ν)
  have i2 := (Solitary.integrable h).2.ofReal (𝕜 := ℂ) |>.const_mul (-shellFactor X k μ ν)
  have e1 : (rawPol X (Minkowski.dot k k) : ℂ) = _ := integral_ofReal.symm
  have e2 : (massTotal X : ℂ) = _ := integral_ofReal.symm
  rw [e1, e2, sub_eq_add_neg, ← neg_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine Eq.trans ?_ (integral_add i1 i2)
  refine integral_congr_ae ?_
  filter_upwards [QFT.Corner.inside] with v hv
  have e := hr.pairing_eq h.toRegulated hk hg.slope hg.cont (mass_pos hv)
  simp only [Solitary.massBand, RCLike.ofReal_mul, coe_algebraMap]
  linear_combination (density X v : ℂ) * e

/-- **The dressed polarization before the photon condition.** The mass insertions cancel. -/
theorem Represents.limit [SFinite ρ] (hr : Represents X D k μ ν ρ E z N C) (h : Physical X)
    (hD : lower X D) (hk : 0 ≤ Minkowski.dot k k) (hg : Good X (Minkowski.dot k k)) :
    Tendsto (fun ε => dressedPolarization X D ε k μ ν) (𝓝[>] 0)
      (𝓝 (((X.e ^ 2 / (4 * π ^ 2) * rawPol X (Minkowski.dot k k) -
        X.e ^ 6 * (dressedCt X D).d₃ 2 : ℝ) : ℂ) * vpT k μ ν)) := by
  have hk' : -(4 * X.m ^ 2) < Minkowski.dot k k := by nlinarith [pow_pos h.hm 2]
  have ht := (hr.dressed.add (insertion_limit (μ := μ) (ν := ν) h hD hk')).sub_const
    (((X.e ^ 6 * (dressedCt X D).d₃ 2 : ℝ) : ℂ) * vpT k μ ν)
  refine (ht.congr fun ε => (dressed_split X D ε k μ ν).symm).trans (le_of_eq ?_)
  congr 1
  have e := hr.total_eq h hk hg
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_right_comm, e, shellFactor]
  push_cast
  field_simp
  ring

end Functional

/-! ### The photon condition -/

theorem unitQ_zero_eq (X : Params) (h : Regulated X) (s u : ℝ) :
    twoLoopDensity X (s / X.m ^ 2) u =
      16 * π ^ 4 / X.e ^ 4 * ((unitQ X s u).re - (unitQ X 0 u).re) := by
  have hm := (pow_pos h.hm 2).ne'
  rw [twoLoopDensity, mul_div_cancel₀ _ hm, unitQ, unitQ, re_ofReal_mul, re_ofReal_mul, sub_re]
  ring

/-- The regulated value is the raw form factor minus its value on the light cone. -/
theorem regulatedPol_eq (h : Regulated X) {s : ℝ} (h1 : Good X s) (h0 : Good X 0) :
    regulatedPol X (s / X.m ^ 2) =
      16 * π ^ 4 / X.e ^ 4 * (rawPol X s - rawPol X 0) := by
  set c := 16 * π ^ 4 / X.e ^ 4
  have hd (u : ℝ) (hu : 0 < u) :
      densitySlope X (s / X.m ^ 2) u = c * qSlope X s u + -c * qSlope X 0 u := by
    have e : twoLoopDensity X (s / X.m ^ 2) = fun u => c * ((unitQ X s u).re - (unitQ X 0 u).re) :=
      funext (unitQ_zero_eq X h s)
    have hd := ((h1.slope u hu).sub (h0.slope u hu)).const_mul c
    rw [densitySlope, e]
    exact hd.deriv.trans (by ring)
  have hp {T : ℝ} (hT : 0 < T) :
      innerPairing (densitySlope X (s / X.m ^ 2)) (lightSq X) (heavySq X) T =
      c * innerPairing (qSlope X s) (lightSq X) (heavySq X) T -
        c * innerPairing (qSlope X 0) (lightSq X) (heavySq X) T := by
    have l := pairingC_linear (continuous_ofReal.comp_continuousOn h1.cont)
      (continuous_ofReal.comp_continuousOn h0.cont) (c : ℂ) (-c : ℂ) (lightSq_pos h)
      (heavySq_pos h) hT
    have l' := pairingC_congr (f := fun u => (densitySlope X (s / X.m ^ 2) u : ℂ))
      (g := fun u => (c : ℂ) * (ofReal ∘ qSlope X s) u + (-c : ℂ) * (ofReal ∘ qSlope X 0) u)
      (fun u hu => by rw [hd u hu]; push_cast; rfl) (lightSq_pos h) (heavySq_pos h) hT
    have l1 := pairingC_ofReal (qSlope X s) (lightSq X) (heavySq X) T
    have l0 := pairingC_ofReal (qSlope X 0) (lightSq X) (heavySq X) T
    rw [pairingC_ofReal, l] at l'
    change _ = (c : ℂ) * pairingC (fun u => (qSlope X s u : ℂ)) _ _ _ +
      (-c : ℂ) * pairingC (fun u => (qSlope X 0 u : ℂ)) _ _ _ at l'
    rw [l1, l0] at l'
    apply ofReal_injective
    push_cast
    linear_combination l'
  rw [rawPol, rawPol, ← integral_sub h1.int h0.int, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [QFT.Corner.inside] with v hv
  have := hp (mass_pos hv)
  simp only [lightSq, heavySq] at this ⊢
  rw [this]
  ring

theorem vpT_ne (hk : 0 < Minkowski.dot k k) : ∃ μ ν : Fin 4, vpT k μ ν ≠ 0 := by
  by_contra hn
  push Not at hn
  have h (i : Fin 4) : Minkowski.dot k k * Minkowski.metric i i = k i * k i := by
    have := hn i i
    rw [vpT, ofReal_eq_zero] at this
    linarith
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have hd := Minkowski.dot_eq k k
  simp [Minkowski.metric] at h0 h1 h2 h3
  nlinarith [mul_self_nonneg (k 0)]

/-- **The value of the dressed polarization follows from the interface statement.** -/
theorem polarizationValue_of_functional (hf : DressedFunctionalStatement) :
    PolarizationValueStatement := by
  intro X D hX hD k hk μ ν
  have hR := hX.toRegulated
  have h0 : Good X 0 ∧ X.e ^ 6 * (dressedCt X D).d₃ 2 = X.e ^ 2 / (4 * π ^ 2) * rawPol X 0 := by
    obtain ⟨Ω, _, ρ, _, E, z, N, C, hr⟩ := hf X D hX hD nullVec (.inr rfl) 0 1
    have hz : 0 ≤ Minkowski.dot nullVec nullVec := dot_nullVec.ge
    have hv := GradedProof.RPi4.vpT_nullVec_zero_one
    have hg := hr.good hX hz (by rw [hv]; norm_num)
    have hl := tendsto_nhds_unique (hr.limit hX hD hz hg) (dressed_null hX hD dot_nullVec)
    rw [hv, dot_nullVec] at hl
    rw [dot_nullVec] at hg
    refine ⟨hg, ?_⟩
    have : ((X.e ^ 2 / (4 * π ^ 2) * rawPol X 0 - X.e ^ 6 * (dressedCt X D).d₃ 2 : ℝ) : ℂ) = 0 := by
      linear_combination -hl
    linarith [ofReal_eq_zero.mp this]
  have h1 : Good X (Minkowski.dot k k) := by
    obtain ⟨α, β, hv⟩ := vpT_ne hk
    obtain ⟨Ω, _, ρ, _, E, z, N, C, hr⟩ := hf X D hX hD k (.inl hk) α β
    exact hr.good hX hk.le hv
  obtain ⟨Ω, _, ρ, _, E, z, N, C, hr⟩ := hf X D hX hD k (.inl hk) μ ν
  refine (hr.limit hX hD hk.le h1).trans (le_of_eq ?_)
  have he := hR.he
  have hp := Real.pi_ne_zero
  have e : X.e ^ 2 / (4 * π ^ 2) * rawPol X (Minkowski.dot k k) - X.e ^ 6 * (dressedCt X D).d₃ 2 =
      X.e ^ 6 / (64 * π ^ 6) * regulatedPol X (Minkowski.dot k k / X.m ^ 2) := by
    rw [h0.2, regulatedPol_eq hR h1 h0.1]
    field_simp
    ring
  rw [e, TwoLoop.VPHalfAtAssembly.vpT, zero_mul, add_zero, vpT]

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
