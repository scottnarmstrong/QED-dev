/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDecayBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-! # Heavy-mass decay of an integral with even mass insertions

The mass enters through an even power and through a denominator which is affine in the
squared mass. Absorbing the insertions in the denominator gives one mass-independent bound
for the integrand and for its scaled derivative.
-/

public section

open MeasureTheory Filter Topology

namespace QED.ChainProof.SetDDecay

/-- The scalar mass dependence of a kernel with `2 k` insertions and `p` denominators. -/
@[expose] noncomputable def heavyFactor (k p : ℕ) (b c M : ℝ) : ℝ :=
  M ^ (2 * k) * ((b + M ^ 2 * c) ^ p)⁻¹

/-- The logarithmic mass derivative of the scalar factor. -/
@[expose] noncomputable def heavyLogDeriv (k p : ℕ) (b c M : ℝ) : ℝ :=
  2 * k - 2 * p * (M ^ 2 * c / (b + M ^ 2 * c))

private theorem heavy_den_pos {b c M : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hM : 0 < M) :
    0 < b + M ^ 2 * c :=
  add_pos_of_nonneg_of_pos hb (mul_pos (pow_pos hM 2) hc)

private theorem heavyFactor_hasDerivAt (k p : ℕ) {b c M : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hM : 0 < M) :
    HasDerivAt (heavyFactor k p b c) (heavyFactor k p b c M / M * heavyLogDeriv k p b c M) M := by
  have hd := heavy_den_pos hb hc hM
  have h₁ : HasDerivAt (fun t : ℝ => t ^ (2 * k)) (2 * k * M ^ (2 * k) / M) M := by
    have h := hasDerivAt_pow (2 * k) M
    convert h using 1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have he : M ^ (2 * k) = M ^ (2 * k - 1) * M := by
        rw [← pow_succ]
        congr 1
        omega
      rw [he]
      push_cast
      field_simp
  have h₂ : HasDerivAt (fun t : ℝ => b + t ^ 2 * c) (2 * M * c) M := by
    simpa using ((hasDerivAt_pow 2 M).mul_const c).const_add b
  have h₃ : HasDerivAt (fun t : ℝ => ((b + t ^ 2 * c) ^ p)⁻¹)
      (-(p * (2 * M * c)) * ((b + M ^ 2 * c) ^ p)⁻¹ / (b + M ^ 2 * c)) M := by
    have h := (h₂.pow p).inv (pow_ne_zero p hd.ne')
    convert h using 1
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have he : (b + M ^ 2 * c) ^ p = (b + M ^ 2 * c) ^ (p - 1) * (b + M ^ 2 * c) := by
        rw [← pow_succ]
        congr 1
        omega
      simp only [Pi.pow_apply]
      rw [he]
      field_simp
  refine (h₁.mul h₃).congr_deriv ?_
  unfold heavyFactor heavyLogDeriv
  field_simp
  ring

private theorem heavyFactor_nonneg (k p : ℕ) {b c M : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hM : 0 < M) : 0 ≤ heavyFactor k p b c M :=
  mul_nonneg (pow_nonneg hM.le _) (inv_nonneg.mpr (pow_nonneg (heavy_den_pos hb hc hM).le _))

private theorem heavyFactor_le (k p : ℕ) (hk : k ≤ p) {b c M : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hM : 0 < M) :
    heavyFactor k p b c M ≤ (c ^ k)⁻¹ * ((b + M ^ 2 * c) ^ (p - k))⁻¹ := by
  have hd := heavy_den_pos hb hc hM
  have hle : M ^ (2 * k) * c ^ k ≤ (b + M ^ 2 * c) ^ k := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hb) k
  have hp : (b + M ^ 2 * c) ^ p = (b + M ^ 2 * c) ^ k * (b + M ^ 2 * c) ^ (p - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  unfold heavyFactor
  rw [hp, mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hd k), inv_mul_eq_div, le_div_iff₀ (pow_pos hc k)]
  exact hle

private theorem heavyFactor_le_ref (k p : ℕ) (hk : k ≤ p) {b c m M : ℝ} (hb : 0 ≤ b)
    (hc : 0 < c) (hm : 0 < m) (hM : m ≤ M) :
    heavyFactor k p b c M ≤ (c ^ k)⁻¹ * ((b + m ^ 2 * c) ^ (p - k))⁻¹ := by
  refine (heavyFactor_le k p hk hb hc (hm.trans_le hM)).trans ?_
  have hd := heavy_den_pos hb hc hm
  gcongr

private theorem abs_heavyLogDeriv_le (k p : ℕ) {b c M : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hM : 0 < M) : |heavyLogDeriv k p b c M| ≤ 2 * k + 2 * p := by
  have hd := heavy_den_pos hb hc hM
  have h₀ : 0 ≤ M ^ 2 * c / (b + M ^ 2 * c) := by positivity
  have h₁ : M ^ 2 * c / (b + M ^ 2 * c) ≤ 1 :=
    (div_le_one hd).mpr (le_add_of_nonneg_left hb)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hp : (0 : ℝ) ≤ p := p.cast_nonneg
  unfold heavyLogDeriv
  rw [abs_le]
  constructor <;> nlinarith

private theorem heavyFactor_tendsto (k p : ℕ) (hk : k < p) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    Tendsto (heavyFactor k p b c) atTop (𝓝 0) := by
  have hd : Tendsto (fun M : ℝ => b + M ^ 2 * c) atTop atTop :=
    tendsto_atTop_add_const_left _ b ((tendsto_pow_atTop two_ne_zero).atTop_mul_const hc)
  have hh := (((tendsto_pow_atTop (Nat.sub_pos_of_lt hk).ne').comp hd).inv_tendsto_atTop).const_mul
    (c ^ k)⁻¹
  rw [mul_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · exact (eventually_gt_atTop 0).mono fun M hM => heavyFactor_nonneg k p hb hc hM
  · exact (eventually_gt_atTop 0).mono fun M hM => heavyFactor_le k p hk.le hb hc hM

/-- One integrable bound at a reference mass implies decay of the integral and of its
scaled mass derivative. -/
theorem heavyDecay_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → ℂ} {b c : X → ℝ} (k p : ℕ) (hk : k < p) {m : ℝ} (hm : 0 < m)
    (hA : AEStronglyMeasurable A μ) (hbm : AEMeasurable b μ) (hcm : AEMeasurable c μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ b x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hG : Integrable (fun x => (c x ^ k)⁻¹ * ((b x + m ^ 2 * c x) ^ (p - k))⁻¹ * ‖A x‖) μ) :
    HeavyDecay (fun M => ∫ x, (heavyFactor k p (b x) (c x) M : ℂ) * A x ∂μ) := by
  let G (x : X) := (c x ^ k)⁻¹ * ((b x + m ^ 2 * c x) ^ (p - k))⁻¹ * ‖A x‖
  let L : ℝ := 2 * k + 2 * p
  have hL : 0 ≤ L := by positivity
  let f (M : ℝ) (x : X) : ℂ := (heavyFactor k p (b x) (c x) M : ℂ) * A x
  let f' (M : ℝ) (x : X) : ℂ :=
    ((heavyFactor k p (b x) (c x) M / M * heavyLogDeriv k p (b x) (c x) M : ℝ) : ℂ) * A x
  have hdm (M : ℝ) : AEMeasurable (fun x => b x + M ^ 2 * c x) μ := hbm.add (hcm.const_mul _)
  have hhm (M : ℝ) : AEMeasurable (fun x => heavyFactor k p (b x) (c x) M) μ :=
    ((hdm M).pow_const p).inv.const_mul _
  have hlm (M : ℝ) : AEMeasurable (fun x => heavyLogDeriv k p (b x) (c x) M) μ :=
    (((hcm.const_mul _).div (hdm M)).const_mul _).const_sub _
  have hfm (M : ℝ) : AEStronglyMeasurable (f M) μ :=
    (Complex.measurable_ofReal.comp_aemeasurable (hhm M)).aestronglyMeasurable.mul hA
  have hfm' (M : ℝ) : AEStronglyMeasurable (f' M) μ :=
    (Complex.measurable_ofReal.comp_aemeasurable
      (((hhm M).div_const M).mul (hlm M))).aestronglyMeasurable.mul hA
  have hfb (M : ℝ) (hM : m ≤ M) : ∀ᵐ x ∂μ, ‖f M x‖ ≤ G x := by
    filter_upwards [hb, hc] with x hx hy
    have hp := hm.trans_le hM
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heavyFactor_nonneg k p hx hy hp)]
    exact mul_le_mul_of_nonneg_right (heavyFactor_le_ref k p hk.le hx hy hm hM) (norm_nonneg _)
  have hsb (M : ℝ) (hM : m ≤ M) {x : X} (hx : 0 ≤ b x) (hy : 0 < c x) :
      ‖M • f' M x‖ ≤ L * G x := by
    have hp := hm.trans_le hM
    have he : M • f' M x =
        ((heavyFactor k p (b x) (c x) M * heavyLogDeriv k p (b x) (c x) M : ℝ) : ℂ) * A x := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      field_simp
    rw [he, norm_mul, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg (heavyFactor_nonneg k p hx hy hp), Real.norm_eq_abs]
    have h₁ := heavyFactor_le_ref k p hk.le hx hy hm hM
    have h₂ := abs_heavyLogDeriv_le k p hx hy hp
    have h₀ := heavyFactor_nonneg k p hx hy hp
    calc
      _ ≤ ((c x ^ k)⁻¹ * ((b x + m ^ 2 * c x) ^ (p - k))⁻¹ * L) * ‖A x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (abs_nonneg _) (h₀.trans h₁)) (norm_nonneg _)
      _ = _ := by ring
  have hzero {g : ℝ → X → ℂ} (hlim : ∀ᵐ x ∂μ, Tendsto (fun M => g M x) atTop (𝓝 0))
      (hgm : ∀ M, AEStronglyMeasurable (g M) μ) (K : ℝ)
      (hgb : ∀ M, m ≤ M → ∀ᵐ x ∂μ, ‖g M x‖ ≤ K * G x) :
      Tendsto (fun M => ∫ x, g M x ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (fun x => K * G x)
      (Eventually.of_forall hgm) ((eventually_ge_atTop m).mono hgb) (hG.const_mul K) hlim
    simpa only [integral_zero] using hh
  refine ⟨?_, fun M => ∫ x, f' M x ∂μ, ?_, ?_⟩
  · refine hzero ?_ hfm 1 fun M hM => (hfb M hM).mono fun x hx => by rwa [one_mul]
    filter_upwards [hb, hc] with x hx hy
    have hh := (Complex.continuous_ofReal.tendsto 0).comp (heavyFactor_tendsto k p hk hx hy)
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using hh.mul_const (A x)
  · filter_upwards [eventually_gt_atTop m] with M hM
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f')
      (bound := fun x => m⁻¹ * (L * G x)) (s := Set.Ioi m) (Ioi_mem_nhds hM)
      (Eventually.of_forall hfm) (hG.mono' (hfm M) (hfb M hM.le)) (hfm' M) ?_
      ((hG.const_mul L).const_mul _) ?_).2
    · filter_upwards [hb, hc] with x hx hy t ht
      have hp : 0 < t := hm.trans ht
      have hh := hsb t (le_of_lt ht) hx hy
      rw [norm_smul, Real.norm_of_nonneg hp.le] at hh
      rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_of_lt ht) (norm_nonneg _)).trans hh
    · filter_upwards [hb, hc] with x hx hy t ht
      exact (heavyFactor_hasDerivAt k p hx hy (hm.trans ht)).ofReal_comp.mul_const (A x)
  · simp_rw [← integral_smul]
    refine hzero ?_ (fun M => (hfm' M).const_smul M) L fun M hM => ?_
    · filter_upwards [hb, hc] with x hx hy
      have hh := ((heavyFactor_tendsto k p hk hx hy).mul_const (L * ‖A x‖))
      rw [zero_mul] at hh
      refine squeeze_zero_norm' ?_ hh
      filter_upwards [eventually_gt_atTop 0] with M hM
      have he : M • f' M x =
          ((heavyFactor k p (b x) (c x) M * heavyLogDeriv k p (b x) (c x) M : ℝ) : ℂ) * A x := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        field_simp
      rw [he, norm_mul, Complex.norm_real, norm_mul,
        Real.norm_of_nonneg (heavyFactor_nonneg k p hx hy hM), Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (abs_heavyLogDeriv_le k p hx hy hM) (norm_nonneg _)) (heavyFactor_nonneg k p hx hy hM)
    · filter_upwards [hb, hc] with x hx hy
      exact hsb M hM hx hy

end QED.ChainProof.SetDDecay

end
