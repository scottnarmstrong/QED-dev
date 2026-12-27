/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Chebyshev series of a function holomorphic in an ellipse

* `joukowski`: the map `w ↦ (w + w⁻¹) / 2`.
* `ellipse ρ`: the closed ellipse with foci `±1` and semiaxes `(ρ ± ρ⁻¹) / 2`, as the image of the
  annulus `ρ⁻¹ ≤ |w| ≤ ρ`.
* `Holomorphic`: continuous in the closed ellipse and holomorphic in the open one.
* `ellipse_axes`, `square_mem_ellipse`: the inequality of the ellipse, and its image under
  `z ↦ 2 z ^ 2 - 1`.
* `chebyshev_series`: a function which is `Holomorphic` in the ellipse and at most `B` on its
  boundary has on `[-1, 1]` a Chebyshev series, whose coefficients are at most `B ρ ^ (-|n|)`.
  The sum is over all integers `n`, and the polynomials with the indices `n` and `-n` are the same.
-/

@[expose] public section

open MeasureTheory Set Metric Complex
open scoped Real
namespace QED.Quadrature.Ellipse
noncomputable section

/-- The map from the annulus to the ellipse. -/
def joukowski (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- The closed ellipse with foci `±1` and semiaxes `(ρ ± ρ⁻¹) / 2`. -/
def ellipse (ρ : ℝ) : Set ℂ := joukowski '' {w | ρ⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ}

/-- The image of the open annulus `ρ⁻¹ < |w| < ρ`, which is the open ellipse. -/
def openEllipse (ρ : ℝ) : Set ℂ := joukowski '' {w | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}

/-- The function is continuous in the closed ellipse and holomorphic in the open one. -/
structure Holomorphic (f : ℂ → ℂ) (ρ : ℝ) : Prop where
  cont : ContinuousOn f (ellipse ρ)
  diff : DifferentiableOn ℂ f (openEllipse ρ)

theorem joukowski_inv (w : ℂ) : joukowski w⁻¹ = joukowski w := by
  rw [joukowski, joukowski, inv_inv, add_comm]

theorem joukowski_exp (θ : ℝ) : joukowski (cexp (θ * I)) = Real.cos θ := by
  rw [joukowski, ← Complex.exp_neg, ofReal_cos, Complex.cos, neg_mul]

/-- The points of the ellipse satisfy the inequality with the two semiaxes. -/
theorem ellipse_axes {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} (hz : z ∈ ellipse ρ) :
    (z.re / ((ρ + ρ⁻¹) / 2)) ^ 2 + (z.im / ((ρ - ρ⁻¹) / 2)) ^ 2 ≤ 1 := by
  obtain ⟨w, ⟨h₁, h₂⟩, rfl⟩ := hz
  have hρ₀ : 0 < ρ := by linarith
  have hi : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have ht : 0 < ‖w‖ := (inv_pos.mpr hρ₀).trans_le h₁
  set t := ‖w‖ with htd
  have hw : w = t * cexp (w.arg * I) := (norm_mul_exp_arg_mul_I w).symm
  set θ := w.arg
  have e : joukowski w = ⟨(t + t⁻¹) / 2 * Real.cos θ, (t - t⁻¹) / 2 * Real.sin θ⟩ := by
    have h : cexp (θ * I) = ⟨Real.cos θ, Real.sin θ⟩ := by
      rw [exp_mul_I]; apply Complex.ext <;> simp [← ofReal_cos, ← ofReal_sin]
    have h' : (cexp (θ * I))⁻¹ = ⟨Real.cos θ, -Real.sin θ⟩ := by
      rw [← Complex.exp_neg, ← neg_mul, ← ofReal_neg, exp_mul_I]
      apply Complex.ext <;> simp [← ofReal_cos, ← ofReal_sin]
    rw [joukowski, hw, mul_inv, h', h, ← ofReal_inv]
    generalize t⁻¹ = u
    apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
  have ti : t⁻¹ ≤ ρ := by rw [inv_le_comm₀ ht hρ₀]; exact h₁
  have tt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have rr : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ₀.ne'
  have it : 0 < t⁻¹ := inv_pos.mpr ht
  have ir : 0 < ρ⁻¹ := inv_pos.mpr hρ₀
  have a₁ : t + t⁻¹ ≤ ρ + ρ⁻¹ := by
    have : 0 ≤ (ρ - t) * (ρ - t⁻¹) := mul_nonneg (by linarith) (by linarith)
    have h : ρ * (t + t⁻¹) ≤ ρ * (ρ + ρ⁻¹) := by nlinarith
    exact le_of_mul_le_mul_left h hρ₀
  have b₁ : 0 < (ρ + ρ⁻¹) / 2 := by positivity
  have b₂ : 0 < (ρ - ρ⁻¹) / 2 := by linarith
  have q₁ : ((t + t⁻¹) / 2 / ((ρ + ρ⁻¹) / 2)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff₀ (by positivity), div_le_one b₁]; linarith
  have q₂ : ((t - t⁻¹) / 2 / ((ρ - ρ⁻¹) / 2)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    have : (t + t⁻¹) ^ 2 ≤ (ρ + ρ⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) a₁ 2
    nlinarith
  rw [e]
  simp only
  calc ((t + t⁻¹) / 2 * Real.cos θ / ((ρ + ρ⁻¹) / 2)) ^ 2 +
        ((t - t⁻¹) / 2 * Real.sin θ / ((ρ - ρ⁻¹) / 2)) ^ 2
      = ((t + t⁻¹) / 2 / ((ρ + ρ⁻¹) / 2)) ^ 2 * Real.cos θ ^ 2 +
        ((t - t⁻¹) / 2 / ((ρ - ρ⁻¹) / 2)) ^ 2 * Real.sin θ ^ 2 := by ring
    _ ≤ 1 * Real.cos θ ^ 2 + 1 * Real.sin θ ^ 2 := by gcongr
    _ = 1 := by rw [one_mul, one_mul, Real.cos_sq_add_sin_sq]

/-- The map `z ↦ 2 z ^ 2 - 1` takes the ellipse with the parameter `ρ` to the one with `ρ ^ 2`. -/
theorem square_mem_ellipse {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ ellipse ρ) :
    2 * z ^ 2 - 1 ∈ ellipse (ρ ^ 2) := by
  obtain ⟨w, ⟨h₁, h₂⟩, rfl⟩ := hz
  have hw : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hρ).trans_le h₁)
  refine ⟨w ^ 2, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_pow, ← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hρ).le h₁ 2
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  · rw [joukowski, joukowski]; field_simp; ring

/-- The segment `[-1, 1]` lies in the ellipse. -/
theorem segment_mem_ellipse {ρ : ℝ} (hρ : 1 ≤ ρ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ ellipse ρ :=
  ⟨cexp (Real.arccos x * I), by simpa [norm_exp_ofReal_mul_I] using ⟨inv_le_one_of_one_le₀ hρ, hρ⟩,
    by rw [joukowski_exp, Real.cos_arccos hx.1 hx.2]⟩

/-! ### Circles -/

/-- The mean of a function over a circle about `0` does not depend on the radius. -/
theorem circle_mean {F : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h : ContinuousOn F {w | r ≤ ‖w‖ ∧ ‖w‖ ≤ R})
    (h' : DifferentiableOn ℂ F {w | r < ‖w‖ ∧ ‖w‖ < R}) :
    ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 R θ) = ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 r θ) := by
  have mean {t : ℝ} (ht : 0 < t) : (∮ z in C(0, t), (z - 0)⁻¹ • F z) =
      I * ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 t θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h₀ : circleMap 0 t θ ≠ 0 := circleMap_ne_center ht.ne'
    simp only [deriv_circleMap, sub_zero, smul_eq_mul]
    field_simp
  have key := circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := 0) hr hR (f := F) countable_empty
    (h.mono fun z hz => ⟨by simpa using hz.2, by simpa using hz.1⟩)
    fun z hz => (h' z ?_).differentiableAt ?_
  · rw [mean hr, mean (hr.trans_le hR)] at key
    exact mul_left_cancel₀ I_ne_zero key
  · have h₁ : ‖z‖ < R := by simpa using hz.1.1
    have h₂ : r < ‖z‖ := by simpa using hz.1.2
    exact ⟨h₂, h₁⟩
  · have h₁ : ‖z‖ < R := by simpa using hz.1.1
    have h₂ : r < ‖z‖ := by simpa using hz.1.2
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h₂, h₁⟩

/-! ### The series -/

instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {f : ℂ → ℂ} {ρ B : ℝ}

theorem continuous_annulus (h : Holomorphic f ρ) (hρ : 0 < ρ) (n : ℤ) :
    ContinuousOn (fun w => w ^ n * f (joukowski w)) {w | ρ⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ} := by
  have h₀ {w : ℂ} (hw : w ∈ {w : ℂ | ρ⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ}) : w ≠ 0 :=
    norm_pos_iff.mp ((inv_pos.mpr hρ).trans_le hw.1)
  refine ContinuousOn.mul (fun w hw => ?_) (h.cont.comp (fun w hw => ?_) fun w hw => ⟨w, hw, rfl⟩)
  · exact (differentiableAt_zpow.mpr (Or.inl (h₀ hw))).continuousAt.continuousWithinAt
  · exact ((differentiableAt_id.add (differentiableAt_inv (h₀ hw))).div_const
      2).continuousAt.continuousWithinAt

theorem differentiable_annulus (h : Holomorphic f ρ) (hρ : 0 < ρ) (n : ℤ) :
    DifferentiableOn ℂ (fun w => w ^ n * f (joukowski w)) {w | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ} := by
  have h₀ {w : ℂ} (hw : w ∈ {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}) : w ≠ 0 :=
    norm_pos_iff.mp ((inv_pos.mpr hρ).trans hw.1)
  refine DifferentiableOn.mul (fun w hw => ?_)
    (h.diff.comp (fun w hw => ?_) fun w hw => ⟨w, hw, rfl⟩)
  · exact (differentiableAt_zpow.mpr (Or.inl (h₀ hw))).differentiableWithinAt
  · exact ((differentiableAt_id.add (differentiableAt_inv (h₀ hw))).div_const
      2).differentiableWithinAt

/-- The function on the circle. -/
def lifted (f : ℂ → ℂ) (x : AddCircle (2 * π)) : ℂ := f (joukowski (AddCircle.toCircle x : ℂ))

theorem lifted_coe (f : ℂ → ℂ) (θ : ℝ) : lifted f θ = f (Real.cos θ) := by
  have : ((AddCircle.toCircle (θ : AddCircle (2 * π)) : Circle) : ℂ) = cexp (θ * I) := by
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
  rw [lifted, this, joukowski_exp]

theorem lifted_continuous (h : Holomorphic f ρ) (hρ : 1 ≤ ρ) :
    Continuous (lifted f) := by
  refine h.cont.comp_continuous ?_ fun x => ⟨_, ?_, rfl⟩
  · have c : Continuous fun x : AddCircle (2 * π) => (AddCircle.toCircle x : ℂ) :=
      continuous_subtype_val.comp AddCircle.continuous_toCircle
    exact (c.add (c.inv₀ fun x => Circle.coe_ne_zero _)).div_const 2
  · simpa using ⟨inv_le_one_of_one_le₀ hρ, hρ⟩

/-- **The coefficients decay geometrically.** -/
theorem coefficient_bound (h : Holomorphic f ρ) (hρ : 1 ≤ ρ)
    (hB : ∀ w : ℂ, ‖w‖ = ρ → ‖f (joukowski w)‖ ≤ B) (n : ℤ) :
    ‖fourierCoeff (lifted f) n‖ ≤ B * ρ⁻¹ ^ n.natAbs := by
  have hρ₀ : 0 < ρ := by linarith
  have hi : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have hc := continuous_annulus h hρ₀ (-n)
  have hd := differentiable_annulus h hρ₀ (-n)
  have e : fourierCoeff (lifted f) n = (1 / (2 * π) : ℝ) •
      ∫ θ in (0 : ℝ)..2 * π, circleMap 0 1 θ ^ (-n) * f (joukowski (circleMap 0 1 θ)) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [smul_eq_mul]
    rw [lifted_coe, fourier_coe_apply, circleMap, zero_add, ofReal_one, one_mul, joukowski_exp,
      ← Complex.exp_int_mul]
    congr 2
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  obtain ⟨R, hR, hb⟩ : ∃ R : ℝ, (∫ θ in (0 : ℝ)..2 * π, circleMap 0 1 θ ^ (-n) *
      f (joukowski (circleMap 0 1 θ))) = (∫ θ in (0 : ℝ)..2 * π, circleMap 0 R θ ^ (-n) *
        f (joukowski (circleMap 0 R θ))) ∧
      ∀ θ, ‖circleMap 0 R θ ^ (-n) * f (joukowski (circleMap 0 R θ))‖ ≤ B * ρ⁻¹ ^ n.natAbs := by
    have norm_map {t : ℝ} (ht : 0 < t) (θ : ℝ) : ‖circleMap 0 t θ‖ = t := by
      rw [norm_circleMap_zero, abs_of_pos ht]
    rcases le_total 0 n with hn | hn
    · refine ⟨ρ, (circle_mean one_pos hρ (hc.mono fun w hw => ⟨hi.trans hw.1, hw.2⟩)
        (hd.mono fun w hw => ⟨hi.trans_lt hw.1, hw.2⟩)).symm,
        fun θ => ?_⟩
      rw [norm_mul, norm_zpow, norm_map hρ₀, mul_comm]
      refine mul_le_mul (hB _ (norm_map hρ₀ θ)) (le_of_eq ?_) (by positivity)
        ((norm_nonneg _).trans (hB _ (norm_map hρ₀ θ)))
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp
    · refine ⟨ρ⁻¹, circle_mean (inv_pos.mpr hρ₀) hi (hc.mono fun w hw => ⟨hw.1, hw.2.trans hρ⟩)
        (hd.mono fun w hw => ⟨hw.1, hw.2.trans_le hρ⟩),
        fun θ => ?_⟩
      have hB' : ‖f (joukowski (circleMap 0 ρ⁻¹ θ))‖ ≤ B := by
        rw [← joukowski_inv]
        refine hB _ ?_
        rw [norm_inv, norm_map (inv_pos.mpr hρ₀), inv_inv]
      rw [norm_mul, norm_zpow, norm_map (inv_pos.mpr hρ₀), mul_comm]
      refine mul_le_mul hB' (le_of_eq ?_) (by positivity) ((norm_nonneg _).trans hB')
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn)
      rw [← Int.natAbs_neg, hm]
      simp
  rw [e, hR, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (f := fun θ => circleMap 0 R θ ^ (-n) * f (joukowski (circleMap 0 R θ)))
    (C := B * ρ⁻¹ ^ n.natAbs) fun θ _ => hb θ
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at this
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem hasSum_natAbs {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
  have h := hasSum_geometric_of_lt_one h₀ h₁
  refine HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => r ^ n.natAbs) (by simpa using h) ?_
  refine (h.mul_left r).congr_fun fun n => ?_
  have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
  rw [this, pow_succ, mul_comm]

/-- **The Chebyshev series.** -/
theorem chebyshev_series (hρ : 1 < ρ) (h : Holomorphic f ρ)
    (hB : ∀ w : ℂ, ‖w‖ = ρ → ‖f (joukowski w)‖ ≤ B) : ∃ c : ℤ → ℂ,
      (∀ n, ‖c n‖ ≤ B * ρ⁻¹ ^ n.natAbs) ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
        HasSum (fun n : ℤ => c n * ((Polynomial.Chebyshev.T ℝ n).eval x : ℝ)) (f x) := by
  have hb := coefficient_bound h hρ.le hB
  refine ⟨fourierCoeff (lifted f), hb, fun x hx => ?_⟩
  have hs : Summable (fourierCoeff (lifted f)) := Summable.of_norm_bounded
    ((hasSum_natAbs (by positivity) (inv_lt_one_of_one_lt₀ hρ)).summable.mul_left B) hb
  let F : C(AddCircle (2 * π), ℂ) := ⟨lifted f, lifted_continuous h hρ.le⟩
  have point (θ : ℝ) := has_pointwise_sum_fourier_series_of_summable (f := F) hs (θ : AddCircle _)
  set θ := Real.arccos x
  have hθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have p₁ := point θ
  have p₂ := point (-θ)
  have v₁ : F (θ : AddCircle (2 * π)) = f x := by
    change lifted f _ = _
    rw [lifted_coe, hθ]
  have v₂ : F ((-θ : ℝ) : AddCircle (2 * π)) = f x := by
    change lifted f _ = _
    rw [lifted_coe, Real.cos_neg, hθ]
  rw [v₁] at p₁
  rw [v₂] at p₂
  have p := (p₁.add p₂).div_const 2
  rw [add_self_div_two] at p
  refine p.congr_fun fun n => ?_
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have u (t : ℝ) : (fourier n (t : AddCircle (2 * π)) : ℂ) = cexp ((n * t : ℂ) * I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  rw [← hθ, Polynomial.Chebyshev.T_real_cos, u, u]
  push_cast
  rw [Complex.cos]
  simp only [smul_eq_mul, mul_neg, neg_mul]
  change _ = (fourierCoeff (lifted f) n * _ + fourierCoeff (lifted f) n * _) / 2
  ring

end
end QED.Quadrature.Ellipse
end
