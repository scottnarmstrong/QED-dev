/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.X1DCt
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Limits `ε → 0⁺` near a point, differentiable at the point

`SmoothLim F y₀` is `QED.GradedProof.X1D.OffLim F y₀` with differentiability of the limit at `y₀` in
place of continuity. `exists_tendsto_diff` and `smoothLim_of_kinds` are the corresponding forms of
`X1D.exists_tendsto_cont` and `X1D.offLim_of_kinds`, with the same hypotheses.

The step beyond `X1D` is `differentiableAt_integral_poly_div`: for families `A(x, ·)`, `V(x, ·)`
polynomial in the momenta, `∫ A(x, y) / V(x, y)ᴺ` is a finite sum of
`w_κ(y) ∫ A(x, y_κ) / V(x, y)ᴺ`, and `V(x, y) = ∑ w_λ(y) V(x, y_λ)` is linear in
the weights with bounded coefficients, so that one differentiates under the integral
sign in the weights (`differentiableAt_integral_linear_pow`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace QED.ChainProof.SetECtSmooth

open QED.Integration.TwoLoop QED.TwoLoop.ClassLimit
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.TwoLoop.Bridge (IsLoopPoly propDenom)
open QED.TwoLoop.PauliZeroLimit (paramNum paramIntegrand_zero_eq integrableOn_paramNum lbasis)
open QED.TwoLoop.LimitCovariance (qsum eval_qsum paramIntegrand_qsum)
open QED.TwoLoop.CountertermLimit
open QED.GradedProof.X1D

/-! ### The predicate -/

section Predicate

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `F ε y` has an `ε → 0⁺` limit `G y` at every `y` near `y₀`, and `G` is differentiable at
`y₀`. -/
def SmoothLim (F : ℝ → Y → ℂ) (y₀ : Y) : Prop :=
  ∃ G : Y → ℂ, (∀ᶠ y in 𝓝 y₀, Tendsto (fun ε => F ε y) (𝓝[>] 0) (𝓝 (G y))) ∧
    DifferentiableAt ℝ G y₀

namespace SmoothLim

variable {F H : ℝ → Y → ℂ} {y₀ : Y}

theorem add (hF : SmoothLim F y₀) (hH : SmoothLim H y₀) :
    SmoothLim (fun ε y => F ε y + H ε y) y₀ := by
  obtain ⟨G, hG, hGd⟩ := hF
  obtain ⟨K, hK, hKd⟩ := hH
  exact ⟨fun y => G y + K y, by filter_upwards [hG, hK] with y h1 h2 using h1.add h2, hGd.add hKd⟩

/-- Multiplication by a factor `b ε → b₀` independent of `y`. -/
theorem mul_left {b : ℝ → ℂ} {b₀ : ℂ} (hb : Tendsto b (𝓝[>] 0) (𝓝 b₀)) (hF : SmoothLim F y₀) :
    SmoothLim (fun ε y => b ε * F ε y) y₀ := by
  obtain ⟨G, hG, hGd⟩ := hF
  exact ⟨fun y => b₀ * G y, by filter_upwards [hG] with y h using hb.mul h, hGd.const_mul b₀⟩

theorem const_mul (a : ℂ) (hF : SmoothLim F y₀) : SmoothLim (fun ε y => a * F ε y) y₀ :=
  mul_left tendsto_const_nhds hF

/-- Equality for `ε > 0`, at every `y`. -/
theorem congr (hF : SmoothLim F y₀) (he : ∀ y, ∀ ε, 0 < ε → F ε y = H ε y) : SmoothLim H y₀ := by
  obtain ⟨G, hG, hGd⟩ := hF
  refine ⟨G, ?_, hGd⟩
  filter_upwards [hG] with y h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact he y ε hε

end SmoothLim

end Predicate

/-! ### Differentiation under the integral sign -/

section Integral

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}

/-- **`w ↦ ∫ a(x) / (∑ w_k v_k(x))ᴺ` is differentiable** where the sum is bounded below, for `a`
integrable and `v_k` bounded. -/
theorem differentiableAt_integral_linear_pow {K : Type*} [Fintype K] {N : ℕ} {a : ι → ℂ}
    {v : K → ι → ℂ} (ha : Integrable a μ) (hvm : ∀ k, AEStronglyMeasurable (v k) μ) {B : ℝ}
    (hB : ∀ k, ∀ᵐ x ∂μ, ‖v k x‖ ≤ B) {w₀ : K → ℂ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ᵐ x ∂μ, c ≤ ‖∑ k, w₀ k * v k x‖) :
    DifferentiableAt ℝ (fun w : K → ℂ => ∫ x, a x * ((∑ k, w k * v k x) ^ N)⁻¹ ∂μ) w₀ := by
  classical
  have hBae : ∀ᵐ x ∂μ, ∀ k, ‖v k x‖ ≤ B := ae_all_iff.mpr hB
  set S : ℝ := Fintype.card K * |B| with hS
  have hS0 : 0 ≤ S := by positivity
  set δ : ℝ := c / (2 * (S + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδS : δ * S ≤ c / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the linear form of the weights
  let ℓ : ι → (K → ℂ) →L[ℝ] ℂ := fun x =>
    ∑ k, (v k x) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℂ) k)
  have hℓ : ∀ x w, ℓ x w = ∑ k, w k * v k x := fun x w => by
    simp [ℓ, mul_comm]
  have hℓn : ∀ x, (∀ k, ‖v k x‖ ≤ B) → ‖ℓ x‖ ≤ S := fun x hx => by
    refine ContinuousLinearMap.opNorm_le_bound _ hS0 fun w => ?_
    rw [hℓ]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖w k * v k x‖ ≤ ∑ _k : K, |B| * ‖w‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, mul_comm]
          exact mul_le_mul ((hx k).trans (le_abs_self B)) (norm_le_pi_norm w k) (norm_nonneg _)
            (abs_nonneg _)
      _ = S * ‖w‖ := by simp [hS, mul_assoc]
  have hlow : ∀ x, (∀ k, ‖v k x‖ ≤ B) → c ≤ ‖∑ k, w₀ k * v k x‖ → ∀ w ∈ Metric.ball w₀ δ,
      c / 2 ≤ ‖ℓ x w‖ := by
    intro x hx hcx w hw
    have h1 : ‖ℓ x (w₀ - w)‖ ≤ c / 2 := by
      refine ((ℓ x).le_opNorm _).trans (le_trans ?_ hδS)
      rw [mul_comm]
      refine mul_le_mul ?_ (hℓn x hx) (norm_nonneg _) hδ0.le
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.1 hw).le
    rw [map_sub] at h1
    rw [← hℓ] at hcx
    have h2 := norm_sub_norm_le (ℓ x w₀) (ℓ x w)
    linarith
  have hℓm : AEStronglyMeasurable ℓ μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hvm k).smul_const _
  have hℓwm : ∀ w, AEStronglyMeasurable (fun x => ℓ x w) μ := fun w => by
    simp only [hℓ]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => aestronglyMeasurable_const.mul (hvm k)
  let F' : (K → ℂ) → ι → (K → ℂ) →L[ℝ] ℂ := fun w x =>
    (a x * (-(N * ℓ x w ^ (N - 1)) / (ℓ x w ^ N) ^ 2)) • ℓ x
  have hder : ∀ x w, ℓ x w ≠ 0 →
      HasFDerivAt (fun w => a x * (ℓ x w ^ N)⁻¹) (F' w x) w := by
    intro x w hne
    have h1 : HasDerivAt (fun z : ℂ => a x * (z ^ N)⁻¹)
        (a x * (-(N * ℓ x w ^ (N - 1)) / (ℓ x w ^ N) ^ 2)) (ℓ x w) :=
      ((hasDerivAt_pow N (ℓ x w)).fun_inv (pow_ne_zero N hne)).const_mul (a x)
    refine (h1.hasFDerivAt.restrictScalars ℝ |>.comp w (ℓ x).hasFDerivAt).congr_fderiv ?_
    ext u
    simp [F', mul_comm]
  have hF : (fun w : K → ℂ => ∫ x, a x * ((∑ k, w k * v k x) ^ N)⁻¹ ∂μ) =
      fun w => ∫ x, a x * (ℓ x w ^ N)⁻¹ ∂μ := by simp only [hℓ]
  rw [hF]
  have hinv : ∀ w, AEStronglyMeasurable (fun x => (ℓ x w ^ N)⁻¹) μ := fun w =>
    (((hℓwm w).aemeasurable.pow_const N).inv).aestronglyMeasurable
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F')
    (bound := fun x => ‖a x‖ * (N * ((c / 2) ^ (N + 1))⁻¹) * S)
    (Metric.ball_mem_nhds w₀ hδ0) (.of_forall fun w => ha.1.mul (hinv w)) ?_ ?_ ?_ ?_
    ?_).differentiableAt
  · refine (ha.norm.mul_const ((c ^ N)⁻¹)).mono' (ha.1.mul (hinv w₀)) ?_
    filter_upwards [h0] with x hx
    rw [← hℓ] at hx
    rw [Pi.mul_apply, norm_mul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hc N) (pow_le_pow_left₀ hc.le hx N))
      (norm_nonneg _)
  · refine (ha.1.mul ?_).smul hℓm
    exact ((((hℓwm w₀).aemeasurable.pow_const (N - 1)).const_mul (N : ℂ)).neg.div
      (((hℓwm w₀).aemeasurable.pow_const N).pow_const 2)).aestronglyMeasurable
  · filter_upwards [hBae, h0] with x hx hcx w hw
    have hl := hlow x hx hcx w hw
    have hpos : 0 < ‖ℓ x w‖ := lt_of_lt_of_le (by positivity) hl
    simp only [F']
    rw [norm_smul, norm_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hℓn x hx) (norm_nonneg _)
      (by positivity)
    rw [norm_div, norm_neg, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have e : (N : ℝ) * ‖ℓ x w‖ ^ (N - 1) / (‖ℓ x w‖ ^ N) ^ 2 = N * (‖ℓ x w‖ ^ (N + 1))⁻¹ := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) hl _)) (Nat.cast_nonneg _)
  · exact (ha.norm.mul_const _).mul_const _
  · filter_upwards [hBae, h0] with x hx hcx w hw
    exact hder x w (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlow x hx hcx w hw)))

variable {L : ℕ}

/-- The interpolation weights are differentiable. -/
theorem differentiable_gridWt (n : ℕ) (κ : Fin L × Fin 4 → Fin (n + 1)) :
    Differentiable ℝ (gridWt n κ) := by
  classical
  unfold gridWt
  have h : ∀ v : Fin L × Fin 4, Differentiable ℝ fun y : Fin L → Fin 4 → ℝ =>
      (lbasis n (κ v)).eval ((y v.1 v.2 : ℝ) : ℂ) := fun v => by
    have h0 : Differentiable ℝ fun y : Fin L → Fin 4 → ℝ => y v.1 v.2 := by fun_prop
    have h1 : Differentiable ℝ fun y : Fin L → Fin 4 → ℝ => ((y v.1 v.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.differentiable.comp h0
    have h2 : Differentiable ℂ fun z : ℂ => (lbasis n (κ v)).eval z :=
      (lbasis n (κ v)).differentiable
    have h3 : Differentiable ℝ fun z : ℂ => (lbasis n (κ v)).eval z := h2.restrictScalars ℝ
    exact h3.comp h1
  exact fun y => (HasFDerivAt.finsetProd fun v _ => (h v y).hasFDerivAt).differentiableAt

/-- **Differentiability of `∫ A(·, y) / V(·, y)ᴺ`** at `y₀` for families polynomial in the
four-vectors `y`, with integrable, resp. bounded, values at the grid points, and `|V| ≥ c > 0`
at `y₀`. -/
theorem differentiableAt_integral_poly_div {n d N : ℕ} {A V : ι → (Fin L → Fin 4 → ℝ) → ℂ}
    {y₀ : Fin L → Fin 4 → ℝ} (hA : ∀ x, IsLoopPoly L n (A x)) (hV : ∀ x, IsLoopPoly L d (V x))
    (hAi : ∀ κ : Fin L × Fin 4 → Fin (n + 1), Integrable (fun x => A x (gridPt n κ)) μ)
    (hVm : ∀ y, AEStronglyMeasurable (fun x => V x y) μ)
    (hVb : ∀ y, ∃ B : ℝ, ∀ᵐ x ∂μ, ‖V x y‖ ≤ B) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ᵐ x ∂μ, c ≤ ‖V x y₀‖) (hint : ∀ᶠ y in 𝓝 y₀, ∀ κ : Fin L × Fin 4 → Fin (n + 1),
      Integrable (fun x => A x (gridPt n κ) * (V x y ^ N)⁻¹) μ) :
    DifferentiableAt ℝ (fun y => ∫ x, A x y / V x y ^ N ∂μ) y₀ := by
  classical
  choose B hB using hVb
  set B' : ℝ := ∑ κ : Fin L × Fin 4 → Fin (d + 1), |B (gridPt d κ)|
  have hB' : ∀ κ : Fin L × Fin 4 → Fin (d + 1), ∀ᵐ x ∂μ, ‖V x (gridPt d κ)‖ ≤ B' := fun κ => by
    filter_upwards [hB (gridPt d κ)] with x hx
    exact (hx.trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun κ => |B (gridPt d κ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ κ))
  have hrep : ∀ x y, V x y = ∑ κ, gridWt d κ y * V x (gridPt d κ) := fun x y =>
    IsLoopPoly.eq_grid (hV x) y
  have hw : DifferentiableAt ℝ (fun y (κ : Fin L × Fin 4 → Fin (d + 1)) => gridWt d κ y) y₀ :=
    differentiableAt_pi.2 fun κ => differentiable_gridWt d κ y₀
  have hκ : ∀ κ : Fin L × Fin 4 → Fin (n + 1), DifferentiableAt ℝ
      (fun y => ∫ x, A x (gridPt n κ) * (V x y ^ N)⁻¹ ∂μ) y₀ := fun κ => by
    have h := differentiableAt_integral_linear_pow (N := N) (hAi κ)
      (fun κ' => hVm (gridPt d κ')) hB' (w₀ := fun κ' => gridWt d κ' y₀) hc
      (by simpa only [← hrep] using h0)
    have h' := DifferentiableAt.comp (g := fun w : (Fin L × Fin 4 → Fin (d + 1)) → ℂ =>
      ∫ x, A x (gridPt n κ) * ((∑ κ', w κ' * V x (gridPt d κ')) ^ N)⁻¹ ∂μ) y₀ h hw
    simpa only [Function.comp_def, ← hrep] using h'
  refine (DifferentiableAt.fun_sum (u := Finset.univ) fun κ _ =>
    (differentiable_gridWt n κ y₀).mul (hκ κ)).congr_of_eventuallyEq ?_
  filter_upwards [hint] with y hy
  simp only [Pi.mul_apply]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun κ _ => (hy κ).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [IsLoopPoly.eq_grid (hA x) y, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun κ _ => mul_assoc _ _ _

end Integral

/-! ### The parametric family -/

section Family

variable {L m : ℕ} (α : Fin (m + 1) → Fin 2 → ℝ) (M : Fin (m + 1) → ℝ)

/-- **The parametric limit of a fixed quartic is differentiable in the momenta.** -/
theorem differentiableAt_integral_paramIntegrand (hm : 7 ≤ m) {E : Finset (Fin (m + 1))}
    (hcrit : NoSubdivergenceRefined 2 E α) {Q : LoopQuartic} (hB : RefinedBound α E 4 Q.eval)
    {mom : (Fin L → Fin 4 → ℝ) → Fin (m + 1) → Fin 4 → ℝ}
    (hmom : ∀ i μ, IsLoopPoly L 1 fun y => ((mom y i μ : ℝ) : ℂ)) {y₀ : Fin L → Fin 4 → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ᶠ y in 𝓝 y₀, ∀ z : Fin (m + 1) → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 →
      symanzikU α z ≠ 0 → c ≤ symanzikV α (mom y) M z) :
    DifferentiableAt ℝ (fun y => ∫ x in simplexSet m, paramIntegrand Q α (mom y) M 0 x) y₀ := by
  have hm0 : 0 < m := by omega
  have hspan : ∃ i j, α i 0 * α j 1 - α i 1 * α j 0 ≠ 0 :=
    NoSubdivergence.span (α := α) fun i => by have := hcrit.noSubdivergenceOfOrder i; omega
  have hVae : ∀ᶠ y in 𝓝 y₀, ∀ᵐ x ∂(volume.restrict (simplexSet m)),
      c ≤ symanzikV α (mom y) M (simplexPoint x) := by
    filter_upwards [hV] with y hy
    exact ae_le_symanzikV α M hm0 hspan hy
  have hVm : ∀ y, AEStronglyMeasurable
      (fun x => ((symanzikV α (mom y) M (simplexPoint x) : ℝ) : ℂ))
      (volume.restrict (simplexSet m)) := fun y => (continuous_ofReal.measurable.comp
      ((measurable_symanzikV α (mom y) M).comp
        continuous_simplexPoint'.measurable)).aestronglyMeasurable
  have hn : ∀ v : ℝ, c ≤ v → c ≤ ‖(v : ℂ)‖ := fun v hv => by
    rw [Complex.norm_real]
    exact hv.trans (le_abs_self v)
  have hAi := fun κ : Fin L × Fin 4 → Fin (4 + 1) =>
    integrableOn_paramNum Q α (mom (gridPt 4 κ)) M hm hcrit hB
  refine (differentiableAt_integral_poly_div (μ := volume.restrict (simplexSet m)) (N := m - 3)
    (A := fun x y => paramNum Q α (mom y) M x)
    (V := fun x y => ((symanzikV α (mom y) M (simplexPoint x) : ℝ) : ℂ))
    (fun x => isLoopPoly_paramNum Q α mom M hmom x)
    (fun x => isLoopPoly_symanzikV α mom M (simplexPoint x) hmom) hAi hVm
    (fun y => ⟨_, by
      filter_upwards [ae_abs_symanzikV_le α (mom y) M hm0 hspan] with x hx
      rw [Complex.norm_real]
      exact hx⟩) hc (hVae.self_of_nhds.mono fun x hx => hn _ hx) ?_).congr_of_eventuallyEq ?_
  · filter_upwards [hVae] with y hy κ
    refine (hAi κ).mul_bdd (c := (c ^ (m - 3))⁻¹)
      (((hVm y).aemeasurable.pow_const _).inv).aestronglyMeasurable ?_
    filter_upwards [hy] with x hx
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (pow_pos hc _) (pow_le_pow_left₀ hc.le (hn _ hx) _)
  · filter_upwards [hVae] with y hy
    refine integral_congr_ae ?_
    filter_upwards [hy] with x hx
    exact paramIntegrand_zero_eq Q α (mom y) M (by omega) (hc.trans_le hx).ne'

/-- **The `ε → 0⁺` limit of a parametric family, differentiable in the momenta.** The hypotheses
are those of `QED.GradedProof.X1D.exists_tendsto_cont`. -/
theorem exists_tendsto_diff (hm : 7 ≤ m) {E : Finset (Fin (m + 1))}
    (hcrit : NoSubdivergenceRefined 2 E α) {mom : (Fin L → Fin 4 → ℝ) → Fin (m + 1) → Fin 4 → ℝ}
    (hmom : ∀ i μ, IsLoopPoly L 1 fun y => ((mom y i μ : ℝ) : ℂ)) {n : ℕ}
    {N : (Fin L → Fin 4 → ℝ) → (Fin 2 → Fin 4 → ℝ) → ℂ}
    (hN : ∀ ℓ, IsLoopPoly L n fun y => N y ℓ) (hNq : ∀ y, IsLoopPoly 2 4 (N y))
    (hNB : ∀ y, RefinedBound α E 4 (N y)) {y₀ : Fin L → Fin 4 → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : ∀ᶠ y in 𝓝 y₀, ∀ z : Fin (m + 1) → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 →
      symanzikU α z ≠ 0 → c ≤ symanzikV α (mom y) M z) :
    SmoothLim (fun ε y => QED.TwoLoop.jointEnergyFirstIntegral 2
      (fun ℓ => N y ℓ * ∏ i, (lineDenom α (mom y) M ε i ℓ)⁻¹)) y₀ := by
  choose Q hQ using fun κ : Fin L × Fin 4 → Fin (n + 1) => (hNq (gridPt n κ)).exists_loopQuartic
  set Qy : (Fin L → Fin 4 → ℝ) → LoopQuartic := fun y =>
    qsum Finset.univ (fun κ => gridWt n κ y) Q with hQy
  have hQyeval : ∀ y, (Qy y).eval = N y := fun y => by
    funext ℓ
    rw [hQy, eval_qsum, IsLoopPoly.eq_grid (hN ℓ) y]
    exact Finset.sum_congr rfl fun κ _ => by rw [hQ κ]
  have hBκ : ∀ κ, RefinedBound α E 4 (Q κ).eval := fun κ => by
    rw [hQ κ]
    exact hNB _
  refine ⟨fun y => -((π : ℂ) ^ 4) * ∫ x in simplexSet m, paramIntegrand (Qy y) α (mom y) M 0 x,
    ?_, ?_⟩
  · filter_upwards [hV] with y hy
    have h := tendsto_jointEnergyFirstIntegral_of_refined (Qy y) α (mom y) M hm hcrit
      (by rw [hQyeval]; exact hNB y) hc hy
    simpa only [hQyeval] using h
  · refine DifferentiableAt.const_mul ?_ _
    refine (DifferentiableAt.fun_sum (u := Finset.univ) fun κ _ =>
      (differentiable_gridWt n κ y₀).fun_mul (differentiableAt_integral_paramIntegrand α M hm hcrit
        (hBκ κ) hmom hc hV)).congr_of_eventuallyEq ?_
    filter_upwards [hV] with y hy
    simp only [hQy, paramIntegrand_qsum]
    rw [integral_finsetSum _ fun κ _ =>
      (integrableOn_paramIntegrand_zero (Q κ) α (mom y) M hm hcrit (hBκ κ) hc hy).const_mul _]
    exact Finset.sum_congr rfl fun κ _ => integral_const_mul _ _

end Family

/-- **The one-loop limit through the product with the auxiliary loop, differentiable in the
momenta.** The hypotheses are those of `QED.GradedProof.X1D.offLim_of_kinds`. -/
theorem smoothLim_of_kinds {m : ℕ} (hm7 : 7 ≤ m) (κ : Fin (m + 1) → LineKind)
    (Ms : Fin (m + 1) → ℝ) {mass μ : ℝ} (hmass : 0 < mass) (hμ : 0 < μ) {p p' : Fin 4 → ℝ}
    (hp : Minkowski.dot p p = -mass ^ 2) (hp' : Minkowski.dot p' p' = -mass ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (hMe : ∀ i, κ i ≠ .pho → Ms i ^ 2 = mass ^ 2) (hMp : ∀ i, κ i = .pho → μ ^ 2 ≤ Ms i ^ 2)
    (hcrit : IntNoSubdivergenceRefined 2 {0, 1, 2, 3} fun i => (κ i).dir)
    (hcard : ({0, 1, 2, 3} : Finset (Fin (m + 1))).card = 4)
    (hE : ∀ e ∈ ({0, 1, 2, 3} : Finset (Fin (m + 1))), κ e ≠ .aux)
    (N : (Fin 2 → Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ) {n : ℕ}
    (hNy : ∀ k, IsLoopPoly 2 n fun y => N y k) (hN : ∀ y, IsLoopPoly 2 4 fun ℓ => N y (ℓ 0))
    (F : ℝ → (Fin 2 → Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ)
    (hfac : ∀ ε : ℝ, 0 < ε → ∀ y ℓ,
      N y (ℓ 0) * ∏ i, (propDenom (Ms i) ε ((κ i).lineMom (y 1) (y 0) ℓ))⁻¹ =
        F ε y (ℓ 0) * ((propDenom mass ε (ℓ 1))⁻¹) ^ 3) :
    SmoothLim (fun ε y => QED.OneLoop.energyFirstIntegral (F ε y)) (pairY p' p) := by
  set α := castLoopMatrix fun i => (κ i).dir
  set mom : (Fin 2 → Fin 4 → ℝ) → Fin (m + 1) → Fin 4 → ℝ := fun y i => (κ i).mom (y 1) (y 0)
  have hmomc : ContinuousAt mom (pairY p' p) :=
    (continuous_pi fun i => continuous_kindMom (κ i)).continuousAt
  have hα : ∀ e ∈ ({0, 1, 2, 3} : Finset (Fin (m + 1))), α e = ![1, 0] := by
    intro e he
    have h := hE e he
    funext s
    rcases hk : κ e with _ | _ | _ | _
    · fin_cases s <;> simp [α, castLoopMatrix, hk, LineKind.dir]
    · fin_cases s <;> simp [α, castLoopMatrix, hk, LineKind.dir]
    · fin_cases s <;> simp [α, castLoopMatrix, hk, LineKind.dir]
    · exact absurd hk h
  have hNB : ∀ y, RefinedBound α {0, 1, 2, 3} 4 fun ℓ => N y (ℓ 0) := fun y => by
    obtain ⟨Q, hQ⟩ := (hN y).exists_loopQuartic
    rw [← hQ]
    exact refinedBound_of_dependsOnZero _ hcard hα Q fun ℓ => by
      simp only [hQ, Matrix.cons_val_zero]
  have hc : 0 < 3 / 4 * min (mass ^ 2) (μ ^ 2) := by positivity
  have hV := eventually_symanzikV_ge (α := α) hmomc Ms hc fun z hz hz1 hU => by
    have h := symanzikV_kinds_ge κ Ms hp hp' hq hMe hMp hz hz1 hU
    simpa [mom, pairY] using h
  obtain ⟨G, hG, hGd⟩ := exists_tendsto_diff α Ms hm7
    ((noSubdivergenceRefined_castLoopMatrix_iff _ _ _).mpr hcrit)
    (fun i ν => isLoopPoly_kindMom (κ i) ν) (N := fun y ℓ => N y (ℓ 0)) (fun ℓ => hNy (ℓ 0))
    hN hNB (half_pos hc) hV
  have hH := tendsto_energyFirstIntegral_aux hmass
  have hH0 := auxLimit_ne_zero hmass
  refine ⟨fun y => G y / auxLimit mass, ?_, by
    simpa only [div_eq_mul_inv] using hGd.mul_const (auxLimit mass)⁻¹⟩
  filter_upwards [hG] with y hy
  refine (hy.div hH hH0).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hH.eventually_ne hH0] with ε (hε : 0 < ε) hne
  have e : (fun ℓ => N y (ℓ 0) * ∏ i, (lineDenom α (mom y) Ms ε i ℓ)⁻¹) =
      fun ℓ => F ε y (ℓ 0) * ((propDenom mass ε (ℓ 1))⁻¹) ^ 3 := funext fun ℓ => by
    rw [prod_lineDenom_kinds]
    exact hfac ε hε y ℓ
  rw [Pi.div_apply, e, jointEnergyFirstIntegral_two_mul (F ε y)
    (fun k => ((propDenom mass ε k)⁻¹) ^ 3)]
  exact mul_div_cancel_right₀ _ hne

end QED.ChainProof.SetECtSmooth

end
