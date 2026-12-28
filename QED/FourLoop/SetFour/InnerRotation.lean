/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerRealLine
public import QED.FourLoop.SetFour.InnerHalfTurn
public import QED.FourLoop.SetFour.InnerWard
import QED.TotalProof.LblWordDirac
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Group IV(d): rotation of the external momentum

`rotation`: at fixed photon regulators and at real momenta, the sum over the three spatial axes of
the open line with one insertion `γ_k`, closed with `γ_k`, is three times the open line without
insertion, closed with the slash of the external momentum. The charge part of the open line, which
is logarithmic at large momenta without the regulators, is written in this way without insertion.

The external momentum `-i n` is turned in the plane of the time axis and the axis `k`. The
derivative in the angle inserts the slash of the derivative of `n`. The integral over all momenta
at the angle `θ` is turned back by a half turn, a similarity of the gamma matrices, so it is known
as a function of the angle. The angle is integrated over a half circle and the integrals are
exchanged; no derivative under the integral is needed.
-/

public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### Real half turns -/

/-- The half turn about `u` of a real vector. -/
@[expose] def halfReal (u x : Fin 4 → ℝ) : Fin 4 → ℝ := fun μ => 2 * (∑ ρ, u ρ * x ρ) * u μ - x μ

theorem castE_halfReal (u x : Fin 4 → ℝ) : castE (halfReal u x) = halfTurn u (castE x) := by
  funext μ
  simp [castE, halfReal, halfTurn_apply]

private theorem castE_inj {x y : Fin 4 → ℝ} (h : castE x = castE y) : x = y :=
  funext fun μ => ofReal_injective (congrFun h μ)

theorem halfReal_twice {u : Fin 4 → ℝ} (h : IsUnitE u) (x : Fin 4 → ℝ) :
    halfReal u (halfReal u x) = x :=
  castE_inj (by rw [castE_halfReal, castE_halfReal, halfTurn_twice h])

/-- The half turn of three momenta. -/
@[expose] def halfThree (u : Fin 4 → ℝ) (a : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  fun j => halfReal u (a j)

theorem halfThree_twice {u : Fin 4 → ℝ} (h : IsUnitE u) :
    Function.Involutive (halfThree u) := fun a => funext fun j => halfReal_twice h (a j)

theorem measurable_halfThree : Measurable fun p : (Fin 4 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
    halfThree p.1 p.2 := by
  unfold halfThree halfReal
  fun_prop

/-- **A half turn preserves the volume.** -/
theorem halfThree_preserving {u : Fin 4 → ℝ} (h : IsUnitE u) :
    MeasurePreserving (halfThree u) := by
  let L : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 4 → ℝ) :=
    { toFun := halfThree u
      map_add' := fun a b => by
        funext j μ
        simp only [halfThree, halfReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c a => by
        funext j μ
        simp only [halfThree, halfReal, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm _ c, ← Finset.mul_sum]
        ring }
  have h2 : L ∘ₗ L = LinearMap.id := LinearMap.ext fun a => halfThree_twice h a
  have hd : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, h2, LinearMap.det_id]
  have h0 : LinearMap.det L ≠ 0 := fun h0 => by simp [h0] at hd
  refine ⟨measurable_halfThree.comp (Measurable.prodMk measurable_const measurable_id), ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 3 → Fin 4 → ℝ)) h0
  have ha : |(LinearMap.det L)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 hd with h3 | h3 <;> simp [h3]
  rw [ha, ENNReal.ofReal_one, one_smul] at this
  exact this

/-! ### The propagator at a turned external momentum -/

/-- The electron propagator with the external momentum `-i n`. -/
@[expose] noncomputable def axisLine (n a : Fin 4 → ℝ) : Spin :=
  (sqC (castE a) + 2 * I * ∑ ρ, (n ρ : ℂ) * a ρ)⁻¹ • numE 1 (-I • castE n - castE a)

/-- The time axis. -/
@[expose] def timeAxis : Fin 4 → ℝ := Pi.single 0 1

theorem restE_eq : restE 1 = -I • castE timeAxis := by
  funext μ
  fin_cases μ <;> simp [restE, castE, timeAxis]

theorem axisLine_time (a : Fin 4 → ℝ) : axisLine timeAxis a = electron (castE a) := by
  rw [axisLine, electron, restE_eq]
  congr 3
  have e (x : Fin 4) : ((Pi.single 0 1 : Fin 4 → ℝ) x : ℂ) = if x = 0 then 1 else 0 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  simp [timeAxis, castE, e]

private theorem dot_half {u : Fin 4 → ℝ} (h : IsUnitE u) (x y : Fin 4 → ℝ) :
    ∑ ρ, halfReal u x ρ * halfReal u y ρ = ∑ ρ, x ρ * y ρ := by
  have h' : ∑ ρ, u ρ * u ρ = 1 := by simpa [IsUnitE, sq] using h
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ ρ, u ρ * x ρ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ∑ ρ, u ρ * y ρ := ⟨_, rfl⟩
  have s (r x y : ℝ) : (2 * c * r - x) * (2 * d * r - y) =
      4 * c * d * (r * r) - 2 * c * (r * y) - 2 * d * (r * x) + x * y := by ring
  simp only [halfReal, ← hc, ← hd, s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h']
  ring

theorem axisLine_half {u : Fin 4 → ℝ} (h : IsUnitE u) {V W : Spin} (h1 : V * W = 1)
    (hg : ∀ x, V * slashE x * W = slashE (halfTurn u x)) (n a : Fin 4 → ℝ) :
    axisLine (halfReal u n) (halfReal u a) = V * axisLine n a * W := by
  have hd : (∑ ρ, (halfReal u n ρ : ℂ) * halfReal u a ρ) = ∑ ρ, (n ρ : ℂ) * a ρ := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (dot_half h n a)
  rw [axisLine, hd, castE_halfReal, castE_halfReal, sqC_halfTurn h, ← map_smul, ← map_sub,
    numE_half h1 hg, axisLine, mul_smul_comm, smul_mul_assoc]

/-- The denominator does not vanish. -/
private theorem axisLine_den (n : Fin 4 → ℝ) {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    sqC (castE a) + 2 * I * ∑ ρ, (n ρ : ℂ) * a ρ ≠ 0 := by
  intro h
  have h1 := congrArg re h
  have e : sqC (castE a) = ((∑ μ, a μ ^ 2 : ℝ) : ℂ) := by simp [sqC, castE]
  have e2 : ∑ ρ, (n ρ : ℂ) * a ρ = ((∑ ρ, n ρ * a ρ : ℝ) : ℂ) := by push_cast; rfl
  rw [e, e2, add_re, ofReal_re, mul_assoc, mul_comm I, ← mul_assoc, ← ofReal_ofNat, ← ofReal_mul,
    re_ofReal_mul, I_re, mul_zero, add_zero, zero_re] at h1
  exact ha (funext fun μ => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => sq_nonneg (a μ)).1 h1 μ
      (Finset.mem_univ μ)
    simpa using this)

/-- The difference of two propagators with different external momenta. -/
private theorem axisLine_sub {n m a : Fin 4 → ℝ} (hn : IsUnitE n) (hm : IsUnitE m) (ha : a ≠ 0) :
    axisLine m a - axisLine n a = I • (axisLine n a * slashE (castE (m - n)) * axisLine m a) := by
  have inv {n : Fin 4 → ℝ} (hn : IsUnitE n) :
      axisLine n a * (1 + slashE (-I • castE n - castE a)) = 1 := by
    have h1 : numE 1 (-I • castE n - castE a) * (1 + slashE (-I • castE n - castE a)) =
        (sqC (castE a) + 2 * I * ∑ ρ, (n ρ : ℂ) * a ρ) • (1 : Spin) := by
      have h2 := Word.slashE_sq (-I • castE n - castE a)
      have h3 : ∑ μ, (-I • castE n - castE a) μ ^ 2 + 1 =
          sqC (castE a) + 2 * I * ∑ ρ, (n ρ : ℂ) * a ρ := by
        have s (x y : ℂ) : (-I * x - y) ^ 2 = 2 * I * (x * y) + y ^ 2 - x * x := by
          linear_combination x ^ 2 * I_sq
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castE, s, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hn.cast, sqC]
        ring
      rw [← h3]
      have h4 : numE 1 (-I • castE n - castE a) * (1 + slashE (-I • castE n - castE a)) =
          1 - slashE (-I • castE n - castE a) * slashE (-I • castE n - castE a) := by
        simp only [numE, ofReal_one, one_smul]
        noncomm_ring
      rw [h4, h2]
      module
    rw [axisLine, smul_mul_assoc, h1, smul_smul, inv_mul_cancel₀ (axisLine_den n ha), one_smul]
  have i1 := inv hn
  have i2 := mul_eq_one_comm.1 (inv hm)
  have e : I • slashE (castE (m - n)) = (1 + slashE (-I • castE n - castE a)) -
      (1 + slashE (-I • castE m - castE a)) := by
    simp only [slashE, castE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofReal_sub,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ => by module
  rw [← smul_mul_assoc, ← mul_smul_comm, e, mul_sub, sub_mul, i1, mul_assoc, i2, mul_one, one_mul]

/-! ### The circle -/

variable (k : Fin 3)

/-- The unit vector at the angle `θ` in the plane of the time axis and the axis `k`. -/
@[expose] noncomputable def circle (θ : ℝ) : Fin 4 → ℝ :=
  Real.cos θ • timeAxis + Real.sin θ • Pi.single k.succ 1

/-- Its derivative. -/
@[expose] noncomputable def circle' (θ : ℝ) : Fin 4 → ℝ :=
  -Real.sin θ • timeAxis + Real.cos θ • Pi.single k.succ 1

private theorem circle_dot (x : Fin 4 → ℝ) (θ : ℝ) :
    ∑ ρ, circle k θ ρ * x ρ = Real.cos θ * x 0 + Real.sin θ * x k.succ := by
  simp [circle, timeAxis, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem circle_unit (θ : ℝ) : IsUnitE (circle k θ) := by
  have h := circle_dot k (circle k θ) θ
  have h0 : circle k θ 0 = Real.cos θ := by
    simp [circle, timeAxis, (Fin.succ_ne_zero k).symm]
  have h1 : circle k θ k.succ = Real.sin θ := by
    simp [circle, timeAxis]
  rw [h0, h1] at h
  simp only [IsUnitE, sq, h]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The half turn about the half angle takes the time axis to the angle `θ`. -/
theorem half_time (θ : ℝ) : halfReal (circle k (θ / 2)) timeAxis = circle k θ := by
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  funext μ
  rw [halfReal, circle_dot]
  simp only [circle, timeAxis, hc, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
  ring

/-- The half turn of the axis `k`. -/
theorem half_axis (θ : ℝ) :
    halfReal (circle k (θ / 2)) (Pi.single k.succ 1) = -circle' k θ := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  funext μ
  rw [halfReal, circle_dot]
  simp only [circle, circle', timeAxis, hc, hs, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm]
  ring

theorem half_deriv (θ : ℝ) : halfReal (circle k (θ / 2)) (circle' k θ) = -Pi.single k.succ 1 := by
  have h := halfReal_twice (circle_unit k (θ / 2)) (Pi.single k.succ 1)
  rw [half_axis] at h
  have e (u x : Fin 4 → ℝ) : halfReal u (-x) = -halfReal u x := by
    funext μ
    simp only [halfReal, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  rw [← h, e, neg_neg]

theorem hasDerivAt_circle (θ : ℝ) : HasDerivAt (circle k) (circle' k θ) θ :=
  ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

theorem continuous_circle : Continuous (circle k) := by
  unfold circle
  fun_prop

theorem continuous_circle' : Continuous (circle' k) := by
  unfold circle'
  fun_prop

section Norms

open scoped Matrix.Norms.Operator

theorem continuous_axisLine {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    Continuous fun θ => axisLine (circle k θ) a := by
  have h := continuous_circle k
  have h' (μ : Fin 4) : Continuous fun θ => circle k θ μ := (continuous_apply μ).comp h
  unfold axisLine
  refine Continuous.smul (Continuous.inv₀ ?_ fun θ => axisLine_den _ ha) ?_
  · fun_prop
  · unfold numE slashE castE
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

/-- **The derivative in the angle** inserts the slash of the derivative of the direction. -/
theorem hasDerivAt_axisLine {a : Fin 4 → ℝ} (ha : a ≠ 0) (θ : ℝ) :
    HasDerivAt (fun θ => axisLine (circle k θ) a) (axisLine (circle k θ) a *
      (I • slashE (castE (circle' k θ))) * axisLine (circle k θ) a) θ := by
  refine hasDerivAt_iff_tendsto_slope.2 ?_
  have h1 := (hasDerivAt_circle k θ).tendsto_slope
  have h2 : Tendsto (fun φ => I • slashE (castE (slope (circle k) θ φ))) (𝓝[≠] θ)
      (𝓝 (I • slashE (castE (circle' k θ)))) := by
    have hc : Continuous fun v : Fin 4 → ℝ => I • slashE (castE v) := by
      unfold slashE castE
      fun_prop
    exact (hc.tendsto _).comp h1
  have h3 : Tendsto (fun φ => axisLine (circle k φ) a) (𝓝[≠] θ) (𝓝 (axisLine (circle k θ) a)) :=
    ((continuous_axisLine k ha).tendsto θ).mono_left nhdsWithin_le_nhds
  refine ((h2.const_mul (axisLine (circle k θ) a)).mul h3).congr fun φ => ?_
  rw [slope_def_module, slope_def_module, axisLine_sub (circle_unit k θ) (circle_unit k φ) ha]
  have e (c : ℝ) (v : Fin 4 → ℝ) : slashE (castE (c • v)) = c • slashE (castE v) := by
    simp only [slashE, castE, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_smul, Finset.smul_sum,
      Complex.coe_smul]
  rw [e]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [smul_comm]

/-- The derivative of the open line. -/
private theorem hasDerivAt_word (ν : Fin 4 → Fin 4) {X : ℝ → Fin 3 → Spin} {A : Spin} {θ : ℝ}
    (h : ∀ j, HasDerivAt (fun θ => X θ j) (X θ j * A * X θ j) θ) :
    HasDerivAt (fun θ => lineWord ν (X θ))
      (∑ j, lineWord ν (inserted (X θ) A (some j))) θ := by
  have h1 := (((((h 0).const_mul (gammaE (ν 0))).mul_const (gammaE (ν 1))).mul (h 1)).mul_const
    (gammaE (ν 2))).mul (h 2) |>.mul_const (gammaE (ν 3))
  refine h1.congr_deriv ?_
  simp only [Fin.sum_univ_three, lineWord, inserted, Function.update_apply]
  simp [add_mul, mul_assoc]

/-- The derivative of the integrand in the angle. -/
theorem hasDerivAt_lineInt (μ Λ : ℝ) (G : Spin) (z : Fin 3 → Fin 4 → ℂ) {X : ℝ → Fin 3 → Spin}
    {A : Spin} {θ : ℝ} (h : ∀ j, HasDerivAt (fun θ => X θ j) (X θ j * A * X θ j) θ) :
    HasDerivAt (fun θ => lineInt μ Λ G (X θ) z)
      (∑ j, lineInt μ Λ G (inserted (X θ) A (some j)) z) θ := by
  have ht (ν : Fin 4 → Fin 4) : HasDerivAt (fun θ => trace (G * lineWord ν (X θ)))
      (∑ j, trace (G * lineWord ν (inserted (X θ) A (some j)))) θ := by
    have h1 := (hasDerivAt_word ν h).const_mul G
    have h2 := (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 4) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt θ h1
    refine h2.congr_deriv ?_
    rw [Finset.mul_sum]
    exact map_sum (Matrix.traceLinearMap (Fin 4) ℝ ℂ) _ _
  have h3 := (HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) =>
    (ht ν).mul_const (box (photon z) ν)).const_mul (∏ j, photonReg μ Λ (sqC (photon z j)))
  refine h3.congr_deriv ?_
  simp only [lineInt, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem continuous_lineInt (μ Λ : ℝ) (G : Spin) (z : Fin 3 → Fin 4 → ℂ) {X : ℝ → Fin 3 → Spin}
    (hX : ∀ j, Continuous fun θ => X θ j) : Continuous fun θ => lineInt μ Λ G (X θ) z := by
  unfold lineInt lineWord
  fun_prop

end Norms

/-! ### The integrand at turned momenta -/

theorem lineInt_half (μ Λ : ℝ) {u : Fin 4 → ℝ} (h : IsUnitE u) {V W : Spin} (h1 : V * W = 1)
    (hg : ∀ x, V * slashE x * W = slashE (halfTurn u x)) (G : Spin) (X : Fin 3 → Spin)
    (a : Fin 3 → Fin 4 → ℝ) :
    lineInt μ Λ (V * G * W) (fun j => V * X j * W) (fun j => castE (halfThree u a j)) =
      lineInt μ Λ G X fun j => castE (a j) := by
  have good (a : Fin 3 → Fin 4 → ℝ) : Good (photon fun j => castE (a j)) := by
    have e : (photon fun j => castE (a j)) = fun j => castE (realPhoton a j) := by
      funext j μ
      fin_cases j <;> simp [photon, realPhoton, castE]
    rw [e]
    exact (real_wide (by simp [realPhoton, Fin.sum_univ_four])).good
  have e : (photon fun j => castE (halfThree u a j)) =
      fun j => halfTurn u ((photon fun j => castE (a j)) j) := by
    funext j
    simp only [halfThree, castE_halfReal]
    fin_cases j <;> simp [photon]
  have g := good (halfThree u a)
  rw [e] at g
  rw [lineInt, e, sum_box_half h h1 hg (good a) g, lineInt]
  simp only [sqC_halfTurn h]

theorem lineInt_comb (μ Λ : ℝ) (c d : ℂ) (G G' : Spin) (X : Fin 3 → Spin)
    (z : Fin 3 → Fin 4 → ℂ) : lineInt μ Λ (c • G + d • G') X z =
      c * lineInt μ Λ G X z + d * lineInt μ Λ G' X z := by
  simp only [lineInt, add_mul, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem lineInt_insert (μ Λ : ℝ) (c : ℂ) (G A : Spin) (X : Fin 3 → Spin)
    (z : Fin 3 → Fin 4 → ℂ) (j : Fin 3) : lineInt μ Λ G (inserted X (c • A) (some j)) z =
      c * lineInt μ Λ G (inserted X A (some j)) z := by
  have e (ν : Fin 4 → Fin 4) : trace (G * lineWord ν (inserted X (c • A) (some j))) =
      c * trace (G * lineWord ν (inserted X A (some j))) := by
    fin_cases j <;> simp [lineWord, inserted, trace_smul]
  simp only [lineInt, e, mul_assoc, ← Finset.mul_sum]
  ring

private theorem slash_axis (μ : Fin 4) : slashE (castE (Pi.single μ 1)) = gammaE μ := by
  have e (x : Fin 4) : ((Pi.single μ 1 : Fin 4 → ℝ) x : ℂ) = if x = μ then 1 else 0 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  simp [slashE, castE, e]

/-- The propagators at the angle `θ`. -/
private noncomputable abbrev linesAt (θ : ℝ) (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) : Spin :=
  axisLine (circle k θ) (a j)

/-- The propagators at rest. -/
private noncomputable abbrev atRest (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) : Spin :=
  electron (castE (a j))

private theorem half_data (θ : ℝ) : ∃ V W : Spin, V * W = 1 ∧ (∀ x, V * slashE x * W =
    slashE (halfTurn (circle k (θ / 2)) x)) ∧
    (∀ a j, linesAt k θ (halfThree (circle k (θ / 2)) a) j = V * atRest a j * W) ∧
    V * ((Real.sin θ : ℂ) • gammaE 0 + (-Real.cos θ : ℂ) • gammaE k.succ) * W = gammaE k.succ ∧
    V * ((-I) • gammaE k.succ) * W = I • slashE (castE (circle' k θ)) := by
  have hu := circle_unit k (θ / 2)
  obtain ⟨V, W, h1, -, hg⟩ := conj_half hu
  refine ⟨V, W, h1, hg, fun a j => ?_, ?_, ?_⟩
  · rw [linesAt, ← half_time, halfThree, axisLine_half hu h1 hg, axisLine_time]
  · have e : (Real.sin θ : ℂ) • gammaE 0 + (-Real.cos θ : ℂ) • gammaE k.succ =
        slashE (castE (halfReal (circle k (θ / 2)) (Pi.single k.succ 1))) := by
      rw [half_axis]
      have h2 : slashE (castE (-circle' k θ)) = (Real.sin θ : ℂ) • slashE (castE timeAxis) +
          (-Real.cos θ : ℂ) • slashE (castE (Pi.single k.succ 1)) := by
        simp only [slashE, castE, circle', Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        push_cast
        module
      rw [h2, timeAxis, slash_axis, slash_axis]
    rw [e, hg, ← castE_halfReal, halfReal_twice hu, slash_axis]
  · have e : castE (circle' k θ) = -halfTurn (circle k (θ / 2)) (castE (Pi.single k.succ 1)) := by
      rw [← castE_halfReal, half_axis]
      funext μ
      simp [castE]
    have e2 (x : Fin 4 → ℂ) : slashE (-x) = -slashE x := by
      simp only [slashE, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [e, e2, ← hg, slash_axis, mul_smul_comm, smul_mul_assoc, neg_smul, smul_neg]

/-- The integrand at the angle `θ`, turned back. -/
private theorem value_half (μ Λ θ : ℝ) (a : Fin 3 → Fin 4 → ℝ) :
    lineInt μ Λ (gammaE k.succ) (linesAt k θ (halfThree (circle k (θ / 2)) a))
        (fun j => castE (halfThree (circle k (θ / 2)) a j)) =
      (Real.sin θ : ℂ) * lineInt μ Λ (gammaE 0) (atRest a) (fun j => castE (a j)) +
        (-Real.cos θ : ℂ) * lineInt μ Λ (gammaE k.succ) (atRest a) fun j => castE (a j) := by
  obtain ⟨V, W, h1, hg, hl, h3, -⟩ := half_data k θ
  rw [← lineInt_comb, ← lineInt_half μ Λ (circle_unit k (θ / 2)) h1 hg (_ • _ + _ • _), h3]
  exact congrArg (fun X => lineInt μ Λ _ X _) (funext fun j => hl a j)

private theorem deriv_half (μ Λ θ : ℝ) (a : Fin 3 → Fin 4 → ℝ) (i : Fin 3) :
    lineInt μ Λ (gammaE k.succ) (inserted (linesAt k θ (halfThree (circle k (θ / 2)) a))
        (I • slashE (castE (circle' k θ))) (some i))
        (fun j => castE (halfThree (circle k (θ / 2)) a j)) =
      (Real.sin θ : ℂ) * (-I * lineInt μ Λ (gammaE 0)
          (inserted (atRest a) (gammaE k.succ) (some i)) fun j => castE (a j)) +
        (-Real.cos θ : ℂ) * (-I * lineInt μ Λ (gammaE k.succ)
          (inserted (atRest a) (gammaE k.succ) (some i)) fun j => castE (a j)) := by
  obtain ⟨V, W, h1, hg, hl, h3, h4⟩ := half_data k θ
  have h2 := mul_eq_one_comm.1 h1
  rw [← lineInt_insert μ Λ (-I) (gammaE 0), ← lineInt_insert μ Λ (-I) (gammaE k.succ),
    ← lineInt_comb, ← lineInt_half μ Λ (circle_unit k (θ / 2)) h1 hg (_ • _ + _ • _), h3]
  refine congrArg (fun X => lineInt μ Λ _ X _) (funext fun j => ?_)
  simp only [inserted, Function.update_apply]
  split_ifs with hj
  · rw [conj_mul h2, conj_mul h2, h4, hl]
  · exact hl a j

/-! ### The integral over a half circle -/

/-- The half turn by half of the angle, as a map of the angle and the momenta. -/
private noncomputable def skew (p : ℝ × (Fin 3 → Fin 4 → ℝ)) : ℝ × (Fin 3 → Fin 4 → ℝ) :=
  (p.1, halfThree (circle k (p.1 / 2)) p.2)

private theorem skew_twice : Function.Involutive (skew k) := fun p =>
  Prod.ext rfl (halfThree_twice (circle_unit k (p.1 / 2)) p.2)

private theorem measurable_skew : Measurable (skew k) := by
  have h1 : Measurable fun p : ℝ × (Fin 3 → Fin 4 → ℝ) => circle k (p.1 / 2) :=
    (continuous_circle k).measurable.comp (measurable_fst.div_const 2)
  have h2 : Measurable fun p : ℝ × (Fin 3 → Fin 4 → ℝ) => (circle k (p.1 / 2), p.2) :=
    h1.prodMk measurable_snd
  have h3 := measurable_halfThree.comp h2
  exact measurable_fst.prodMk h3

private theorem skew_preserving (S : Set ℝ) : MeasurePreserving (skew k)
    ((volume.restrict S).prod volume) ((volume.restrict S).prod volume) :=
  (MeasurePreserving.id (volume.restrict S)).skew_product
    (g := fun θ a => halfThree (circle k (θ / 2)) a) (measurable_snd.comp (measurable_skew k))
    (.of_forall fun θ => (halfThree_preserving (circle_unit k (θ / 2))).map_eq)

private theorem skew_embedding : MeasurableEmbedding (skew k) :=
  (MeasurableEquiv.ofInvolutive _ (skew_twice k) (measurable_skew k)).measurableEmbedding

private theorem embedding_half {u : Fin 4 → ℝ} (h : IsUnitE u) :
    MeasurableEmbedding (halfThree u) :=
  (MeasurableEquiv.ofInvolutive _ (halfThree_twice h) (halfThree_preserving h).measurable
    ).measurableEmbedding

section HalfCircle

variable {k} {F J : ℝ → (Fin 3 → Fin 4 → ℝ) → ℂ} {f g x y : (Fin 3 → Fin 4 → ℝ) → ℂ}

/-- One angle: the integral of a function which is known after the half turn. -/
private theorem integral_angle (hf : Integrable f) (hg : Integrable g) {θ : ℝ} {c d : ℂ}
    (h : ∀ a, F θ (halfThree (circle k (θ / 2)) a) = c * f a + d * g a) :
    Integrable (F θ) ∧ ∫ a, F θ a = c * (∫ a, f a) + d * ∫ a, g a := by
  have hu := circle_unit k (θ / 2)
  have i1 := hf.const_mul c
  have i2 := hg.const_mul d
  constructor
  · rw [← (halfThree_preserving hu).integrable_comp_emb (embedding_half hu)]
    exact (i1.add i2).congr (.of_forall fun a => (h a).symm)
  · rw [← (halfThree_preserving hu).integral_comp (embedding_half hu)]
    simp only [h]
    refine (integral_add i1 i2).trans ?_
    simp only [integral_const_mul]

/-- **The integral over a half circle.** `J` is the derivative of `F` in the angle, and both are
known after the half turn. -/
private theorem half_circle (hf : Integrable f) (hg : Integrable g) (hx : Integrable x)
    (hy : Integrable y)
    (hF : ∀ θ a, F θ (halfThree (circle k (θ / 2)) a) =
      (Real.sin θ : ℂ) * f a + (-Real.cos θ : ℂ) * g a)
    (hJ : ∀ θ a, J θ (halfThree (circle k (θ / 2)) a) =
      (Real.sin θ : ℂ) * y a + (Real.cos θ : ℂ) * x a)
    (ftc : ∀ᵐ a, ∫ θ in Ioc (-(Real.pi / 2)) (Real.pi / 2), J θ a =
      F (Real.pi / 2) a - F (-(Real.pi / 2)) a) : ∫ a, x a = ∫ a, f a := by
  set S := Ioc (-(Real.pi / 2)) (Real.pi / 2)
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hi : Integrable (Function.uncurry J) ((volume.restrict S).prod volume) := by
    rw [← (skew_preserving k _).integrable_comp_emb (skew_embedding k)]
    have hs {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun θ => (f θ : ℂ))
        (volume.restrict S) := (continuous_ofReal.comp hf).integrableOn_Ioc
    refine (((hs Real.continuous_sin).mul_prod hy).add
      ((hs Real.continuous_cos).mul_prod hx)).congr (.of_forall fun p => ?_)
    exact (hJ p.1 p.2).symm
  have h1 : ∫ a, ∫ θ in S, J θ a = ∫ θ in S, ∫ a, J θ a := (integral_integral_swap hi).symm
  rw [integral_congr_ae ftc] at h1
  obtain ⟨i1, v1⟩ := integral_angle hf hg (hF (Real.pi / 2))
  obtain ⟨i2, v2⟩ := integral_angle hf hg (hF (-(Real.pi / 2)))
  rw [integral_sub i1 i2, v1, v2] at h1
  simp only [fun θ => (integral_angle hy hx (hJ θ)).2] at h1
  generalize ∫ a, x a = X at h1 ⊢
  generalize ∫ a, y a = Y at h1
  generalize ∫ a, f a = Z at h1 ⊢
  have h2 : ∫ θ in S, ((Real.sin θ : ℂ) * Y + (Real.cos θ : ℂ) * X) = 2 * X := by
    rw [← intervalIntegral.integral_of_le hle]
    have c {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable (fun θ => (f θ : ℂ)) volume
        (-(Real.pi / 2)) (Real.pi / 2) := (continuous_ofReal.comp hf).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((c Real.continuous_sin).mul_const _)
      ((c Real.continuous_cos).mul_const _)]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_sin,
      integral_cos, Real.cos_neg, Real.sin_neg, Real.sin_pi_div_two]
    push_cast
    ring
  rw [h2] at h1
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, ofReal_neg,
    ofReal_one, ofReal_zero, neg_zero, zero_mul, add_zero, one_mul, neg_mul, sub_neg_eq_add] at h1
  linear_combination -(1 / 2 : ℂ) * h1

end HalfCircle

/-! ### One axis -/

/-- The sum over the three places of the insertion, closed with `G`. -/
private noncomputable def oneSum (μ Λ : ℝ) (G : Spin) (a : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ∑ i, lineInt μ Λ G (inserted (atRest a) (gammaE k.succ) (some i)) fun j => castE (a j)

private theorem integrable_oneSum {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G : Spin) :
    Integrable (oneSum k μ Λ G) :=
  integrable_finsetSum _ fun i _ => integrable_lineInt hμ hΛ G (gammaE k.succ) (some i)

/-- The derivative of the integrand in the angle. -/
private noncomputable def slopeAt (μ Λ θ : ℝ) (a : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ∑ i, lineInt μ Λ (gammaE k.succ) (inserted (linesAt k θ a)
    (I • slashE (castE (circle' k θ))) (some i)) fun j => castE (a j)

private theorem slope_half (μ Λ θ : ℝ) (a : Fin 3 → Fin 4 → ℝ) :
    slopeAt k μ Λ θ (halfThree (circle k (θ / 2)) a) =
      (Real.sin θ : ℂ) * (-I * oneSum k μ Λ (gammaE 0) a) +
        (Real.cos θ : ℂ) * (I * oneSum k μ Λ (gammaE k.succ) a) := by
  simp only [slopeAt, deriv_half, oneSum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The angle integral of the derivative at fixed momenta. -/
private theorem slope_ftc (μ Λ : ℝ) {a : Fin 3 → Fin 4 → ℝ} (ha : ∀ j, a j ≠ 0) :
    ∫ θ in Ioc (-(Real.pi / 2)) (Real.pi / 2), slopeAt k μ Λ θ a =
      lineInt μ Λ (gammaE k.succ) (linesAt k (Real.pi / 2) a) (fun j => castE (a j)) -
        lineInt μ Λ (gammaE k.succ) (linesAt k (-(Real.pi / 2)) a) fun j => castE (a j) := by
  have hd (θ : ℝ) : HasDerivAt (fun θ => lineInt μ Λ (gammaE k.succ) (linesAt k θ a)
      fun j => castE (a j)) (slopeAt k μ Λ θ a) θ :=
    hasDerivAt_lineInt μ Λ _ _ (X := fun θ => linesAt k θ a)
      fun j => hasDerivAt_axisLine k (ha j) θ
  have hc : Continuous fun θ => slopeAt k μ Λ θ a := by
    refine continuous_finsetSum _ fun i _ => continuous_lineInt μ Λ _ _ fun j => ?_
    have c0 (j : Fin 3) : Continuous fun θ => linesAt k θ a j := continuous_axisLine k (ha j)
    have c1 : Continuous fun θ => I • slashE (castE (circle' k θ)) := by
      have h' (μ : Fin 4) : Continuous fun θ => circle' k θ μ :=
        (continuous_apply μ).comp (continuous_circle' k)
      unfold slashE castE
      fun_prop
    simp only [inserted, Function.update_apply]
    split_ifs
    · exact ((c0 i).mul c1).mul (c0 i)
    · exact c0 j
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hc.intervalIntegrable _ _)

/-- **One axis.** -/
private theorem one_axis {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) :
    ∫ a, oneSum k μ Λ (gammaE k.succ) a =
      -I * ∫ a : Fin 3 → Fin 4 → ℝ, lineInt μ Λ (gammaE 0) (atRest a) fun j => castE (a j) := by
  have i (G : Spin) : Integrable fun a : Fin 3 → Fin 4 → ℝ =>
      lineInt μ Λ G (atRest a) fun j => castE (a j) := integrable_lineInt hμ hΛ G 1 none
  have h := half_circle (F := fun θ a => lineInt μ Λ (gammaE k.succ) (linesAt k θ a)
      fun j => castE (a j)) (J := slopeAt k μ Λ) (i (gammaE 0)) (i (gammaE k.succ))
    ((integrable_oneSum k hμ hΛ (gammaE k.succ)).const_mul I)
    ((integrable_oneSum k hμ hΛ (gammaE 0)).const_mul (-I)) (value_half k μ Λ)
    (slope_half k μ Λ) (by
      filter_upwards [ae_component_ne] with a ha
      exact slope_ftc k μ Λ fun j h => ha j 0 (by rw [h]; rfl))
  rw [integral_const_mul] at h
  rw [← h, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

/-- **Rotation of the external momentum**, at fixed photon regulators and real momenta. Both
integrals converge absolutely (`integrable_lineInt`). -/
theorem rotation (μ Λ : ℝ) (hμ : 0 < μ) (hΛ : μ ≤ Λ) :
    let G (f : (Fin 3 → Fin 4 → ℝ) → (Fin 4 → Fin 4) → ℂ) : ℂ := ∫ a : Fin 3 → Fin 4 → ℝ,
      (∏ j, photonReg μ Λ (sqC (photon (fun i => castE (a i)) j))) *
        ∑ ν, f a ν * box (photon fun i => castE (a i)) ν
    let S (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) := electron (castE (a j))
    G (fun a ν => ∑ j : Fin 3, trace (gammaE j.succ * lineOne (S a) ν j.succ)) =
      3 * G fun a ν => trace (slashE (restE 1) * lineWord ν (S a)) := by
  intro G S
  have e1 : G (fun a ν => ∑ j : Fin 3, trace (gammaE j.succ * lineOne (S a) ν j.succ)) =
      ∑ k : Fin 3, ∫ a, oneSum k μ Λ (gammaE k.succ) a := by
    rw [← integral_finsetSum _ fun k _ => integrable_oneSum k hμ hΛ (gammaE k.succ)]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [oneSum, lineInt, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [lineOne, Finset.mul_sum, trace_sum, Finset.sum_mul]
    rfl
  have e2 : (G fun a ν => trace (slashE (restE 1) * lineWord ν (S a))) = -I *
      ∫ a : Fin 3 → Fin 4 → ℝ, lineInt μ Λ (gammaE 0) (atRest a) fun j => castE (a j) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun a => ?_)
    have hs : slashE (restE 1) = -I • gammaE 0 := by
      simp [slashE, restE, Fin.sum_univ_four]
    simp only [hs, lineInt, smul_mul_assoc, trace_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  rw [e1, e2]
  simp only [one_axis _ hμ hΛ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end QED.FourLoop.InnerLight

end
