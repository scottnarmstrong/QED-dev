/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.MassIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The derivatives of the light-by-light integral in the photon mass

The mass `T` occurs only in the function `s / (s + T)`. Its derivative of order `k` in `T` is at
most `k! / T ^ k` times the function itself. So every bound of the integral gives a bound of all
derivatives, each one power of `T` better than the one before.

* `hasDerivAt_heavyDeriv`, `iteratedDeriv_heavyLbl`: the derivatives of `heavyLbl` are the integrals
  `heavyDeriv k`;
* `abs_iteratedDeriv_heavyLbl_le`: the derivative of order `k` is `O(T ^ (-a - k))`, and
  `heavyLbl_decays` is the case `a = 1/8`;
* `continuousOn_heavyLbl`, `measurable_indicator_heavyLbl`: the integral is continuous for `T ≥ 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl
open scoped Nat

namespace QED.FourLoop.LoopA

/-- The derivative of order `k` of `s / (s + T)` in `T`. -/
noncomputable def massPhotonDeriv (k : ℕ) (T s : ℝ) : ℝ :=
  (-1) ^ k * k ! * (s / (s + T) ^ (k + 1))

/-- The derivative of order `k` of `heavyLbl`, as an integral. -/
noncomputable def heavyDeriv (k : ℕ) (T : ℝ) : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain, integrand 1 q * photonSum (massPhotonDeriv k T) q

theorem massPhotonDeriv_zero (T : ℝ) : massPhotonDeriv 0 T = massPhoton T := by
  funext s
  simp [massPhotonDeriv, massPhoton]

theorem heavyDeriv_zero : heavyDeriv 0 = heavyLbl := by
  funext T
  unfold heavyDeriv heavyLbl
  rw [massPhotonDeriv_zero]

theorem measurable_massPhotonDeriv (k : ℕ) (T : ℝ) : Measurable (massPhotonDeriv k T) := by
  unfold massPhotonDeriv; fun_prop

theorem hasDerivAt_massPhotonDeriv (k : ℕ) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    HasDerivAt (fun T => massPhotonDeriv k T s) (massPhotonDeriv (k + 1) T s) T := by
  have h0 : s + T ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' T).const_add s).fun_pow (k + 1)).fun_inv
    (pow_ne_zero _ h0)).const_mul ((-1) ^ k * k ! * s)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · unfold massPhotonDeriv
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp only [massPhotonDeriv]
    ring

/-- The derivative of order `k` is at most `k! / T ^ k` times the function. -/
theorem abs_massPhotonDeriv_le (k : ℕ) {T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) :
    |massPhotonDeriv k T s| ≤ k ! * (T ^ k)⁻¹ * massPhoton T s := by
  have h0 : 0 < s + T := by positivity
  unfold massPhotonDeriv massPhoton
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ)), abs_of_nonneg (by positivity), mul_assoc]
  gcongr
  rw [pow_succ, ← div_div, div_eq_mul_inv (s / (s + T) ^ k), div_eq_mul_inv s, div_eq_mul_inv s]
  calc s * ((s + T) ^ k)⁻¹ * (s + T)⁻¹ ≤ s * (T ^ k)⁻¹ * (s + T)⁻¹ := by
        gcongr
        linarith
    _ = _ := by ring

/-- `s / (s + T)` decreases in `T`. -/
theorem massPhoton_anti {T T' s : ℝ} (hT : 0 < T) (h : T ≤ T') (hs : 0 ≤ s) :
    massPhoton T' s ≤ massPhoton T s := by
  unfold massPhoton; gcongr

theorem abs_photonSum_le_photonSum {P R : ℝ → ℝ} (h : ∀ s, 0 < s → |P s| ≤ R s)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) : |photonSum P q| ≤ photonSum R q := by
  have h1 := h _ (pow_pos hq.1 2)
  have h2 := h _ (pow_pos hq.2.1 2)
  have h3 := h _ (thirdSq_pos hq.1 hq.2.1 hq.2.2.1)
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 h2) h3)

theorem photonSum_const_mul (c : ℝ) (P : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    photonSum (fun s => c * P s) q = c * photonSum P q := by
  unfold photonSum; ring

theorem abs_photonSum_massPhotonDeriv_le (k : ℕ) {T : ℝ} (hT : 0 < T) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ domain) :
    |photonSum (massPhotonDeriv k T) q| ≤ k ! * (T ^ k)⁻¹ * photonSum (massPhoton T) q := by
  rw [← photonSum_const_mul]
  exact abs_photonSum_le_photonSum (fun s hs => abs_massPhotonDeriv_le k hT hs.le) hq

private theorem aestronglyMeasurable_term (k : ℕ) (T : ℝ) : AEStronglyMeasurable
    (fun q => integrand 1 q * photonSum (massPhotonDeriv k T) q) (volume.restrict domain) :=
  (integrableOn_lblMaster one_pos).aestronglyMeasurable.mul
    (measurable_photonSum (measurable_massPhotonDeriv k T)).aestronglyMeasurable

theorem integrableOn_heavyDeriv (k : ℕ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun q => integrand 1 q * photonSum (massPhotonDeriv k T) q) domain := by
  refine Integrable.mono' ((integrableOn_heavyLbl hT).norm.const_mul (k ! * (T ^ k)⁻¹))
    (aestronglyMeasurable_term k T) (ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_)
  have p0 := photonSum_nonneg (fun s hs => massPhoton_nonneg hT.le hs.le) hq
  rw [norm_mul, norm_mul, Real.norm_of_nonneg p0, mul_left_comm]
  gcongr
  exact abs_photonSum_massPhotonDeriv_le k hT hq

/-- **The derivatives of the integral in the photon mass.** -/
theorem hasDerivAt_heavyDeriv (k : ℕ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (heavyDeriv k) (heavyDeriv (k + 1) T) T := by
  have h2 : 0 < T / 2 := by positivity
  have hb := (integrableOn_heavyLbl h2).norm.const_mul ((k + 1)! * ((T / 2) ^ (k + 1))⁻¹)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball T (T / 2))
    (F := fun T q => integrand 1 q * photonSum (massPhotonDeriv k T) q)
    (F' := fun T q => integrand 1 q * photonSum (massPhotonDeriv (k + 1) T) q)
    (Metric.ball_mem_nhds T h2) (Eventually.of_forall fun T => aestronglyMeasurable_term k T)
    (integrableOn_heavyDeriv k hT) (aestronglyMeasurable_term (k + 1) T) ?_ hb ?_).2.const_mul _
  · refine ae_restrict_of_forall_mem measurableSet_domain fun q hq x hx => ?_
    have hx' : T / 2 < x := by
      have := abs_lt.1 (Metric.mem_ball.1 hx)
      linarith [this.1]
    have x0 := h2.trans hx'
    have p0 := photonSum_nonneg (fun s hs => massPhoton_nonneg h2.le hs.le) hq
    rw [norm_mul, norm_mul, Real.norm_of_nonneg p0, mul_left_comm]
    gcongr
    rw [Real.norm_eq_abs, ← photonSum_const_mul]
    refine abs_photonSum_le_photonSum (fun s hs => ?_) hq
    refine (abs_massPhotonDeriv_le (k + 1) x0 hs.le).trans ?_
    have := massPhoton_nonneg x0.le hs.le
    gcongr
    exact massPhoton_anti h2 hx'.le hs.le
  · refine ae_restrict_of_forall_mem measurableSet_domain fun q hq x hx => ?_
    have x0 : 0 < x := by
      have := abs_lt.1 (Metric.mem_ball.1 hx)
      linarith [this.1]
    exact (((hasDerivAt_massPhotonDeriv k x0 (pow_pos hq.1 2)).add
      (hasDerivAt_massPhotonDeriv k x0 (pow_pos hq.2.1 2))).add
      (hasDerivAt_massPhotonDeriv k x0 (thirdSq_pos hq.1 hq.2.1 hq.2.2.1))).const_mul _

theorem iteratedDeriv_heavyLbl (k : ℕ) {T : ℝ} (hT : 0 < T) :
    iteratedDeriv k heavyLbl T = heavyDeriv k T := by
  induction k generalizing T with
  | zero => rw [iteratedDeriv_zero, heavyDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv k heavyLbl =ᶠ[𝓝 T] heavyDeriv k := by
      filter_upwards [Ioi_mem_nhds hT] with x hx using ih hx
    rw [h.deriv_eq, (hasDerivAt_heavyDeriv k hT).deriv]

/-! ### The bounds -/

/-- **All derivatives for a heavy photon.** Every weight `(1 + Q₁² + Q₂²) ^ a` which the integrand
allows gives the bound `C k! T ^ (-a - k)`, with one constant for all orders. -/
theorem abs_heavyDeriv_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ha : Grows a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (T : ℝ), 0 < T →
      |heavyDeriv k T| ≤ C * k ! * ((T ^ k)⁻¹ * T ^ (-a)) := by
  refine ⟨1 / (24 * Real.pi) * (6 * ∫ q in domain, |integrand 1 q * grow a q.1 q.2.1|),
    by positivity, fun k T hT => ?_⟩
  unfold heavyDeriv
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (24 * Real.pi)), mul_assoc, mul_assoc]
  gcongr
  calc |∫ q in domain, integrand 1 q * photonSum (massPhotonDeriv k T) q|
      ≤ ∫ q in domain, 6 * (k ! * ((T ^ k)⁻¹ * T ^ (-a))) * |integrand 1 q * grow a q.1 q.2.1| := by
        refine norm_integral_le_of_norm_le
          (f := fun q => integrand 1 q * photonSum (massPhotonDeriv k T) q)
          (ha.norm.const_mul (6 * (k ! * ((T ^ k)⁻¹ * T ^ (-a))))) ?_
        refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
        have g0 : 0 ≤ grow a q.1 q.2.1 := by unfold grow; positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg g0]
        calc _ ≤ |integrand 1 q| *
              (k ! * (T ^ k)⁻¹ * (6 * (T ^ (-a) * grow a q.1 q.2.1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine (abs_photonSum_massPhotonDeriv_le k hT hq).trans ?_
              gcongr
              exact photonSum_massPhoton_le h0 h1 hT hq
          _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

theorem abs_iteratedDeriv_heavyLbl_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ha : Grows a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (T : ℝ), 0 < T →
      |iteratedDeriv k heavyLbl T| ≤ C * k ! * ((T ^ k)⁻¹ * T ^ (-a)) := by
  obtain ⟨C, hC, h⟩ := abs_heavyDeriv_le h0 h1 ha
  refine ⟨C, hC, fun k T hT => ?_⟩
  rw [iteratedDeriv_heavyLbl k hT]
  exact h k T hT

/-- **The decay for a heavy photon** with the exponent `1/8`, for each order. -/
theorem heavyLbl_decays (k : ℕ) :
    ∃ C, ∀ᶠ T in atTop, |iteratedDeriv k heavyLbl T| ≤ C * T ^ (-(1 / 8 : ℝ) - k) := by
  obtain ⟨C, -, h⟩ := abs_iteratedDeriv_heavyLbl_le (by norm_num) (by norm_num) grows_eighth
  refine ⟨C * k !, (eventually_gt_atTop 0).mono fun T hT => (h k T hT).trans_eq ?_⟩
  rw [Real.rpow_sub hT, Real.rpow_natCast]
  ring

/-! ### Continuity -/

/-- The integral is continuous down to the massless photon. -/
theorem continuousOn_heavyLbl : ContinuousOn heavyLbl (Ici 0) := by
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_of_dominated (F := fun T q => integrand 1 q * photonSum (massPhoton T) q)
    (bound := fun q => |integrand 1 q| * 3) (fun T _ => ?_) (fun T hT => ?_)
    ((integrableOn_lblMaster one_pos).norm.mul_const 3) ?_
  · have := aestronglyMeasurable_term 0 T
    rwa [massPhotonDeriv_zero] at this
  · refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    have := abs_photonSum_le (P := massPhoton T) (D := 1) hq fun s hs _ => by
      rw [abs_of_nonneg (massPhoton_nonneg hT hs.le)]
      have hT' : 0 ≤ T := hT
      exact (div_le_one (by positivity)).2 (by linarith)
    linarith
  · refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
    have c : ∀ s : ℝ, 0 < s → ContinuousOn (fun T => massPhoton T s) (Ici 0) := fun s hs =>
      continuousOn_const.div (by fun_prop) fun T hT => by
        have hT' : 0 ≤ T := hT
        positivity
    exact continuousOn_const.mul (((c _ (pow_pos hq.1 2)).add (c _ (pow_pos hq.2.1 2))).add
      (c _ (thirdSq_pos hq.1 hq.2.1 hq.2.2.1)))

theorem measurable_indicator_heavyLbl : Measurable ((Ici 0).indicator heavyLbl) :=
  continuousOn_heavyLbl.measurable_piecewise continuousOn_const measurableSet_Ici

end QED.FourLoop.LoopA
end
