/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import QED.Polylog.FinitePartClass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import QED.Polylog.FinitePartCorner

/-!
# Finite parts under a change of the variable

In logarithmic coordinates let `σ` be increasing with `σ s = k s + α + O(exp (-η s))` at `+∞` and
`σ s = k' s + β + O(exp (η s))` at `-∞`, with the same rates for the derivative. If `H` has the
tails `P` at `-∞` and `Q` at `+∞`, the finite part of `H (σ s) σ' s` is that of `H` plus
`∫₀^α Q - ∫₀^β P` (`hasFPR_repar`), for all slopes. Slope `0` is a finite endpoint of the range of
`σ`; there the tail has to vanish, and `H` has to vanish off the range.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology

namespace QED.Polylog

variable {H σ σ' : ℝ → ℝ} {k k' α β : ℝ} {P Q : ℝ[X]}

/-- `g` is a polynomial up to an exponentially small error on `s ≥ 0`. -/
def ReparNear (g : ℝ → ℝ) (p : ℝ[X]) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ s, 0 ≤ s → |g s - p.eval s| ≤ C * exp (-(ε * s))

theorem ReparNear.const (c : ℝ) : ReparNear (fun _ => c) (C c) :=
  ⟨1, 0, one_pos, le_rfl, fun s _ => by simp⟩

theorem ReparNear.add {g h : ℝ → ℝ} {p q : ℝ[X]} (hg : ReparNear g p) (hh : ReparNear h q) :
    ReparNear (fun s => g s + h s) (p + q) := by
  obtain ⟨ε, C, h0, hC, h1⟩ := hg
  obtain ⟨δ, D, h0', hD, h2⟩ := hh
  refine ⟨min ε δ, C + D, lt_min h0 h0', add_nonneg hC hD, fun s hs => ?_⟩
  have e1 : exp (-(ε * s)) ≤ exp (-(min ε δ * s)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs))
  have e2 : exp (-(δ * s)) ≤ exp (-(min ε δ * s)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs))
  rw [eval_add, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((h1 s hs).trans (mul_le_mul_of_nonneg_left e1 hC))
    ((h2 s hs).trans (mul_le_mul_of_nonneg_left e2 hD)))

theorem ReparNear.mul {g h : ℝ → ℝ} {p q : ℝ[X]} (hg : ReparNear g p) (hh : ReparNear h q) :
    ReparNear (fun s => g s * h s) (p * q) := by
  obtain ⟨ε, C, h0, hC, h1⟩ := hg
  obtain ⟨δ, D, h0', hD, h2⟩ := hh
  obtain ⟨A, hA, h3⟩ := exists_poly_le_exp p (half_pos h0')
  obtain ⟨B, hB, h4⟩ := exists_poly_le_exp q (half_pos h0)
  set μ := min (ε / 2) (δ / 2) with hμ
  have hμ0 : 0 < μ := lt_min (half_pos h0) (half_pos h0')
  refine ⟨μ, C * D + C * B + A * D, hμ0, by positivity, fun s hs => ?_⟩
  have b1 := h1 s hs
  have b2 := h2 s hs
  have b3 := h3 s
  have b4 := h4 s
  rw [abs_of_nonneg hs] at b3 b4
  have m1 : μ * s ≤ ε / 2 * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs
  have m2 : μ * s ≤ δ / 2 * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs
  have p1 : 0 ≤ ε / 2 * s := by positivity
  have p2 : 0 ≤ δ / 2 * s := by positivity
  have t1 : exp (-(ε * s)) * exp (-(δ * s)) ≤ exp (-(μ * s)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have t2 : exp (-(ε * s)) * exp (ε / 2 * s) ≤ exp (-(μ * s)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have t3 : exp (δ / 2 * s) * exp (-(δ * s)) ≤ exp (-(μ * s)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  rw [eval_mul, show g s * h s - p.eval s * q.eval s =
    (g s - p.eval s) * (h s - q.eval s) + (g s - p.eval s) * q.eval s +
      p.eval s * (h s - q.eval s) by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)).trans ?_
    calc _ = C * D * (exp (-(ε * s)) * exp (-(δ * s))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t1 (by positivity)
  · refine (mul_le_mul b1 b4 (abs_nonneg _) (by positivity)).trans ?_
    calc _ = C * B * (exp (-(ε * s)) * exp (ε / 2 * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t2 (by positivity)
  · refine (mul_le_mul b3 b2 (abs_nonneg _) (by positivity)).trans ?_
    calc _ = A * D * (exp (δ / 2 * s) * exp (-(δ * s))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t3 (by positivity)

theorem ReparNear.comp {g : ℝ → ℝ} {p : ℝ[X]} (hg : ReparNear g p) (q : ℝ[X]) :
    ReparNear (fun s => q.eval (g s)) (q.comp p) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simpa only [eval_add, add_comp] using hq.add hr
  | monomial n c =>
    simp only [eval_monomial, monomial_comp]
    refine (ReparNear.const c).mul ?_
    induction n with
    | zero => simpa using ReparNear.const 1
    | succ n ih => simpa only [pow_succ] using ih.mul hg

theorem ReparNear.integrableOn {g : ℝ → ℝ} {p : ℝ[X]} (hg : ReparNear g p)
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    IntegrableOn (fun s => g s - p.eval s) (Ioi 0) := by
  obtain ⟨ε, C, h0, _, h1⟩ := hg
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 h0).const_mul C)
    (hm.sub p.continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [neg_mul]
  exact h1 s (le_of_lt hs)

theorem ReparNear.tendsto {g : ℝ → ℝ} {p : ℝ[X]} (hg : ReparNear g p) :
    Tendsto (fun s => g s - p.eval s) atTop (𝓝 0) := by
  obtain ⟨ε, C, h0, _, h1⟩ := hg
  have h2 : Tendsto (fun s => C * exp (-(ε * s))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop h0)).const_mul C
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop 0] with s hs using h1 s hs

/-- The data of a change of variable at the end `+∞`: slope `k` and constant `α`. -/
structure ReparEnd (σ σ' : ℝ → ℝ) (k α : ℝ) : Prop where
  slope : 0 ≤ k
  near : ReparNear σ (C k * X + C α)
  near' : ReparNear σ' (C k)

/-- One end of the change of variable. -/
theorem repar_right (hd : ∀ s, HasDerivAt σ (σ' s) s) (h0 : ∀ s, 0 ≤ σ' s)
    (hi : Function.Injective σ) (he : ReparEnd σ σ' k α)
    (hl : ∀ a b, IntervalIntegrable H volume a b)
    (hH : IntegrableOn (fun s => H s - Q.eval s) (Ioi 0))
    (hz : k = 0 → Q = 0 ∧ ∀ x, α < x → H x = 0) :
    IntegrableOn (fun s => H (σ s) * σ' s - (C k * Q.comp (C k * X + C α)).eval s) (Ioi 0) ∧
    ∫ s in Ioi 0, (H (σ s) * σ' s - (C k * Q.comp (C k * X + C α)).eval s) =
      (∫ s in Ioi 0, (H s - Q.eval s)) + (∫ u in (0)..α, Q.eval u) - ∫ u in (0)..σ 0, H u := by
  have hcont : Continuous σ := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hmono : StrictMono σ := (monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    fun s => by rw [(hd s).deriv]; exact h0 s).strictMono_of_injective hi
  have hm' : Measurable σ' := by
    have : σ' = deriv σ := funext fun s => (hd s).deriv.symm
    rw [this]; exact measurable_deriv σ
  have hQi (a b : ℝ) : IntervalIntegrable (fun u => Q.eval u) volume a b :=
    Q.continuous.intervalIntegrable a b
  have hQ1 : ReparNear (fun s => Q.eval (σ s) * σ' s) (Q.comp (C k * X + C α) * C k) :=
    (he.near.comp Q).mul he.near'
  -- integrability
  have i1 : IntegrableOn (fun s => H s - Q.eval s) (Ioi (σ 0)) := by
    rcases le_total 0 (σ 0) with h | h
    · exact hH.mono_set (Ioi_subset_Ioi h)
    · rw [← Ioc_union_Ioi_eq_Ioi h]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1
        ((hl _ _).sub (hQi _ _))).union hH
  have i2 : IntegrableOn (fun s => (H (σ s) - Q.eval (σ s)) * σ' s) (Ioi 0) := by
    have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s _ => (hd s).hasDerivWithinAt) hi.injOn (fun s => H s - Q.eval s)).1
      (i1.mono_set (image_subset_iff.2 fun s hs => hmono hs))
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [abs_of_nonneg (h0 s), smul_eq_mul, mul_comm]
  have i3 := hQ1.integrableOn (((Q.continuous.comp hcont).measurable.mul hm').aestronglyMeasurable)
  have i4 : IntegrableOn
      (fun s => H (σ s) * σ' s - (C k * Q.comp (C k * X + C α)).eval s) (Ioi 0) := by
    refine (i2.add i3).congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, eval_mul, eval_C]
    ring
  refine ⟨i4, ?_⟩
  -- the value on a finite interval
  have v1 (A : ℝ) (hA : 0 ≤ A) :
      ∫ s in (0)..A, (H (σ s) * σ' s - (C k * Q.comp (C k * X + C α)).eval s) =
        (∫ u in (0)..σ A, (H u - Q.eval u)) +
          ((∫ u in (0)..σ A, Q.eval u) - ∫ u in (0)..(k * A + α), Q.eval u) +
          (∫ u in (0)..α, Q.eval u) - ∫ u in (0)..σ 0, H u := by
    have him : σ '' Ioc 0 A = Ioc (σ 0) (σ A) := by
      refine Subset.antisymm (image_subset_iff.2 fun s hs => ⟨hmono hs.1, hmono.monotone hs.2⟩) ?_
      exact intermediate_value_Ioc hA hcont.continuousOn
    have c1 : IntervalIntegrable (fun s => H (σ s) * σ' s) volume 0 A := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hA]
      have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
        (fun s _ => (hd s).hasDerivWithinAt) hi.injOn H).1 (by
          rw [him]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono.monotone hA)).1 (hl _ _))
      refine this.congr_fun (fun s _ => ?_) measurableSet_Ioc
      simp only [abs_of_nonneg (h0 s), smul_eq_mul, mul_comm]
    have c2 : ∫ s in (0)..A, H (σ s) * σ' s = ∫ u in (σ 0)..(σ A), H u := by
      rw [intervalIntegral.integral_of_le hA, intervalIntegral.integral_of_le (hmono.monotone hA),
        ← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
          (fun s _ => (hd s).hasDerivWithinAt) hi.injOn H]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      simp only [abs_of_nonneg (h0 s), smul_eq_mul, mul_comm]
    have c3 : ∫ s in (0)..A, (C k * Q.comp (C k * X + C α)).eval s =
        ∫ u in α..(k * A + α), Q.eval u := by
      have := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := A)
        (f := fun u => Q.eval u) k α
      rw [mul_zero, zero_add, ← intervalIntegral.integral_const_mul] at this
      rw [← this]
      simp
    rw [intervalIntegral.integral_sub c1
      ((C k * Q.comp (C k * X + C α)).continuous.intervalIntegrable
      _ _), c2, c3, intervalIntegral.integral_sub (hl _ _) (hQi _ _),
      ← intervalIntegral.integral_interval_sub_left (hl 0 (σ A)) (hl 0 (σ 0)),
      ← intervalIntegral.integral_interval_sub_left (hQi 0 (k * A + α)) (hQi 0 α)]
    ring
  -- the limit
  have l1 : Tendsto (fun A => ∫ u in (0)..σ A, (H u - Q.eval u)) atTop
      (𝓝 (∫ s in Ioi 0, (H s - Q.eval s))) := by
    have hσ := he.near.tendsto
    simp only [eval_add, eval_mul, eval_C, eval_X] at hσ
    rcases he.slope.eq_or_lt with hk | hk
    · obtain ⟨hQ, hH0⟩ := hz hk.symm
      subst hQ
      rw [← hk] at hσ
      have h2 : Tendsto σ atTop (𝓝 α) := by simpa using hσ.add_const α
      have h3 := ((intervalIntegral.continuous_primitive hl 0).tendsto α).comp h2
      have h4 : ∫ s in Ioi 0, H s = ∫ u in (0)..α, H u := by
        rcases le_total 0 α with h | h
        · rw [intervalIntegral.integral_of_le h, ← Ioc_union_Ioi_eq_Ioi h,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (hl _ _))
              (integrableOn_zero.congr_fun (fun x hx => (hH0 x hx).symm) measurableSet_Ioi),
            setIntegral_eq_zero_of_forall_eq_zero (t := Ioi α) fun x hx => hH0 x hx, add_zero]
        · rw [setIntegral_eq_zero_of_forall_eq_zero (t := Ioi 0) fun x hx => hH0 x (h.trans_lt hx),
            intervalIntegral.integral_of_ge h,
            setIntegral_eq_zero_of_forall_eq_zero (t := Ioc α 0) fun x hx => hH0 x hx.1, neg_zero]
      simpa only [eval_zero, sub_zero, h4, Function.comp_def] using h3
    · have h2 : Tendsto σ atTop atTop := by
        have h3 : Tendsto (fun s => k * s + α) atTop atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hk)
        simpa using hσ.add_atTop h3
      exact intervalIntegral_tendsto_integral_Ioi 0 hH h2
  have l2 : Tendsto (fun A => (∫ u in (0)..σ A, Q.eval u) - ∫ u in (0)..(k * A + α), Q.eval u)
      atTop (𝓝 0) := by
    obtain ⟨r, hr⟩ := exists_poly_primitive Q
    simpa [hr] using (he.near.comp r).tendsto
  have l3 := ((l1.add l2).add_const (∫ u in (0)..α, Q.eval u)).sub_const (∫ u in (0)..σ 0, H u)
  rw [add_zero] at l3
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 i4 tendsto_id) (l3.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with A hA using (v1 A hA).symm

theorem repar_glue {F : ℝ → ℝ} (h1 : IntegrableOn (fun s => F (-s)) (Ioi 0))
    (h2 : IntegrableOn F (Ioi 0)) : Integrable F := by
  have h3 : IntegrableOn F (Iio 0) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := F) (s := Iio 0)
    refine this.1 ?_
    simpa [Function.comp_def] using h1
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact h3.union ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 h2)

theorem repar_total {G : ℝ → ℝ} (hG : Integrable G) :
    ∫ s, G s = (∫ s in Ioi 0, G (-s)) + ∫ s in Ioi 0, G s := by
  rw [integral_comp_neg_Ioi, neg_zero, intervalIntegral.integral_Iic_add_Ioi hG.integrableOn
    hG.integrableOn]

/-- **Change of the variable in a finite part**, in logarithmic coordinates. The end `-∞` is
described by `s ↦ -σ (-s)`. -/
theorem hasFPR_repar (hd : ∀ s, HasDerivAt σ (σ' s) s) (h0 : ∀ s, 0 ≤ σ' s)
    (hi : Function.Injective σ) (he : ReparEnd σ σ' k α)
    (he' : ReparEnd (fun s => -σ (-s)) (fun s => σ' (-s)) k' (-β))
    (hH : Integrable fun s => H s - logTailR P Q s)
    (hz : k = 0 → Q = 0 ∧ ∀ x, α < x → H x = 0) (hz' : k' = 0 → P = 0 ∧ ∀ x, x < β → H x = 0) :
    HasFPR (fun s => H (σ s) * σ' s) ((∫ s, (H s - logTailR P Q s)) +
      ((∫ u in (0)..α, Q.eval u) - ∫ u in (0)..β, P.eval u)) := by
  have hL (a b : ℝ) : IntervalIntegrable (logTailR P Q) volume a b := by
    unfold logTailR
    have := (Q.continuous.intervalIntegrable (μ := volume) a b)
    have h2 := (P - Q).continuous.intervalIntegrable (μ := volume) a b
    refine (this.add (h2.def'.indicator (measurableSet_Iio (a := (0 : ℝ)))
      |> intervalIntegrable_iff.2)).congr fun s _ => ?_
    by_cases hs : s < 0 <;> simp [hs, indicator]
  have hl (a b : ℝ) : IntervalIntegrable H volume a b :=
    (hH.intervalIntegrable.add (hL a b)).congr fun s _ => by simp
  have hr : IntegrableOn (fun s => H s - Q.eval s) (Ioi 0) :=
    hH.integrableOn.congr_fun (fun s hs => by
      simp [logTailR, not_lt.2 (le_of_lt (mem_Ioi.1 hs))]) measurableSet_Ioi
  have hn : Integrable fun s => H (-s) - logTailR P Q (-s) := hH.comp_neg
  have hr' : IntegrableOn (fun s => H (-s) - (P.comp (-X)).eval s) (Ioi 0) :=
    hn.integrableOn.congr_fun (fun s hs => by
      simp [logTailR, mem_Ioi.1 hs]) measurableSet_Ioi
  obtain ⟨a1, a2⟩ := repar_right hd h0 hi he hl hr hz
  have hd' (s : ℝ) : HasDerivAt (fun s => -σ (-s)) (σ' (-s)) s := by
    exact ((hd (-s)).comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring)
  obtain ⟨b1, b2⟩ := repar_right (H := fun s => H (-s)) (Q := P.comp (-X)) hd'
    (fun s => h0 _) (fun s t h => by simpa using hi (neg_injective h)) he'
    (fun a b => by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa only [neg_neg] using hl (-a) (-b)) hr'
    (fun h => ⟨by rw [(hz' h).1, zero_comp], fun x hx => (hz' h).2 _ (by linarith)⟩)
  set Q₁ : ℝ[X] := C k * Q.comp (C k * X + C α)
  set P₂ : ℝ[X] := C k' * (P.comp (-X)).comp (C k' * X + C (-β))
  set P₁ : ℝ[X] := P₂.comp (-X)
  set F : ℝ → ℝ := fun s => H (σ s) * σ' s - logTailR P₁ Q₁ s with hF
  have r1 : EqOn F (fun s => H (σ s) * σ' s - Q₁.eval s) (Ioi 0) := fun s hs => by
    simp [hF, logTailR, not_lt.2 (le_of_lt (mem_Ioi.1 hs))]
  have r2 : EqOn (fun s => F (-s))
      (fun s => H (-(-σ (-s))) * σ' (-s) - P₂.eval s) (Ioi 0) := fun s hs => by
    simp [hF, logTailR, mem_Ioi.1 hs, P₁]
  have c1 : IntegrableOn F (Ioi 0) := a1.congr_fun r1.symm measurableSet_Ioi
  have c2 : IntegrableOn (fun s => F (-s)) (Ioi 0) := b1.congr_fun r2.symm measurableSet_Ioi
  have hint : Integrable F := repar_glue c2 c1
  refine ⟨P₁, Q₁, hint, ?_⟩
  rw [repar_total hint, repar_total hH, setIntegral_congr_fun measurableSet_Ioi r1,
    setIntegral_congr_fun measurableSet_Ioi r2, a2, b2]
  have e1 : ∫ s in Ioi 0, (H s - logTailR P Q s) = ∫ s in Ioi 0, (H s - Q.eval s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp [logTailR, not_lt.2 (le_of_lt (mem_Ioi.1 hs))]
  have e2 : ∫ s in Ioi 0, (H (-s) - logTailR P Q (-s)) =
      ∫ s in Ioi 0, (H (-s) - (P.comp (-X)).eval s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by simp [logTailR, mem_Ioi.1 hs]
  have e3 : ∫ u in (0)..(-β), (P.comp (-X)).eval u = -∫ u in (0)..β, P.eval u := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := -β) (fun u => P.eval u)
    simp only [neg_neg, neg_zero] at this
    rw [← intervalIntegral.integral_symm, ← this]
    simp
  have e4 : ∫ u in (0)..(-σ (-0)), H (-u) = -∫ u in (0)..σ 0, H u := by
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
  rw [e1, e2, e3, e4]
  ring

/-- The converse on integrability: the tails of `H (σ s) σ' s` determine those of `H`. -/
theorem repar_right_symm (hd : ∀ s, HasDerivAt σ (σ' s) s) (h0 : ∀ s, 0 ≤ σ' s)
    (hi : Function.Injective σ) (he : ReparEnd σ σ' k α)
    (hH : IntegrableOn (fun s => H (σ s) * σ' s - (C k * Q.comp (C k * X + C α)).eval s) (Ioi 0)) :
    IntegrableOn (fun s => H s - Q.eval s) (σ '' Ioi 0) := by
  have hcont : Continuous σ := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hm' : Measurable σ' := by
    have : σ' = deriv σ := funext fun s => (hd s).deriv.symm
    rw [this]; exact measurable_deriv σ
  have hQ1 : ReparNear (fun s => Q.eval (σ s) * σ' s) (Q.comp (C k * X + C α) * C k) :=
    (he.near.comp Q).mul he.near'
  have i3 := hQ1.integrableOn (((Q.continuous.comp hcont).measurable.mul hm').aestronglyMeasurable)
  refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ => (hd s).hasDerivWithinAt) hi.injOn (fun s => H s - Q.eval s)).2 ?_
  refine (hH.sub i3).congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, abs_of_nonneg (h0 s), smul_eq_mul, eval_mul, eval_C]
  ring

/-- One half of the line, with a possible finite endpoint of the range. -/
theorem repar_half_symm (hd : ∀ s, HasDerivAt σ (σ' s) s) (h0 : ∀ s, 0 ≤ σ' s)
    (hi : Function.Injective σ) (he : ReparEnd σ σ' k α)
    (hH : IntegrableOn (fun s => H (σ s) * σ' s - (C k * Q.comp (C k * X + C α)).eval s) (Ioi 0))
    (hz : ∀ x, σ 0 < x → x ∉ σ '' Ioi 0 → H x = 0 ∧ Q = 0) :
    IntegrableOn (fun s => H s - Q.eval s) (Ioi (σ 0)) := by
  have h1 := repar_right_symm hd h0 hi he hH
  have hcont : Continuous σ := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hm : MeasurableSet (σ '' Ioi 0) :=
    measurableSet_Ioi.image_of_continuousOn_injOn hcont.continuousOn hi.injOn
  have h2 : IntegrableOn (fun s => H s - Q.eval s) (Ioi (σ 0) \ σ '' Ioi 0) :=
    integrableOn_zero.congr_fun (fun x hx => by
      obtain ⟨h3, h4⟩ := hz x hx.1 hx.2
      simp [h3, h4]) (measurableSet_Ioi.diff hm)
  exact (h1.union h2).mono_set fun x hx => by
    by_cases h : x ∈ σ '' Ioi 0
    exacts [.inl h, .inr ⟨hx, h⟩]

/-- Tails cut at `c` or at `0`. -/
theorem integrable_logTailR_of_halves {c : ℝ}
    (h1 : IntegrableOn (fun s => H s - Q.eval s) (Ioi c))
    (h2 : IntegrableOn (fun s => H s - P.eval s) (Iic c)) :
    Integrable fun s => H s - logTailR P Q s := by
  have hb (R : ℝ[X]) (u v : ℝ) : Integrable ((Ioc u v).indicator fun s => R.eval s) :=
    (integrable_indicator_iff measurableSet_Ioc).2
      (R.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h3 : Integrable fun s => H s - if s ≤ c then P.eval s else Q.eval s := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := c)]
    exact (h2.congr_fun (fun s hs => by simp [mem_Iic.1 hs]) measurableSet_Iic).union
      (h1.congr_fun (fun s hs => by simp [not_le.2 (mem_Ioi.1 hs)]) measurableSet_Ioi)
  refine ((h3.add (hb (P - Q) 0 c)).add (hb (Q - P) c 0)).congr ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs
  simp only [Pi.add_apply, indicator, mem_Ioc, logTailR]
  rcases lt_or_gt_of_ne hs with h | h
  · by_cases hc : s ≤ c
    · simp [h, h.not_gt, hc, hc.not_gt]
    · simp [h, h.not_gt, h.le, hc, not_le.1 hc]
  · by_cases hc : s ≤ c
    · simp [h, h.not_gt, hc, hc.not_gt]
    · simp [h.not_gt, h.not_ge, hc]

/-- **Change of the variable, converse**: integrability with tails of `H (σ s) σ' s` gives that of
`H`. Points off the range are allowed only where `H` and its tail vanish. -/
theorem integrable_repar_symm (hd : ∀ s, HasDerivAt σ (σ' s) s) (h0 : ∀ s, 0 ≤ σ' s)
    (hi : Function.Injective σ) (he : ReparEnd σ σ' k α)
    (he' : ReparEnd (fun s => -σ (-s)) (fun s => σ' (-s)) k' (-β))
    (hH : Integrable fun s => H (σ s) * σ' s -
      logTailR (C k' * P.comp (C k' * X + C β)) (C k * Q.comp (C k * X + C α)) s)
    (hz : ∀ x, σ 0 < x → x ∉ range σ → H x = 0 ∧ Q = 0)
    (hz' : ∀ x, x < σ 0 → x ∉ range σ → H x = 0 ∧ P = 0) :
    Integrable fun s => H s - logTailR P Q s := by
  have hcont : Continuous σ := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hmono : StrictMono σ := (monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    fun s => by rw [(hd s).deriv]; exact h0 s).strictMono_of_injective hi
  have hd' (s : ℝ) : HasDerivAt (fun s => -σ (-s)) (σ' (-s)) s :=
    ((hd (-s)).comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring)
  have h1 := repar_half_symm (H := H) (Q := Q) hd h0 hi he
    (hH.integrableOn.congr_fun (fun s hs => by
      simp [logTailR, not_lt.2 (le_of_lt (mem_Ioi.1 hs))]) measurableSet_Ioi)
    fun x hx hn => hz x hx fun ⟨s, hs⟩ => hn ⟨s, hmono.lt_iff_lt.1 (hs ▸ hx), hs⟩
  have hn : Integrable fun s => H (σ (-s)) * σ' (-s) -
      logTailR (C k' * P.comp (C k' * X + C β)) (C k * Q.comp (C k * X + C α)) (-s) :=
    hH.comp_neg
  have h2 := repar_half_symm (H := fun s => H (-s)) (Q := P.comp (-X)) hd' (fun s => h0 _)
    (fun s t h => by simpa using hi (neg_injective h)) he'
    (hn.integrableOn.congr_fun (fun s hs => by
      have e : -(k' * s + -β) = -(k' * s) + β := by ring
      simp [logTailR, mem_Ioi.1 hs, e]) measurableSet_Ioi) fun x hx hn => by
        obtain ⟨h3, h4⟩ := hz' (-x) (by simpa using neg_lt_neg hx) fun ⟨s, hs⟩ =>
          hn ⟨-s, by
            have : σ s < σ 0 := by rw [hs]; simpa using neg_lt_neg hx
            simpa using hmono.lt_iff_lt.1 this, by simp [hs]⟩
        exact ⟨h3, by rw [h4, zero_comp]⟩
  refine integrable_logTailR_of_halves h1 ((integrableOn_Iic_iff_integrableOn_Iio
    (by finiteness)).2 ?_)
  have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun s => H s - P.eval s) (s := Iio (σ 0))
  refine h3.1 (h2.congr_fun_ae ?_ |>.mono_set ?_)
  · exact .of_forall fun s => by simp
  · intro s hs
    have : -s < σ 0 := hs
    simp only [neg_zero, mem_Ioi]
    linarith

/-- The finite part of `H` from that of `H (σ s) σ' s`. -/
theorem hasFPR_repar_symm (hd : ∀ s, HasDerivAt σ (σ' s) s) (h0 : ∀ s, 0 ≤ σ' s)
    (hi : Function.Injective σ) (he : ReparEnd σ σ' k α)
    (he' : ReparEnd (fun s => -σ (-s)) (fun s => σ' (-s)) k' (-β))
    (hH : Integrable fun s => H (σ s) * σ' s -
      logTailR (C k' * P.comp (C k' * X + C β)) (C k * Q.comp (C k * X + C α)) s)
    (hz : ∀ x, σ 0 < x → x ∉ range σ → H x = 0 ∧ Q = 0)
    (hz' : ∀ x, x < σ 0 → x ∉ range σ → H x = 0 ∧ P = 0)
    (hk : k = 0 → Q = 0 ∧ ∀ x, α < x → H x = 0) (hk' : k' = 0 → P = 0 ∧ ∀ x, x < β → H x = 0)
    {c : ℝ} (hc : HasFPR (fun s => H (σ s) * σ' s) c) :
    HasFPR H (c - ((∫ u in (0)..α, Q.eval u) - ∫ u in (0)..β, P.eval u)) := by
  have h1 := integrable_repar_symm hd h0 hi he he' hH hz hz'
  exact ⟨P, Q, h1, eq_sub_of_add_eq ((hasFPR_repar hd h0 hi he he' h1 hk hk').unique hc)⟩

end QED.Polylog
