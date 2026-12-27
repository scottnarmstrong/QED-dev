/-
Released under Apache 2.0.
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite parts of integrals over the half line

The integral of `f` from `a` to `b` may diverge for `a → 0` and for `b → ∞`. A finite part is the
limit after two explicit functions of the end points, the counterterms, have been taken away. This
file contains the definition, the uniqueness, the comparison with a convergent integral, and the
rule for a sum of functions and a total derivative.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Inner

/-- The number `I` is the finite part of the integral of `f` over the positive half line, with
the counterterm `p` at zero and the counterterm `q` at infinity:
`∫ a..b f + p a - q b` tends to `I` for `a → 0` and `b → ∞`. -/
def Part (f p q : ℝ → ℝ) (I : ℝ) : Prop :=
  Tendsto (fun x : ℝ × ℝ => (∫ d in x.1..x.2, f d) + p x.1 - q x.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 I)

/-- Integrability on the compact intervals of the open half line. -/
def Local (f : ℝ → ℝ) : Prop := ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable f volume a b

theorem Local.of_continuousOn {f : ℝ → ℝ} (h : ContinuousOn f (Ioi 0)) : Local f :=
  fun _ _ ha hb => (h.mono fun _ hx => (lt_min ha hb).trans_le hx.1).intervalIntegrable

/-- A finite part is unique. -/
theorem Part.unique {f p q : ℝ → ℝ} {I J : ℝ} (h : Part f p q I) (h' : Part f p q J) : I = J :=
  tendsto_nhds_unique h h'

/-- Both end points may be assumed positive. -/
theorem ends_pos : ∀ᶠ x : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < x.1 ∧ 0 < x.2 :=
  (tendsto_fst.eventually self_mem_nhdsWithin).and (tendsto_snd.eventually (eventually_gt_atTop 0))

/-- Only the values on the open half line matter. -/
theorem Part.congr {f f' p p' q q' : ℝ → ℝ} {I : ℝ} (h : Part f p q I)
    (hf : ∀ d, 0 < d → f d = f' d) (hp : ∀ d, 0 < d → p d = p' d)
    (hq : ∀ d, 0 < d → q d = q' d) : Part f' p' q' I := by
  refine Tendsto.congr' ?_ h
  filter_upwards [ends_pos] with x hx
  rw [hp _ hx.1, hq _ hx.2]
  congr 2
  exact intervalIntegral.integral_congr fun d hd => hf d ((lt_min hx.1 hx.2).trans_le hd.1)

/-- **Existence and value of a finite part.** If `f` differs from the derivative of `p` by an
integrable function near zero, and from the derivative of `q` by an integrable function near
infinity, then the finite part exists. -/
theorem part_of {f p q m n : ℝ → ℝ} (hp : ∀ d, 0 < d → HasDerivAt p (m d) d)
    (hq : ∀ d, 0 < d → HasDerivAt q (n d) d) (hm : ContinuousOn m (Ioi 0))
    (hn : ContinuousOn n (Ioi 0)) (h₀ : IntegrableOn (fun d => f d - m d) (Ioc 0 1))
    (h₁ : IntegrableOn (fun d => f d - n d) (Ioi 1)) :
    Local f ∧ Part f p q (p 1 - q 1 + (∫ d in Ioc 0 1, (f d - m d)) +
      ∫ d in Ioi 1, (f d - n d)) := by
  have lm := Local.of_continuousOn hm
  have ln := Local.of_continuousOn hn
  have left {a : ℝ} (ha : 0 < a) : IntervalIntegrable f volume a 1 := by
    rcases le_total a 1 with h | h
    · have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
        (h₀.mono_set (Ioc_subset_Ioc_left ha.le))).add (lm a 1 ha one_pos)
      simpa using this
    · have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
        (h₁.mono_set Ioc_subset_Ioi_self)).symm.add (ln a 1 ha one_pos)
      simpa using this
  have hf : Local f := fun a b ha hb => (left ha).trans (left hb).symm
  refine ⟨hf, ?_⟩
  have t₀ : Tendsto (fun a => ∫ d in a..1, (f d - m d)) (𝓝[>] 0)
      (𝓝 (∫ d in Ioc 0 1, (f d - m d))) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun d => f d - m d) (a := 0) (b := 1)
      (by rwa [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc])
    have h := hc 0 left_mem_uIcc
    rw [ContinuousWithinAt, intervalIntegral.integral_of_le zero_le_one,
      uIcc_of_le zero_le_one] at h
    exact h.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset
      (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
  have t₁ := intervalIntegral_tendsto_integral_Ioi 1 h₁ tendsto_id
  have key := ((t₀.comp tendsto_fst).const_add (p 1 - q 1)).add (t₁.comp tendsto_snd)
  refine key.congr' ?_
  filter_upwards [ends_pos] with x hx
  have e₀ : ∫ d in x.1..1, m d = p 1 - p x.1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun d hd => hp d ((lt_min hx.1 one_pos).trans_le hd.1)) (lm _ _ hx.1 one_pos)
  have e₁ : ∫ d in (1 : ℝ)..x.2, n d = q x.2 - q 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun d hd => hq d ((lt_min one_pos hx.2).trans_le hd.1)) (ln _ _ one_pos hx.2)
  have e := intervalIntegral.integral_add_adjacent_intervals (hf _ _ hx.1 one_pos)
    (hf _ _ one_pos hx.2)
  simp only [Function.comp_apply, id]
  rw [intervalIntegral.integral_sub (hf _ _ hx.1 one_pos) (lm _ _ hx.1 one_pos),
    intervalIntegral.integral_sub (hf _ _ one_pos hx.2) (ln _ _ one_pos hx.2), e₀, e₁, ← e]
  ring

/-- A convergent integral is its own finite part, without counterterms. -/
theorem part_integral {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) :
    Local f ∧ Part f 0 0 (∫ d in Ioi 0, f d) := by
  have z (d : ℝ) (_ : 0 < d) : HasDerivAt (0 : ℝ → ℝ) ((0 : ℝ → ℝ) d) d := hasDerivAt_const d 0
  have hl := h.mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hr := h.mono_set (Ioi_subset_Ioi zero_le_one)
  have := part_of (f := f) z z continuousOn_const continuousOn_const (by simpa using hl)
    (by simpa using hr)
  refine ⟨this.1, ?_⟩
  have e : ∫ d in Ioi 0, f d = (∫ d in Ioc 0 1, f d) + ∫ d in Ioi 1, f d := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hl hr,
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  simpa [e] using this.2

/-- **A simple pole at zero.** The finite part with the counterterm `r * log d` is the convergent
integral of the function minus `r / (d * (d + 1))`. -/
theorem part_pole {f : ℝ → ℝ} {r : ℝ}
    (h : IntegrableOn (fun d => f d - r / (d * (d + 1))) (Ioi 0)) :
    Local f ∧ Part f (fun d => r * log d) 0 (∫ d in Ioi 0, (f d - r / (d * (d + 1)))) := by
  obtain ⟨hl, hp⟩ := part_integral h
  have hc : ContinuousOn (fun d : ℝ => r / (d * (d + 1))) (Ioi 0) := by
    refine continuousOn_const.div (by fun_prop) fun d hd => ?_
    have : 0 < d := hd
    positivity
  have lc := Local.of_continuousOn hc
  have hf : Local f := fun a b ha hb => by simpa using (hl a b ha hb).add (lc a b ha hb)
  refine ⟨hf, ?_⟩
  have t₀ : Tendsto (fun a : ℝ => r * log (a + 1)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun a : ℝ => r * log (a + 1)) 0 :=
      continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log (by simp))
    simpa [ContinuousAt] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t₁ : Tendsto (fun b : ℝ => r * (log b - log (b + 1))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun b : ℝ => 1 - (b + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id)).const_sub (1 : ℝ)
    have h₂ := (h₁.log one_ne_zero).const_mul r
    rw [log_one, mul_zero] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [← log_div hb.ne' (by positivity)]
    congr 2
    field_simp
    ring
  have key := (hp.add (t₀.comp tendsto_fst)).add (t₁.comp tendsto_snd)
  simp only [add_zero] at key
  refine Tendsto.congr' ?_ key
  filter_upwards [ends_pos] with x hx
  have e : ∫ d in x.1..x.2, r / (d * (d + 1)) =
      r * (log x.2 - log (x.2 + 1)) - r * (log x.1 - log (x.1 + 1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun d => r * (log d - log (d + 1)))
      (fun d hd => ?_) (lc _ _ hx.1 hx.2)
    have hd₀ : 0 < d := (lt_min hx.1 hx.2).trans_le hd.1
    refine (((hasDerivAt_log hd₀.ne').sub
      (((hasDerivAt_id d).add_const 1).log (by simp only [id]; positivity))).const_mul
        r).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  simp only [Function.comp_apply, Pi.zero_apply]
  rw [intervalIntegral.integral_sub (hf _ _ hx.1 hx.2) (lc _ _ hx.1 hx.2), e]
  ring

/-- **A sum of functions and a total derivative.** Let `f` be the sum of `c j * φ j` and of the
derivative of `g`. Then the finite part of `f` is the sum of the finite parts of the `φ j`, plus
the boundary term `g₁` at infinity, minus the boundary term `g₀` at zero. The boundary terms are
the limits of `g` after the counterterms have been taken into account. -/
theorem part_split {ι : Type*} [Fintype ι] {f p q g : ℝ → ℝ} {φ ζ κ : ι → ℝ → ℝ}
    {c I : ι → ℝ} {g₀ g₁ : ℝ} (hf : Local f) (hφ : ∀ j, Local (φ j))
    (hI : ∀ j, Part (φ j) (ζ j) (κ j) (I j))
    (hg : ∀ d, 0 < d → HasDerivAt g (f d - ∑ j, c j * φ j d) d)
    (h₀ : Tendsto (fun d => g d - p d + ∑ j, c j * ζ j d) (𝓝[>] 0) (𝓝 g₀))
    (h₁ : Tendsto (fun d => g d - q d + ∑ j, c j * κ j d) atTop (𝓝 g₁)) :
    Part f p q (∑ j, c j * I j + g₁ - g₀) := by
  have hs := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (hI j).const_mul (c j)
  refine Tendsto.congr' ?_ ((hs.add (h₁.comp tendsto_snd)).sub (h₀.comp tendsto_fst))
  filter_upwards [ends_pos] with x hx
  have lj (j : ι) : IntervalIntegrable (fun d => c j * φ j d) volume x.1 x.2 :=
    (hφ j _ _ hx.1 hx.2).const_mul (c j)
  have ls : IntervalIntegrable (fun d => ∑ j, c j * φ j d) volume x.1 x.2 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ => lj j
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun d hd => hg d ((lt_min hx.1 hx.2).trans_le hd.1)) ((hf _ _ hx.1 hx.2).sub ls)
  rw [intervalIntegral.integral_sub (hf _ _ hx.1 hx.2) ls,
    intervalIntegral.integral_finsetSum fun j _ => lj j] at e
  simp only [intervalIntegral.integral_const_mul] at e
  simp only [Function.comp_apply, mul_sub, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linarith

end Inner
end
end QED.ChainPilot.Twin.Space
