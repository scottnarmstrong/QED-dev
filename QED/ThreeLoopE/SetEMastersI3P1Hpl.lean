/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLLowWeight
import QED.Polylog.HPLValues5
import QED.Polylog.HPLValuesAlt5A
import QED.Polylog.HPLValuesAlt5B
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.HPLAlt5Rel
import QED.Polylog.LiCalculus
import QED.Polylog.LiLimits
import QED.Polylog.Deriv

/-!
# The two final integrals of the weight-five I₃ period

After the factorization `Q = (1 - z)² / z` the derivative of the dotted I₃ integral is the
difference of two integrals over `z ∈ (0, 1)`. Their integrands are products of logarithms and
dilogarithms at `± z`. The shuffle product turns them into harmonic polylogarithms at `1`.
-/

public section

open Real Set MeasureTheory Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopE

/-- The tail `∫₀ᶻ (-log ζ) / (1 - ζ) dζ`. -/
@[expose] noncomputable def i3p1P (z : ℝ) : ℝ := Li₂ z + log z * log (1 - z)

/-- The weight-two function of the bubble-parameter integral. -/
@[expose] noncomputable def i3p1G (z : ℝ) : ℝ :=
  8 * Li₂ z + 12 * Li₂ (-z) - π ^ 2 / 3 - 5 * log z ^ 2 + 8 * (log z * log (1 - z)) +
    12 * (log z * log (1 + z))

/-- The numerator over `1 - z` in the second integral. -/
@[expose] noncomputable def i3p1E (z : ℝ) : ℝ :=
  3 * log z ^ 4 - 4 * (log z ^ 2 * Li₂ (-z)) - π ^ 2 / 3 * log z ^ 2 - 4 * log z ^ 3

/-- The integrand of the second integral. -/
@[expose] noncomputable def i3p1B (z : ℝ) : ℝ :=
  2 * log z ^ 3 * (log (1 - z) + log (1 + z)) / z + i3p1E z / (1 - z)

private theorem li2_eq (x : ℝ) : Li₂ x = Li 2 x := rfl

theorem i3p1P_eq_hpl {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : i3p1P z = -hpl [one, zero] z := by
  rw [hpl_one_zero hz, i3p1P, li2_eq]; ring

theorem i3p1G_eq_hpl {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    i3p1G z = -8 * hpl [one, zero] z + 12 * hpl [negOne, zero] z - 10 * hpl [zero, zero] z -
      π ^ 2 / 3 := by
  rw [hpl_one_zero hz, hpl_negOne_zero hz, hpl_zero_zero, i3p1G, li2_eq, li2_eq]; ring

private noncomputable def wA (z : ℝ) : ℝ :=
  -32 * hpl [one, zero, one, zero] z - 64 * hpl [one, one, zero, zero] z +
    24 * hpl [one, zero, negOne, zero] z + 48 * hpl [one, negOne, zero, zero] z +
    48 * hpl [negOne, one, zero, zero] z + 24 * hpl [negOne, zero, one, zero] z -
    60 * hpl [one, zero, zero, zero] z - 40 * hpl [zero, one, zero, zero] z -
    20 * hpl [zero, zero, one, zero] z - 2 * π ^ 2 / 3 * hpl [one, zero] z

private theorem wA_eq {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    -(2 * i3p1P z * i3p1G z) = wA z := by
  rw [i3p1P_eq_hpl hz, i3p1G_eq_hpl hz, wA]
  have e1 := hpl_mul_hpl [one, zero] [one, zero] hz
  have e2 := hpl_mul_hpl [one, zero] [negOne, zero] hz
  have e3 := hpl_mul_hpl [one, zero] [zero, zero] hz
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    at e1 e2 e3
  linear_combination -16 * e1 + 24 * e2 - 20 * e3

private theorem hasDerivAt_zero_cons (w : List Letter) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hpl (zero :: w)) (hpl w z / z) z := by
  have h := hasDerivAt_hpl_cons zero w hz
  rwa [show zero.kernel z * hpl w z = hpl w z / z by simp [kernel]; ring] at h

private theorem tendsto_zero_cons_one (w : List Letter) :
    Tendsto (hpl (zero :: w)) (𝓝[<] 1) (𝓝 (hpl (zero :: w) 1)) :=
  tendsto_hpl_one (by decide) w

private noncomputable def fA (z : ℝ) : ℝ :=
  -32 * hpl [zero, one, zero, one, zero] z - 64 * hpl [zero, one, one, zero, zero] z +
    24 * hpl [zero, one, zero, negOne, zero] z + 48 * hpl [zero, one, negOne, zero, zero] z +
    48 * hpl [zero, negOne, one, zero, zero] z + 24 * hpl [zero, negOne, zero, one, zero] z -
    60 * hpl [zero, one, zero, zero, zero] z - 40 * hpl [zero, zero, one, zero, zero] z -
    20 * hpl [zero, zero, zero, one, zero] z - 2 * π ^ 2 / 3 * hpl [zero, one, zero] z

private theorem hasDerivAt_fA {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt fA (-(2 * i3p1P z * i3p1G z) / z) z := by
  have d := fun w => hasDerivAt_zero_cons w hz
  have h := ((((((((((d [one, zero, one, zero]).const_mul (-32)).sub
    ((d [one, one, zero, zero]).const_mul 64)).add
    ((d [one, zero, negOne, zero]).const_mul 24)).add
    ((d [one, negOne, zero, zero]).const_mul 48)).add
    ((d [negOne, one, zero, zero]).const_mul 48)).add
    ((d [negOne, zero, one, zero]).const_mul 24)).sub
    ((d [one, zero, zero, zero]).const_mul 60)).sub
    ((d [zero, one, zero, zero]).const_mul 40)).sub
    ((d [zero, zero, one, zero]).const_mul 20)).sub
    ((d [one, zero]).const_mul (2 * π ^ 2 / 3))
  refine h.congr_deriv ?_
  rw [wA_eq hz, wA]; ring

/-- The first final integral, for a sign-definite integrand. -/
theorem i3p1_integral_A (hG : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ -(2 * i3p1P z * i3p1G z) / z) :
    IntervalIntegrable (fun z => -(2 * i3p1P z * i3p1G z) / z) volume 0 1 ∧
      ∫ z in (0 : ℝ)..1, -(2 * i3p1P z * i3p1G z) / z = 25 / 3 * π ^ 2 * zeta3 := by
  have t0 : ∀ w, ¬AllZero w → Tendsto (hpl w) (𝓝[>] 0) (𝓝 0) := fun w hw => tendsto_hpl_zero hw
  have h0 : Tendsto fA (𝓝[>] 0) (𝓝 0) := by
    have h := ((((((((((t0 [zero, one, zero, one, zero] (by decide)).const_mul (-32)).sub
      ((t0 [zero, one, one, zero, zero] (by decide)).const_mul 64)).add
      ((t0 [zero, one, zero, negOne, zero] (by decide)).const_mul 24)).add
      ((t0 [zero, one, negOne, zero, zero] (by decide)).const_mul 48)).add
      ((t0 [zero, negOne, one, zero, zero] (by decide)).const_mul 48)).add
      ((t0 [zero, negOne, zero, one, zero] (by decide)).const_mul 24)).sub
      ((t0 [zero, one, zero, zero, zero] (by decide)).const_mul 60)).sub
      ((t0 [zero, zero, one, zero, zero] (by decide)).const_mul 40)).sub
      ((t0 [zero, zero, zero, one, zero] (by decide)).const_mul 20)).sub
      ((t0 [zero, one, zero] (by decide)).const_mul (2 * π ^ 2 / 3))
    simp only [mul_zero, sub_zero, add_zero] at h
    exact h
  have h1 : Tendsto fA (𝓝[<] 1) (𝓝 (fA 1)) := by
    have t := tendsto_zero_cons_one
    exact ((((((((((t [one, zero, one, zero]).const_mul (-32)).sub
      ((t [one, one, zero, zero]).const_mul 64)).add
      ((t [one, zero, negOne, zero]).const_mul 24)).add
      ((t [one, negOne, zero, zero]).const_mul 48)).add
      ((t [negOne, one, zero, zero]).const_mul 48)).add
      ((t [negOne, zero, one, zero]).const_mul 24)).sub
      ((t [one, zero, zero, zero]).const_mul 60)).sub
      ((t [zero, one, zero, zero]).const_mul 40)).sub
      ((t [zero, zero, one, zero]).const_mul 20)).sub
      ((t [one, zero]).const_mul (2 * π ^ 2 / 3))
  have h := intervalIntegrable_and_integral_eq_of_nonneg' zero_lt_one
    (fun z hz => hasDerivAt_fA hz) hG h0 h1
  refine ⟨h.1, h.2.trans ?_⟩
  rw [fA, hpl_zero_one_zero_one_zero_at_one, hpl_zero_one_one_zero_zero_at_one,
    hpl_zero_one_zero_negOne_zero_at_one, hpl_zero_one_negOne_zero_zero_at_one,
    hpl_zero_negOne_one_zero_zero_at_one, hpl_zero_negOne_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_zero_at_one, hpl_zero_zero_one_zero_zero_at_one,
    hpl_zero_zero_zero_one_zero_at_one, hpl_zero_one_zero_at_one]
  ring

/-! ### The second integral -/

private noncomputable def wB (z : ℝ) : ℝ :=
  -84 * (hpl [zero, zero, zero, one] z + hpl [zero, zero, one, zero] z +
      hpl [zero, one, zero, zero] z + hpl [one, zero, zero, zero] z) +
    12 * (hpl [zero, zero, zero, negOne] z + hpl [zero, zero, negOne, zero] z +
      hpl [zero, negOne, zero, zero] z + hpl [negOne, zero, zero, zero] z) -
    24 * (hpl [one, zero, zero, negOne] z + hpl [zero, one, zero, negOne] z +
      hpl [zero, zero, one, negOne] z + hpl [zero, zero, negOne, one] z) -
    16 * (hpl [one, zero, negOne, zero] z + hpl [zero, one, negOne, zero] z +
      hpl [zero, negOne, one, zero] z + hpl [zero, negOne, zero, one] z) -
    8 * (hpl [one, negOne, zero, zero] z + hpl [negOne, one, zero, zero] z +
      hpl [negOne, zero, one, zero] z + hpl [negOne, zero, zero, one] z) +
    2 * π ^ 2 / 3 * (hpl [one, zero] z + hpl [zero, one] z) +
    24 * (hpl [one, zero, zero] z + hpl [zero, one, zero] z + hpl [zero, zero, one] z)

private theorem wB_eq {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    2 * log z ^ 3 * (log (1 - z) + log (1 + z)) +
      log (1 - z) * (12 * log z ^ 3 - 8 * (log z * Li₂ (-z)) + 4 * (log z ^ 2 * log (1 + z)) -
        2 * π ^ 2 / 3 * log z - 12 * log z ^ 2) = wB z := by
  have c1 : log (1 - z) = -hpl [one] z := by rw [hpl_one hz, neg_neg]
  have c2 : log (1 + z) = hpl [negOne] z := (hpl_negOne hz).symm
  have c3 : Li₂ (-z) = -hpl [zero, negOne] z := by rw [hpl_zero_negOne hz, neg_neg]; rfl
  have c4 : log z ^ 3 = 6 * hpl [zero, zero, zero] z := by rw [hpl_zero_zero_zero]; ring
  have c5 : log z ^ 2 = 2 * hpl [zero, zero] z := by rw [hpl_zero_zero]; ring
  rw [c1, c2, c3, c4, c5, ← hpl_zero z, wB]
  have s := fun u v => hpl_mul_hpl u v hz
  have e1 := s [zero, zero, zero] [one]
  have e2 := s [zero, zero, zero] [negOne]
  have e3 := s [zero] [one]
  have e4 := s [zero, one] [zero, negOne]
  have e5 := s [one, zero] [zero, negOne]
  have e6 := s [zero, zero] [one]
  have e7 := s [zero, zero, one] [negOne]
  have e8 := s [zero, one, zero] [negOne]
  have e9 := s [one, zero, zero] [negOne]
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    at e1 e2 e3 e4 e5 e6 e7 e8 e9
  linear_combination (-84) * e1 + 12 * e2 + (2 * π ^ 2 / 3 - 8 * hpl [zero, negOne] z) * e3
    - 8 * e4 - 8 * e5 + (24 - 8 * hpl [negOne] z) * e6 - 8 * e7 - 8 * e8 - 8 * e9

private noncomputable def fB (z : ℝ) : ℝ :=
  -84 * (hpl [zero, zero, zero, zero, one] z + hpl [zero, zero, zero, one, zero] z +
      hpl [zero, zero, one, zero, zero] z + hpl [zero, one, zero, zero, zero] z) +
    12 * (hpl [zero, zero, zero, zero, negOne] z + hpl [zero, zero, zero, negOne, zero] z +
      hpl [zero, zero, negOne, zero, zero] z + hpl [zero, negOne, zero, zero, zero] z) -
    24 * (hpl [zero, one, zero, zero, negOne] z + hpl [zero, zero, one, zero, negOne] z +
      hpl [zero, zero, zero, one, negOne] z + hpl [zero, zero, zero, negOne, one] z) -
    16 * (hpl [zero, one, zero, negOne, zero] z + hpl [zero, zero, one, negOne, zero] z +
      hpl [zero, zero, negOne, one, zero] z + hpl [zero, zero, negOne, zero, one] z) -
    8 * (hpl [zero, one, negOne, zero, zero] z + hpl [zero, negOne, one, zero, zero] z +
      hpl [zero, negOne, zero, one, zero] z + hpl [zero, negOne, zero, zero, one] z) +
    2 * π ^ 2 / 3 * (hpl [zero, one, zero] z + hpl [zero, zero, one] z) +
    24 * (hpl [zero, one, zero, zero] z + hpl [zero, zero, one, zero] z +
      hpl [zero, zero, zero, one] z)

private theorem hasDerivAt_fB {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt fB (wB z / z) z := by
  have d := fun w => hasDerivAt_zero_cons w hz
  have q := fun a b c e => (((d a).add (d b)).add (d c)).add (d e)
  have h := (((((((q [zero, zero, zero, one] [zero, zero, one, zero] [zero, one, zero, zero]
    [one, zero, zero, zero]).const_mul (-84)).add
    ((q [zero, zero, zero, negOne] [zero, zero, negOne, zero] [zero, negOne, zero, zero]
      [negOne, zero, zero, zero]).const_mul 12)).sub
    ((q [one, zero, zero, negOne] [zero, one, zero, negOne] [zero, zero, one, negOne]
      [zero, zero, negOne, one]).const_mul 24)).sub
    ((q [one, zero, negOne, zero] [zero, one, negOne, zero] [zero, negOne, one, zero]
      [zero, negOne, zero, one]).const_mul 16)).sub
    ((q [one, negOne, zero, zero] [negOne, one, zero, zero] [negOne, zero, one, zero]
      [negOne, zero, zero, one]).const_mul 8)).add
    (((d [one, zero]).add (d [zero, one])).const_mul (2 * π ^ 2 / 3))).add
    ((((d [one, zero, zero]).add (d [zero, one, zero])).add (d [zero, zero, one])).const_mul 24)
  refine h.congr_deriv ?_
  rw [wB]; ring

private theorem fB_limits : Tendsto fB (𝓝[>] 0) (𝓝 0) ∧ Tendsto fB (𝓝[<] 1) (𝓝 (fB 1)) := by
  have key : ∀ (l : Filter ℝ) (a : List Letter → ℝ),
      (∀ w, ¬AllZero (zero :: w) → Tendsto (hpl (zero :: w)) l (𝓝 (a (zero :: w)))) →
      Tendsto fB l (𝓝 (-84 * (a [zero, zero, zero, zero, one] + a [zero, zero, zero, one, zero] +
      a [zero, zero, one, zero, zero] + a [zero, one, zero, zero, zero]) +
    12 * (a [zero, zero, zero, zero, negOne] + a [zero, zero, zero, negOne, zero] +
      a [zero, zero, negOne, zero, zero] + a [zero, negOne, zero, zero, zero]) -
    24 * (a [zero, one, zero, zero, negOne] + a [zero, zero, one, zero, negOne] +
      a [zero, zero, zero, one, negOne] + a [zero, zero, zero, negOne, one]) -
    16 * (a [zero, one, zero, negOne, zero] + a [zero, zero, one, negOne, zero] +
      a [zero, zero, negOne, one, zero] + a [zero, zero, negOne, zero, one]) -
    8 * (a [zero, one, negOne, zero, zero] + a [zero, negOne, one, zero, zero] +
      a [zero, negOne, zero, one, zero] + a [zero, negOne, zero, zero, one]) +
    2 * π ^ 2 / 3 * (a [zero, one, zero] + a [zero, zero, one]) +
    24 * (a [zero, one, zero, zero] + a [zero, zero, one, zero] +
      a [zero, zero, zero, one]))) := by
    intro l a ha
    have q := fun u v w x hu hv hw hx => (((ha u hu).add (ha v hv)).add (ha w hw)).add (ha x hx)
    exact (((((((q [zero, zero, zero, one] [zero, zero, one, zero] [zero, one, zero, zero]
      [one, zero, zero, zero] (by decide) (by decide) (by decide) (by decide)).const_mul (-84)).add
      ((q [zero, zero, zero, negOne] [zero, zero, negOne, zero] [zero, negOne, zero, zero]
      [negOne, zero, zero, zero] (by decide) (by decide) (by decide) (by decide)).const_mul
        12)).sub
      ((q [one, zero, zero, negOne] [zero, one, zero, negOne] [zero, zero, one, negOne]
      [zero, zero, negOne, one] (by decide) (by decide) (by decide) (by decide)).const_mul
        24)).sub
      ((q [one, zero, negOne, zero] [zero, one, negOne, zero] [zero, negOne, one, zero]
      [zero, negOne, zero, one] (by decide) (by decide) (by decide) (by decide)).const_mul
        16)).sub
      ((q [one, negOne, zero, zero] [negOne, one, zero, zero] [negOne, zero, one, zero]
      [negOne, zero, zero, one] (by decide) (by decide) (by decide) (by decide)).const_mul 8)).add
      (((ha [one, zero] (by decide)).add (ha [zero, one] (by decide))).const_mul
        (2 * π ^ 2 / 3))).add
      ((((ha [one, zero, zero] (by decide)).add (ha [zero, one, zero] (by decide))).add
        (ha [zero, zero, one] (by decide))).const_mul 24)
  constructor
  · have h := key (𝓝[>] 0) (fun _ => 0) (fun w hw => tendsto_hpl_zero hw)
    simpa only [add_zero, mul_zero, sub_zero] using h
  · exact key (𝓝[<] 1) (fun w => hpl w 1) (fun w _ => tendsto_zero_cons_one w)

private theorem fB_one : fB 1 = 78 * zeta5 - π ^ 2 * zeta3 + 4 * π ^ 4 / 15 := by
  rw [fB, hpl_zero_zero_zero_zero_one_at_one, hpl_zero_zero_zero_one_zero_at_one,
    hpl_zero_zero_one_zero_zero_at_one, hpl_zero_one_zero_zero_zero_at_one,
    hpl_zero_zero_zero_zero_negOne_at_one, hpl_zero_zero_zero_negOne_zero_at_one,
    hpl_zero_zero_negOne_zero_zero_at_one, hpl_zero_negOne_zero_zero_zero_at_one,
    hpl_zero_one_zero_zero_negOne_at_one, hpl_zero_zero_one_zero_negOne_at_one,
    hpl_zero_zero_zero_one_negOne_at_one, hpl_zero_zero_zero_negOne_one_at_one,
    hpl_zero_one_zero_negOne_zero_at_one, hpl_zero_zero_one_negOne_zero_at_one,
    hpl_zero_zero_negOne_one_zero_at_one, hpl_zero_zero_negOne_zero_one_at_one,
    hpl_zero_one_negOne_zero_zero_at_one, hpl_zero_negOne_one_zero_zero_at_one,
    hpl_zero_negOne_zero_one_zero_at_one, hpl_zero_negOne_zero_zero_one_at_one,
    hpl_zero_one_zero_at_one, hpl_zero_zero_one_at_one, hpl_zero_one_zero_zero_at_one,
    hpl_zero_zero_one_zero_at_one, hpl_zero_zero_zero_one_at_one]
  ring

private noncomputable def gB (z : ℝ) : ℝ := fB z - log (1 - z) * i3p1E z

private theorem hasDerivAt_gB {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gB (i3p1B z) z := by
  have h0 : z ≠ 0 := hz.1.ne'
  have h1 : 1 - z ≠ 0 := by linarith [hz.2]
  have hl := hasDerivAt_log h0
  have hm := ((hasDerivAt_id z).const_sub 1).log h1
  have hLi := (hasDerivAt_Li₂ (x := -z) (by rw [abs_neg, abs_lt]; constructor <;> linarith [hz.1,
    hz.2]) (neg_ne_zero.2 h0)).comp z (hasDerivAt_neg z)
  have hE := ((((hl.pow 4).const_mul 3).sub (((hl.pow 2).mul hLi).const_mul 4)).sub
    ((hl.pow 2).const_mul (π ^ 2 / 3))).sub ((hl.pow 3).const_mul 4)
  have h := (hasDerivAt_fB hz).sub (hm.mul hE)
  refine h.congr_deriv ?_
  rw [← wB_eq hz, i3p1B, i3p1E]
  simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply, id_eq, sub_neg_eq_add]
  norm_num
  field_simp
  ring

private theorem tendsto_gB_zero : Tendsto gB (𝓝[>] 0) (𝓝 0) := by
  have hz : ∀ (n : ℕ), Tendsto (fun z : ℝ => log z ^ n * log (1 - z)) (𝓝[>] 0) (𝓝 0) := by
    intro n
    have h := tendsto_hpl_mul_hpl_zero (u := List.replicate n zero) (v := [one])
      (fun h => absurd h.2 (by decide))
    have h' := h.const_mul (n.factorial : ℝ)
    rw [mul_zero] at h'
    have h'' := h'.neg
    rw [neg_zero] at h''
    refine h''.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z hz
    rw [hpl_one hz, hpl_of_allZero (w := List.replicate n zero)
      (fun a ha => (List.mem_replicate.1 ha).2), List.length_replicate]
    have := Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero
    field_simp
  have hL : Tendsto (fun z : ℝ => Li₂ (-z)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (hasDerivAt_Li₂_zero.continuousAt.tendsto).comp
      (show Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) by simpa using (continuous_neg.tendsto (0 : ℝ)))
    simpa [Function.comp_def] using hc.mono_left nhdsWithin_le_nhds
  have h := fB_limits.1.sub ((((hz 4).const_mul 3).sub (((hz 2).mul hL).const_mul 4)).sub
    ((hz 2).const_mul (π ^ 2 / 3)) |>.sub ((hz 3).const_mul 4))
  simp only [mul_zero, sub_zero] at h
  refine h.congr fun z => ?_
  rw [gB, i3p1E]; ring

private theorem tendsto_gB_one : Tendsto gB (𝓝[<] 1) (𝓝 (fB 1)) := by
  have hz : Tendsto (fun z : ℝ => log z * log (1 - z)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_mul_log_one_sub_of_abs_le (C := 2) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with z hz
    have h := abs_log_one_sub_le (x := 1 - z) (by linarith [hz.2]) (by linarith [hz.1])
    rwa [sub_sub_cancel] at h
  have hl : Tendsto log (𝓝[<] 1) (𝓝 0) := by
    have := (continuousAt_log one_ne_zero).tendsto
    rw [log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hL := tendsto_Li_neg_one_left (k := 2) le_rfl
  have hR := (((hl.pow 3).const_mul 3).sub ((hl.mul hL).const_mul 4)).sub
    (hl.const_mul (π ^ 2 / 3)) |>.sub ((hl.pow 2).const_mul 4)
  have h := fB_limits.2.sub (hz.mul hR)
  rw [zero_mul, sub_zero] at h
  refine h.congr fun z => ?_
  rw [gB, i3p1E, li2_eq]; ring

/-- The second final integral, for an integrable integrand. -/
theorem i3p1_integral_B (hi : IntervalIntegrable i3p1B volume 0 1) :
    ∫ z in (0 : ℝ)..1, i3p1B z = 78 * zeta5 - π ^ 2 * zeta3 + 4 * π ^ 4 / 15 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun z hz => hasDerivAt_gB hz) hi tendsto_gB_zero tendsto_gB_one, sub_zero, fB_one]

end QED.ThreeLoopE
