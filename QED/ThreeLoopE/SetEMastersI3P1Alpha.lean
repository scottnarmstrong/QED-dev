/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3P1XInt
import QED.TwoLoop.UnitXXiDeriv
import QED.Polylog.Reflection
import QED.Polylog.DilogPM
import QED.Polylog.HPLCalculus
import QED.Polylog.LiCalculus

/-!
# The `α`-integrals of the dotted I₃ period

At fixed `Q = (1 - z)² / z` the density in `α` is `1 / (1 + α)` for `α > Q` and has the three
poles `-1`, `(1 - z) / z`, `z - 1` for `α < Q`. Its integral is `-2 z log z / (1 + z)`, and the
integral with the logarithm of the third invariant is a combination of dilogarithms at `± z`.
The intermediate letter `1 - z + z²` disappears through one five-term identity.
-/

public section

open Real Set MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitXXi

namespace QED.ThreeLoopE

/-- The logarithm accompanying the density in `α`. -/
@[expose] noncomputable def i3p1Lam (Q a : ℝ) : ℝ :=
  2 * log (i3p1M Q a) - log (Q * (1 + a) - a ^ 2)

/-- The value of the logarithmic `α`-integral. -/
@[expose] noncomputable def i3p1Y (z : ℝ) : ℝ :=
  (2 * (1 - z) * (log z * (log (1 - z) + log (1 + z))) +
    z * (3 * log z ^ 2 - 4 * Li₂ (-z) - π ^ 2 / 3)) / (1 + z)

section Fixed

variable {z : ℝ}

private theorem quad_eq (hz : z ∈ Ioo (0 : ℝ) 1) (a : ℝ) :
    i3p1Q z * (1 + a) - a ^ 2 = (1 - z - z * a) * (a + 1 - z) / z := by
  have := hz.1.ne'
  unfold i3p1Q
  field_simp
  ring

private theorem Q_lt (hz : z ∈ Ioo (0 : ℝ) 1) : i3p1Q z < (1 - z) / z := by
  unfold i3p1Q
  exact (div_lt_div_iff_of_pos_right hz.1).2 (by nlinarith [hz.1, hz.2])

private theorem l1_pos (hz : z ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : a < (1 - z) / z) :
    0 < 1 - z - z * a := by
  have := (lt_div_iff₀ hz.1).1 ha
  linarith

private theorem weight_low (hz : z ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Ioo 0 (i3p1Q z)) :
    i3p1W (i3p1Q z) a = 1 / (1 + a) + z ^ 2 / ((1 + z) * (1 - z - z * a)) -
        1 / ((1 + z) * (a + 1 - z)) ∧
      i3p1Lam (i3p1Q z) a = log (1 - z - z * a) + log (a + 1 - z) - log z := by
  have hz0 := hz.1
  have h1 := l1_pos hz (ha.2.trans (Q_lt hz))
  have h2 : 0 < a + 1 - z := by linarith [ha.1, hz.2]
  have ha0 := ha.1
  have hM : i3p1M (i3p1Q z) a = i3p1Q z * (1 + a) - a ^ 2 :=
    max_eq_right (by nlinarith [ha.2, ha.1])
  constructor
  · rw [i3p1W, hM, quad_eq hz]
    have h1' := h1.ne'
    have h2' := h2.ne'
    have h3 : (1 + z) ≠ 0 := by positivity
    have h4 : (1 + a) ≠ 0 := by positivity
    rw [div_add_div _ _ h4 (mul_ne_zero h3 h1'),
      div_sub_div _ _ (mul_ne_zero h4 (mul_ne_zero h3 h1')) (mul_ne_zero h3 h2'),
      ← mul_div_assoc, div_div_eq_mul_div, div_eq_div_iff
        (mul_ne_zero h4 (mul_ne_zero h1' h2'))
        (mul_ne_zero (mul_ne_zero h4 (mul_ne_zero h3 h1')) (mul_ne_zero h3 h2'))]
    ring
  · rw [i3p1Lam, hM, quad_eq hz, log_div (mul_pos h1 h2).ne' hz0.ne', log_mul h1.ne' h2.ne']
    ring

private theorem weight_high (hz : z ∈ Ioo (0 : ℝ) 1) {a : ℝ}
    (ha : a ∈ Ioo (i3p1Q z) ((1 - z) / z)) :
    i3p1W (i3p1Q z) a = 1 / (1 + a) ∧
      i3p1Lam (i3p1Q z) a = 2 * log a - log (1 - z - z * a) - log (a + 1 - z) + log z := by
  have hz0 := hz.1
  have hQ := i3p1Q_pos hz
  have ha0 : 0 < a := hQ.trans ha.1
  have h1 := l1_pos hz ha.2
  have h2 : 0 < a + 1 - z := by linarith [hz.2]
  have hM : i3p1M (i3p1Q z) a = a := max_eq_left (by nlinarith [ha.1])
  constructor
  · rw [i3p1W, hM]
    field_simp
  · rw [i3p1Lam, hM, quad_eq hz, log_div (mul_pos h1 h2).ne' hz0.ne', log_mul h1.ne' h2.ne']
    ring

private theorem end_facts (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - z + z ^ 2 ∧ 1 + i3p1Q z = (1 - z + z ^ 2) / z ∧
      1 - z - z * i3p1Q z = z * (1 - z) ∧ i3p1Q z + 1 - z = (1 - z) / z := by
  have hz0 := hz.1.ne'
  refine ⟨by nlinarith [hz.1, hz.2], ?_, ?_, ?_⟩ <;> unfold i3p1Q <;> field_simp <;> ring

/-- The density in `α` integrates to `-2 z log z / (1 + z)`. -/
theorem i3p1_integral_W (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (i3p1W (i3p1Q z)) volume 0 ((1 - z) / z) ∧
      ∫ a in (0 : ℝ)..(1 - z) / z, i3p1W (i3p1Q z) a = 2 * z / (1 + z) * (-log z) := by
  have hz0 := hz.1
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith
  have hQ := i3p1Q_pos hz
  have hQl := Q_lt hz
  obtain ⟨hh, f1, f2, f3⟩ := end_facts hz
  have hW : ∀ a : ℝ, 0 < a → 0 ≤ i3p1W (i3p1Q z) a := fun a ha => by
    have : 0 < i3p1M (i3p1Q z) a := ha.trans_le (le_max_left _ _)
    unfold i3p1W; positivity
  have dl : ∀ a ∈ Icc 0 (i3p1Q z), HasDerivAt (fun a => log (1 + a) -
      z / (1 + z) * log (1 - z - z * a) - 1 / (1 + z) * log (a + 1 - z))
      (1 / (1 + a) + z ^ 2 / ((1 + z) * (1 - z - z * a)) - 1 / ((1 + z) * (a + 1 - z))) a := by
    intro a ha
    have p0 : 0 < 1 + a := by linarith [ha.1]
    have p1 := l1_pos hz (ha.2.trans_lt hQl)
    have p2 : 0 < a + 1 - z := by linarith [ha.1]
    have d0 := ((hasDerivAt_id a).const_add 1).log p0.ne'
    have d1 := (((hasDerivAt_id a).const_mul z).const_sub (1 - z)).log p1.ne'
    have d2 := (((hasDerivAt_id a).add_const 1).sub_const z).log p2.ne'
    refine ((d0.sub (d1.const_mul (z / (1 + z)))).sub (d2.const_mul (1 / (1 + z)))).congr_deriv ?_
    have p1' := p1.ne'
    have p2' := p2.ne'
    simp only [id_eq, mul_one]
    field_simp
    ring
  have dh : ∀ a ∈ Icc (i3p1Q z) ((1 - z) / z), HasDerivAt (fun a => log (1 + a))
      (1 / (1 + a)) a := by
    intro a ha
    have p0 : 0 < 1 + a := by linarith [ha.1]
    exact ((hasDerivAt_id a).const_add 1).log p0.ne'
  have i1 := intervalIntegrable_and_integral_eq_of_nonneg' hQ
    (f := i3p1W (i3p1Q z))
    (fun a ha => (dl a ⟨ha.1.le, ha.2.le⟩).congr_deriv (weight_low hz ha).1.symm)
    (fun a ha => hW a ha.1)
    ((dl 0 ⟨le_rfl, hQ.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((dl _ ⟨hQ.le, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have i2 := intervalIntegrable_and_integral_eq_of_nonneg' hQl
    (f := i3p1W (i3p1Q z))
    (fun a ha => (dh a ⟨ha.1.le, ha.2.le⟩).congr_deriv (weight_high hz ha).1.symm)
    (fun a ha => hW a (hQ.trans ha.1))
    ((dh _ ⟨le_rfl, hQl.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((dh _ ⟨hQl.le, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨i1.1.trans i2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1.1 i2.1, i1.2, i2.2, f2, f3,
    show 1 + (1 - z) / z = z⁻¹ by field_simp; ring, log_inv, log_mul hz0.ne' h1.ne',
    log_div h1.ne' hz0.ne']
  simp only [add_zero, log_one, mul_zero, sub_zero, zero_add]
  field_simp
  ring

/-- The five-term identity for the letter `1 - z + z²`. -/
private theorem five_term (hz : z ∈ Ioo (0 : ℝ) 1) :
    Li₂ (z / (1 - z + z ^ 2)) + Li₂ (1 - z + z ^ 2) - Li₂ (z ^ 2 / (1 - z + z ^ 2)) =
      π ^ 2 / 6 - log z * log (1 - z + z ^ 2) := by
  set F : ℝ → ℝ := fun z => Li₂ (z / (1 - z + z ^ 2)) + Li₂ (1 - z + z ^ 2) -
    Li₂ (z ^ 2 / (1 - z + z ^ 2)) + log z * log (1 - z + z ^ 2) with hF
  have hh : ∀ y ∈ Ioc (0 : ℝ) 1, 0 < 1 - y + y ^ 2 := fun y hy => by nlinarith [hy.1, hy.2]
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 y := by
    intro y hy
    have y0 := hy.1
    have y1 : 0 < 1 - y := sub_pos.2 hy.2
    have h0 := hh y ⟨hy.1, hy.2.le⟩
    have dh := ((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_id y).pow 2)
    have r1 : y / (1 - y + y ^ 2) < 1 := (div_lt_one h0).2 (by nlinarith [pow_pos y1 2])
    have r2 : y ^ 2 / (1 - y + y ^ 2) < 1 := (div_lt_one h0).2 (by linarith)
    have r3 : 1 - y + y ^ 2 < 1 := by nlinarith
    have s1 : 0 < y / (1 - y + y ^ 2) := by positivity
    have s2 : 0 < y ^ 2 / (1 - y + y ^ 2) := by positivity
    have d1 := hasDerivAt_Li₂_comp ((hasDerivAt_id y).div dh h0.ne')
      (abs_lt.2 ⟨by simp only [Pi.div_apply, Pi.add_apply, Pi.pow_apply, id_eq]; linarith, r1⟩)
      s1.ne'
    have d2 := hasDerivAt_Li₂_comp dh
      (abs_lt.2 ⟨by simp only [Pi.add_apply, Pi.pow_apply, id_eq]; linarith, r3⟩) h0.ne'
    have d3 := hasDerivAt_Li₂_comp (((hasDerivAt_id y).pow 2).div dh h0.ne')
      (abs_lt.2 ⟨by simp only [Pi.div_apply, Pi.add_apply, Pi.pow_apply, id_eq]; linarith, r2⟩)
      s2.ne'
    have d4 := (hasDerivAt_log y0.ne').mul (dh.log h0.ne')
    have h := ((d1.add d2).sub d3).add d4
    have e1 : log (1 - y / (1 - y + y ^ 2)) = 2 * log (1 - y) - log (1 - y + y ^ 2) := by
      rw [show 1 - y / (1 - y + y ^ 2) = (1 - y) ^ 2 / (1 - y + y ^ 2) by field_simp; ring,
        log_div (by positivity) h0.ne', log_pow]
      norm_num
    have e2 : log (1 - (1 - y + y ^ 2)) = log y + log (1 - y) := by
      rw [show 1 - (1 - y + y ^ 2) = y * (1 - y) by ring, log_mul y0.ne' y1.ne']
    have e3 : log (1 - y ^ 2 / (1 - y + y ^ 2)) = log (1 - y) - log (1 - y + y ^ 2) := by
      rw [show 1 - y ^ 2 / (1 - y + y ^ 2) = (1 - y) / (1 - y + y ^ 2) by field_simp; ring,
        log_div y1.ne' h0.ne']
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, Pi.add_apply, Pi.pow_apply, id_eq, e1, e2, e3]
    have h0' := h0.ne'
    field_simp
    ring
  have hlim : Tendsto F (𝓝[<] 1) (𝓝 (π ^ 2 / 6)) := by
    have hu : ∀ {g : ℝ → ℝ}, ContinuousAt g 1 → g 1 = 1 →
        (∀ y ∈ Ioo (0 : ℝ) 1, g y ∈ Icc (-1 : ℝ) 1) →
        Tendsto (fun y => Li₂ (g y)) (𝓝[<] 1) (𝓝 (π ^ 2 / 6)) := by
      intro g hg h1 hm
      have hc := continuousOn_Li₂ 1 (by norm_num)
      have ht : Tendsto g (𝓝[<] 1) (𝓝[Icc (-1) 1] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := hg.tendsto
          rw [h1] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with y hy
          exact hm y hy
      have := hc.tendsto.comp ht
      rwa [Li₂_one] at this
    have t1 := hu (g := fun y => y / (1 - y + y ^ 2))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num) (fun y hy => by
        have h0 := hh y ⟨hy.1, hy.2.le⟩
        have := hy.1
        exact ⟨by linarith [show 0 < y / (1 - y + y ^ 2) by positivity],
          (div_le_one h0).2 (by nlinarith [sq_nonneg (1 - y)])⟩)
    have t2 := hu (g := fun y => 1 - y + y ^ 2) (by fun_prop) (by norm_num) (fun y hy => by
        have h0 := hh y ⟨hy.1, hy.2.le⟩
        exact ⟨by linarith, by nlinarith [hy.1, hy.2]⟩)
    have t3 := hu (g := fun y => y ^ 2 / (1 - y + y ^ 2))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num) (fun y hy => by
        have h0 := hh y ⟨hy.1, hy.2.le⟩
        have := hy.1
        exact ⟨by linarith [show 0 < y ^ 2 / (1 - y + y ^ 2) by positivity],
          (div_le_one h0).2 (by linarith [hy.2])⟩)
    have t4 : Tendsto (fun y : ℝ => log y * log (1 - y + y ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      have c : ContinuousAt (fun y : ℝ => log y * log (1 - y + y ^ 2)) 1 :=
        (continuousAt_log one_ne_zero).mul (ContinuousAt.log (by fun_prop) (by norm_num))
      have := c.tendsto
      simp only [log_one, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h := ((t1.add t2).sub t3).add t4
    simpa only [add_sub_cancel_right, add_zero] using h
  have h := HPL.eq_of_hasDerivAt_zero_of_tendsto_left zero_lt_one hd hlim z hz
  simp only [hF] at h
  linarith

/-- The fundamental theorem of calculus for a derivative bounded below. -/
private theorem integral_of_lower {F f : ℝ → ℝ} {a b A B C : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hf : ∀ x ∈ Ioo a b, -C ≤ f x)
    (h0 : Tendsto F (𝓝[>] a) (𝓝 A)) (h1 : Tendsto F (𝓝[<] b) (𝓝 B)) :
    IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = B - A := by
  have hc : ∀ x, Tendsto (fun x : ℝ => C * x) (𝓝 x) (𝓝 (C * x)) := fun x =>
    (continuous_const.mul continuous_id).tendsto x
  have h := intervalIntegrable_and_integral_eq_of_nonneg' (F := fun x => F x + C * x)
    (f := fun x => f x + C) hab
    (fun x hx => ((hd x hx).add ((hasDerivAt_id x).const_mul C)).congr_deriv (by simp))
    (fun x hx => by linarith [hf x hx]) (h0.add ((hc a).mono_left nhdsWithin_le_nhds))
    (h1.add ((hc b).mono_left nhdsWithin_le_nhds))
  have hi : IntervalIntegrable f volume a b :=
    (h.1.sub (intervalIntegrable_const (c := C))).congr
      (fun x _ => by simp)
  refine ⟨hi, ?_⟩
  have := h.2
  rw [intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at this
  linarith

private noncomputable def fHigh (z a : ℝ) : ℝ :=
  log (1 + a) ^ 2 / 2 + 2 * Li₂ (1 / (1 + a)) + Li₂ (z * (1 + a)) + log z * log (1 + a) -
    Li₂ (z / (1 + a))

private theorem hasDerivAt_fHigh (hz : z ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha0 : 0 < a)
    (ha : a < (1 - z) / z) :
    HasDerivAt (fHigh z)
      (1 / (1 + a) * (2 * log a - log (1 - z - z * a) - log (a + 1 - z) + log z)) a := by
  have hz0 := hz.1
  have p1 := l1_pos hz ha
  have p2 : 0 < a + 1 - z := by linarith [hz.2]
  have p0 : 0 < 1 + a := by linarith
  have dv := (hasDerivAt_id a).const_add 1
  have d0 := dv.log p0.ne'
  have r1 : 1 / (1 + a) < 1 := (div_lt_one p0).2 (by linarith)
  have r2 : z / (1 + a) < 1 := (div_lt_one p0).2 (by linarith [hz.2])
  have r3 : z * (1 + a) < 1 := by linarith
  have s1 : 0 < 1 / (1 + a) := by positivity
  have s2 : 0 < z / (1 + a) := by positivity
  have s3 : 0 < z * (1 + a) := by positivity
  have d1 := hasDerivAt_Li₂_comp ((hasDerivAt_const a (1 : ℝ)).div dv p0.ne')
    (abs_lt.2 ⟨by simp only [Pi.div_apply, id_eq]; linarith, r1⟩) s1.ne'
  have d2 := hasDerivAt_Li₂_comp ((hasDerivAt_const a z).div dv p0.ne')
    (abs_lt.2 ⟨by simp only [Pi.div_apply, id_eq]; linarith, r2⟩) s2.ne'
  have d3 := hasDerivAt_Li₂_comp (dv.const_mul z)
    (abs_lt.2 ⟨by simp only [id_eq]; linarith, r3⟩) s3.ne'
  have e1 : log (1 - 1 / (1 + a)) = log a - log (1 + a) := by
    rw [← log_div ha0.ne' p0.ne']; congr 1; field_simp; ring
  have e2 : log (1 - z / (1 + a)) = log (a + 1 - z) - log (1 + a) := by
    rw [← log_div p2.ne' p0.ne']; congr 1; field_simp; ring
  have e3 : log (1 - z * (1 + a)) = log (1 - z - z * a) := by congr 1; ring
  have h := (((((d0.pow 2).div_const 2).add (d1.const_mul 2)).add d3).add
    (d0.const_mul (log z))).sub d2
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, id_eq, e1, e2, e3]
  field_simp
  ring

private noncomputable def fLow (z a : ℝ) : ℝ :=
  -Li₂ (z * (1 + a)) - log z * log (1 + a) + log (1 + a) ^ 2 / 2 + Li₂ (z / (1 + a)) -
    z / (1 + z) * (log (1 - z - z * a) ^ 2 / 2) + z / (1 + z) * (log z * log (1 - z - z * a)) +
    1 / (1 + z) * (log z * log (a + 1 - z)) - 1 / (1 + z) * (log (a + 1 - z) ^ 2 / 2) +
    z / (1 + z) * (Li₂ ((1 - z - z * a) / (1 - z ^ 2)) -
      (log (1 - z) + log (1 + z) - log z) * log (1 - z - z * a)) -
    1 / (1 + z) * ((log (1 - z) + log (1 + z)) * log (a + 1 - z) -
      Li₂ (z * (a + 1 - z) / (1 - z ^ 2)))

private theorem hasDerivAt_fLow (hz : z ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a < (1 - z) / z) :
    HasDerivAt (fLow z)
      ((1 / (1 + a) + z ^ 2 / ((1 + z) * (1 - z - z * a)) - 1 / ((1 + z) * (a + 1 - z))) *
        (log (1 - z - z * a) + log (a + 1 - z) - log z)) a := by
  have hz0 := hz.1
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith
  have h3 : 0 < 1 - z ^ 2 := by nlinarith
  have p1 := l1_pos hz ha
  have p2 : 0 < a + 1 - z := by linarith
  have p0 : 0 < 1 + a := by linarith
  have dv := (hasDerivAt_id a).const_add 1
  have dp1 := ((hasDerivAt_id a).const_mul z).const_sub (1 - z)
  have dp2 := ((hasDerivAt_id a).add_const 1).sub_const z
  have d0 := dv.log p0.ne'
  have l1 := dp1.log p1.ne'
  have l2 := dp2.log p2.ne'
  have r2 : z / (1 + a) < 1 := (div_lt_one p0).2 (by linarith [hz.2])
  have r3 : z * (1 + a) < 1 := by linarith
  have r4 : (1 - z - z * a) / (1 - z ^ 2) < 1 := (div_lt_one h3).2 (by nlinarith)
  have r5 : z * (a + 1 - z) / (1 - z ^ 2) < 1 := (div_lt_one h3).2 (by nlinarith)
  have s2 : 0 < z / (1 + a) := by positivity
  have s3 : 0 < z * (1 + a) := by positivity
  have s4 : 0 < (1 - z - z * a) / (1 - z ^ 2) := by positivity
  have s5 : 0 < z * (a + 1 - z) / (1 - z ^ 2) := by positivity
  have d2 := hasDerivAt_Li₂_comp ((hasDerivAt_const a z).div dv p0.ne')
    (abs_lt.2 ⟨by simp only [Pi.div_apply, id_eq]; linarith, r2⟩) s2.ne'
  have d3 := hasDerivAt_Li₂_comp (dv.const_mul z)
    (abs_lt.2 ⟨by simp only [id_eq]; linarith, r3⟩) s3.ne'
  have d4 := hasDerivAt_Li₂_comp (dp1.div_const (1 - z ^ 2))
    (abs_lt.2 ⟨by simp only [id_eq]; linarith, r4⟩) s4.ne'
  have d5 := hasDerivAt_Li₂_comp ((dp2.const_mul z).div_const (1 - z ^ 2))
    (abs_lt.2 ⟨by simp only [id_eq]; linarith, r5⟩) s5.ne'
  have e2 : log (1 - z / (1 + a)) = log (a + 1 - z) - log (1 + a) := by
    rw [← log_div p2.ne' p0.ne']; congr 1; field_simp; ring
  have e3 : log (1 - z * (1 + a)) = log (1 - z - z * a) := by congr 1; ring
  have e0 : log (1 - z ^ 2) = log (1 - z) + log (1 + z) := by
    rw [← log_mul h1.ne' h2.ne']; congr 1; ring
  have e4 : log (1 - (1 - z - z * a) / (1 - z ^ 2)) =
      log z + log (a + 1 - z) - (log (1 - z) + log (1 + z)) := by
    rw [← e0, ← log_mul hz0.ne' p2.ne', ← log_div (by positivity) h3.ne']
    congr 1; field_simp; ring
  have e5 : log (1 - z * (a + 1 - z) / (1 - z ^ 2)) =
      log (1 - z - z * a) - (log (1 - z) + log (1 + z)) := by
    rw [← e0, ← log_div p1.ne' h3.ne']
    congr 1; field_simp; ring
  have h := (((((((((d3.neg.sub (d0.const_mul (log z))).add ((d0.pow 2).div_const 2)).add d2).sub
    (((l1.pow 2).div_const 2).const_mul (z / (1 + z)))).add
    ((l1.const_mul (log z)).const_mul (z / (1 + z)))).add
    ((l2.const_mul (log z)).const_mul (1 / (1 + z)))).sub
    (((l2.pow 2).div_const 2).const_mul (1 / (1 + z)))).add
    ((d4.sub (l1.const_mul (log (1 - z) + log (1 + z) - log z))).const_mul (z / (1 + z)))).sub
    (((l2.const_mul (log (1 - z) + log (1 + z))).sub d5).const_mul (1 / (1 + z))))
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, id_eq, e2, e3, e4, e5]
  have p1' := p1.ne'
  have p2' := p2.ne'
  have h3' := h3.ne'
  field_simp
  ring

/-- The logarithmic `α`-integral. -/
theorem i3p1_integral_Y (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun a => i3p1W (i3p1Q z) a * i3p1Lam (i3p1Q z) a) volume 0
        ((1 - z) / z) ∧
      ∫ a in (0 : ℝ)..(1 - z) / z, i3p1W (i3p1Q z) a * i3p1Lam (i3p1Q z) a = i3p1Y z := by
  have hz0 := hz.1
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith
  have hQ := i3p1Q_pos hz
  have hQl := Q_lt hz
  obtain ⟨hh, f1, f2, f3⟩ := end_facts hz
  -- the lower region
  have cL : ContinuousOn (fun a => (1 / (1 + a) + z ^ 2 / ((1 + z) * (1 - z - z * a)) -
      1 / ((1 + z) * (a + 1 - z))) * (log (1 - z - z * a) + log (a + 1 - z) - log z))
      (Icc 0 (i3p1Q z)) := by
    intro a ha
    have p0 : 1 + a ≠ 0 := by linarith [ha.1]
    have p1 := (l1_pos hz (ha.2.trans_lt hQl)).ne'
    have p2 : a + 1 - z ≠ 0 := by linarith [ha.1]
    have p3 := h2.ne'
    have q1 := mul_ne_zero p3 p1
    have q2 := mul_ne_zero p3 p2
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have eL : ∀ a ∈ Ioo 0 (i3p1Q z), (1 / (1 + a) + z ^ 2 / ((1 + z) * (1 - z - z * a)) -
      1 / ((1 + z) * (a + 1 - z))) * (log (1 - z - z * a) + log (a + 1 - z) - log z) =
      i3p1W (i3p1Q z) a * i3p1Lam (i3p1Q z) a := fun a ha => by
    rw [(weight_low hz ha).1, (weight_low hz ha).2]
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn cL).bddBelow
  have iL := integral_of_lower (C := -C) hQ
    (f := fun a => i3p1W (i3p1Q z) a * i3p1Lam (i3p1Q z) a)
    (fun a ha => (hasDerivAt_fLow hz ha.1.le (ha.2.trans hQl)).congr_deriv (eL a ha))
    (fun a ha => by
      rw [neg_neg, ← eL a ha]
      exact hC (mem_image_of_mem _ ⟨ha.1.le, ha.2.le⟩))
    ((hasDerivAt_fLow hz le_rfl (hQ.trans hQl)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    ((hasDerivAt_fLow hz hQ.le hQl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  -- the upper region
  have tH : Tendsto (fHigh z) (𝓝[<] ((1 - z) / z)) (𝓝 (log z ^ 2 / 2 + 2 * Li₂ z + π ^ 2 / 6 -
      log z ^ 2 - Li₂ (z ^ 2))) := by
    have hb : 0 < (1 - z) / z := hQ.trans hQl
    have e : 1 + (1 - z) / z = z⁻¹ := by field_simp; ring
    have hab : ∀ y : ℝ, |y| < 1 → ContinuousAt Li₂ y := fun y hy =>
      (hasDerivAt_Li₂_tsum hy).continuousAt
    have cv : ContinuousAt (fun a : ℝ => 1 + a) ((1 - z) / z) := by fun_prop
    have p0 : 1 + (1 - z) / z ≠ 0 := by positivity
    have c0 : ContinuousAt (fun a : ℝ => log (1 + a)) ((1 - z) / z) := cv.log p0
    have c1 : ContinuousAt (fun a : ℝ => Li₂ (1 / (1 + a))) ((1 - z) / z) := by
      refine ContinuousAt.comp (g := Li₂) (hab _ ?_) (continuousAt_const.div cv p0)
      rw [e, one_div, inv_inv, abs_of_pos hz0]; exact hz.2
    have c2 : ContinuousAt (fun a : ℝ => Li₂ (z / (1 + a))) ((1 - z) / z) := by
      refine ContinuousAt.comp (g := Li₂) (hab _ ?_) (continuousAt_const.div cv p0)
      rw [e, div_inv_eq_mul, abs_of_pos (by positivity)]; nlinarith [hz.2]
    have t3 : Tendsto (fun a : ℝ => Li₂ (z * (1 + a))) (𝓝[<] ((1 - z) / z)) (𝓝 (π ^ 2 / 6)) := by
      have hc := (continuousOn_Li₂ 1 (by norm_num)).tendsto
      rw [Li₂_one] at hc
      refine hc.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun a : ℝ => z * (1 + a)) (𝓝 ((1 - z) / z))
            (𝓝 (z * (1 + (1 - z) / z))) := (continuousAt_const.mul cv).tendsto
        rw [e, mul_inv_cancel₀ hz0.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hb] with a ha
        have := l1_pos hz ha.2
        have := mul_pos hz0 ha.1
        exact ⟨by linarith, by linarith⟩
    have h := ((((((c0.pow 2).div_const 2).add (c1.const_mul 2)).tendsto.mono_left
      nhdsWithin_le_nhds).add t3).add ((c0.const_mul (log z)).tendsto.mono_left
      nhdsWithin_le_nhds)).sub (c2.tendsto.mono_left nhdsWithin_le_nhds)
    convert h using 2
    · rfl
    · simp only [Pi.add_apply, Pi.pow_apply]
      rw [e, one_div, inv_inv, log_inv, div_inv_eq_mul, ← sq]
      ring
  have eH : ∀ a ∈ Ioo (i3p1Q z) ((1 - z) / z), 1 / (1 + a) *
      (2 * log a - log (1 - z - z * a) - log (a + 1 - z) + log z) =
      i3p1W (i3p1Q z) a * i3p1Lam (i3p1Q z) a := fun a ha => by
    rw [(weight_high hz ha).1, (weight_high hz ha).2]
  have iH := integral_of_lower
    (C := 2 * |log (i3p1Q z)| + |log ((1 - z) / z + 1)| + |log z|) hQl
    (f := fun a => i3p1W (i3p1Q z) a * i3p1Lam (i3p1Q z) a)
    (fun a ha => (hasDerivAt_fHigh hz (hQ.trans ha.1) ha.2).congr_deriv (eH a ha))
    (fun a ha => by
      have ha0 := hQ.trans ha.1
      have p1 := l1_pos hz ha.2
      have p2 : 0 < a + 1 - z := by linarith
      have b1 : log (i3p1Q z) ≤ log a := log_le_log hQ ha.1.le
      have b2 : log (1 - z - z * a) ≤ 0 := log_nonpos p1.le (by nlinarith)
      have b3 : log (a + 1 - z) ≤ log ((1 - z) / z + 1) := log_le_log p2 (by linarith [ha.2])
      have b4 := neg_abs_le (log (i3p1Q z))
      have b5 := le_abs_self (log ((1 - z) / z + 1))
      have b6 := neg_abs_le (log z)
      have hN : -(2 * |log (i3p1Q z)| + |log ((1 - z) / z + 1)| + |log z|) ≤
        2 * log a - log (1 - z - z * a) - log (a + 1 - z) + log z := by linarith
      have hC0 : 0 ≤ 2 * |log (i3p1Q z)| + |log ((1 - z) / z + 1)| + |log z| := by positivity
      rw [← eH a ha, one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
      nlinarith)
    ((hasDerivAt_fHigh hz hQ hQl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tH
  refine ⟨iL.1.trans iH.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL.1 iH.1, iL.2, iH.2]
  have five := five_term hz
  obtain ⟨g1, g2⟩ := i3p1_Li₂_one_add hz
  have g3 : Li₂ (z ^ 2) = 2 * Li₂ z + 2 * Li₂ (-z) := Li_two_sq' hz
  have k1 : 1 / (1 + i3p1Q z) = z / (1 - z + z ^ 2) := by rw [f1, one_div_div]
  have k2 : z * (1 + i3p1Q z) = 1 - z + z ^ 2 := by rw [f1]; field_simp
  have k3 : z / (1 + i3p1Q z) = z ^ 2 / (1 - z + z ^ 2) := by rw [f1]; field_simp
  have k4 : z * (1 - z) / (1 - z ^ 2) = z / (1 + z) := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; field_simp
  have k5 : z * ((1 - z) / z) / (1 - z ^ 2) = 1 / (1 + z) := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; field_simp
  have k6 : (1 - z) / (1 - z ^ 2) = 1 / (1 + z) := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; field_simp
  have m1 : log (1 + i3p1Q z) = log (1 - z + z ^ 2) - log z := by
    rw [f1, log_div hh.ne' hz0.ne']
  simp only [fHigh, fLow, k1, k2, k3, f2, f3, k4, k5, m1, mul_zero, sub_zero, add_zero, zero_add,
    k6, log_one, mul_one, div_one, log_mul hz0.ne' h1.ne', log_div h1.ne' hz0.ne', g1, g2, g3,
    i3p1Y]
  have h2' := h2.ne'
  field_simp
  linear_combination (-(72 * (1 + z))) * five

end Fixed

end QED.ThreeLoopE
