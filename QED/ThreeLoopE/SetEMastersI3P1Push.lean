/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3FValCoV

/-!
# A factorizing change of variables for the dotted I₃ integral

On the half domain `v = u w`, the integrand of the dotted I₃ integral depends on `(s, w, t)` only
through

  `Q = ((1 + t)(s + (1 - s) w)² + s(1 - s)(1 - w)²) / (s(1 - s) t (1 + t))`,
  `U = (1 + t) / (s(1 - s) t²)`.

With `α = 1 / ((1 - s) t)` and `S = (1 + α)(1 + w / (s t)) - 1` one has `(1 + α) Q = α² + S² / U`.
The measure `ds dw dt / ((1 + t)² s(1 - s) t)` becomes `α dα dQ dS / ((1 + α) S²)`, and
`Q = (1 - z)² / z` makes the range of `α` rational.

All identities are for lower integrals of an arbitrary measurable function of `(Q, U)`.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD
open scoped ENNReal

namespace QED.ThreeLoopE

/-- The invariant `Q` in the original variables. -/
@[expose] noncomputable def i3p1Qs (s w t : ℝ) : ℝ :=
  ((1 + t) * (s + (1 - s) * w) ^ 2 + s * (1 - s) * (1 - w) ^ 2) / (s * (1 - s) * t * (1 + t))

/-- The invariant `U` in the original variables. -/
@[expose] noncomputable def i3p1Us (s t : ℝ) : ℝ := (1 + t) / (s * (1 - s) * t ^ 2)

/-- The density in the original variables. -/
@[expose] noncomputable def i3p1D (s t : ℝ) : ℝ := 1 / ((1 + t) ^ 2 * (s * (1 - s) * t))

/-- The rational parametrization of `Q`. -/
@[expose] noncomputable def i3p1Q (z : ℝ) : ℝ := (1 - z) ^ 2 / z

/-- The lower end of the last radial variable. -/
@[expose] noncomputable def i3p1M (Q a : ℝ) : ℝ := max a (Q * (1 + a) - a ^ 2)

/-- The density in `α` at fixed `Q`. -/
@[expose] noncomputable def i3p1W (Q a : ℝ) : ℝ := a / ((1 + a) * i3p1M Q a)

/-- The invariant `U` in the new variables. -/
@[expose] noncomputable def i3p1V (Q a r : ℝ) : ℝ :=
  i3p1M Q a ^ 2 / (r ^ 2 * (Q * (1 + a) - a ^ 2))

/-! ### One-variable tools -/

/-- Tonelli for a region given by its two families of sections. -/
theorem i3p1_swap {A C : Set ℝ} {B D : ℝ → Set ℝ} {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hT : MeasurableSet {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ B p.1})
    (h : ∀ x y, (x ∈ A ∧ y ∈ B x) ↔ (y ∈ C ∧ x ∈ D y)) :
    ∫⁻ x in A, ∫⁻ y in B x, f (x, y) = ∫⁻ y in C, ∫⁻ x in D y, f (x, y) := by
  set T := {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ B p.1} with hTdef
  have hG : Measurable (T.indicator f) := hf.indicator hT
  have e1 : ∫⁻ x in A, ∫⁻ y in B x, f (x, y) = ∫⁻ x, ∫⁻ y, T.indicator f (x, y) := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · have hB : MeasurableSet (B x) := by
        have := measurable_prodMk_left (x := x) hT
        convert this using 1
        ext y; simp [hTdef, hx]
      rw [indicator_of_mem hx, ← lintegral_indicator hB]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ B x <;> simp [indicator, hTdef, hx, hy]
    · rw [indicator_of_notMem hx]
      simp [indicator, hTdef, hx]
  have e2 : ∫⁻ y in C, ∫⁻ x in D y, f (x, y) = ∫⁻ y, ∫⁻ x, T.indicator f (x, y) := by
    rw [← lintegral_indicator hC]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · have hB : MeasurableSet (D y) := by
        have := measurable_prodMk_right (y := y) hT
        convert this using 1
        ext x
        have := h x y
        simp only [hy, true_and] at this
        simp [hTdef, this]
      rw [indicator_of_mem hy, ← lintegral_indicator hB]
      refine lintegral_congr fun x => ?_
      have := h x y
      simp only [hy, true_and] at this
      by_cases hx : x ∈ D y <;> simp [indicator, hTdef, this, hx]
    · rw [indicator_of_notMem hy]
      have : ∀ x, ¬(x ∈ A ∧ y ∈ B x) := fun x hx => hy ((h x y).1 hx).1
      simp [indicator, hTdef, this]
  rw [e1, e2]
  exact lintegral_lintegral_swap (f := fun x y => T.indicator f (x, y)) hG.aemeasurable

/-- The substitution `S = M / ρ`. -/
theorem i3p1_lintegral_tail {M : ℝ} (hM : 0 < M) (g : ℝ → ℝ≥0∞) :
    ∫⁻ S in Ioi M, g S = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (M / r ^ 2) * g (M / r) := by
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ => M / r) (-(M / r ^ 2)) (Ioo 0 1) r := by
    intro r hr
    have := ((hasDerivAt_inv hr.1.ne').const_mul M).hasDerivWithinAt (s := Ioo 0 1)
    simp only [← div_eq_mul_inv] at this
    refine this.congr_deriv ?_
    ring
  have hinj : InjOn (fun r : ℝ => M / r) (Ioo 0 1) := by
    intro a ha b hb h
    have ha0 := ha.1.ne'
    have hb0 := hb.1.ne'
    simp only at h
    field_simp at h
    exact h.symm
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj g
  have himg : (fun r : ℝ => M / r) '' Ioo 0 1 = Ioi M := by
    ext S
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (lt_div_iff₀ hr.1).2 (by nlinarith [hr.2])
    · intro hS
      have hS0 : 0 < S := hM.trans hS
      exact ⟨M / S, ⟨by positivity, (div_lt_one hS0).2 hS⟩, div_div_cancel₀ hM.ne'⟩
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]

theorem i3p1Q_pos {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < i3p1Q z :=
  div_pos (pow_pos (sub_pos.2 hz.2) 2) hz.1

private theorem hasDerivAt_Q {y : ℝ} (hy : 0 < y) :
    HasDerivAt i3p1Q (-((1 - y ^ 2) / y ^ 2)) y := by
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).div (hasDerivAt_id y) hy.ne'
  refine h.congr_deriv ?_
  have := hy.ne'
  simp only [id_eq, Pi.pow_apply]
  field_simp
  ring

private theorem injOn_Q : InjOn i3p1Q (Ioo 0 1) := by
  intro a ha b hb h
  have ha0 := ha.1.ne'
  have hb0 := hb.1.ne'
  have hab : a * b < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  unfold i3p1Q at h
  rw [div_eq_div_iff ha0 hb0] at h
  have h' : (b - a) * (1 - a * b) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h' | h'
  · linarith
  · linarith

private theorem lintegral_Q_image {s : Set ℝ} (hs : MeasurableSet s) (h01 : s ⊆ Ioo 0 1)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ q in i3p1Q '' s, g q =
      ∫⁻ y in s, ENNReal.ofReal ((1 - y ^ 2) / y ^ 2) * g (i3p1Q y) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun y hy => (hasDerivAt_Q (h01 hy).1).hasDerivWithinAt) (injOn_Q.mono h01) g]
  refine setLIntegral_congr_fun hs fun y hy => ?_
  have h := h01 hy
  have : 0 ≤ (1 - y ^ 2) / y ^ 2 := div_nonneg (by nlinarith [h.1, h.2]) (sq_nonneg y)
  rw [abs_neg, abs_of_nonneg this]

private theorem image_Q {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    i3p1Q '' Ioo z 1 = Ioo 0 (i3p1Q z) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hy0 : 0 < y := hz.1.trans hy.1
    refine ⟨i3p1Q_pos ⟨hy0, hy.2⟩, ?_⟩
    unfold i3p1Q
    rw [div_lt_div_iff₀ hy0 hz.1]
    have h1 : 0 < y - z := sub_pos.2 hy.1
    have h2 : 0 < 1 - y * z := by nlinarith [hy.2, hz.1, hz.2, hy0]
    nlinarith [mul_pos h1 h2]
  · have hc : ContinuousOn i3p1Q (Icc z 1) := fun y hy =>
      (hasDerivAt_Q (hz.1.trans_le hy.1)).continuousAt.continuousWithinAt
    have h := intermediate_value_Ioo' hz.2.le hc
    rwa [show i3p1Q 1 = 0 by simp [i3p1Q]] at h

/-- The substitution `q = (1 - ζ)² / ζ` below `Q z`. -/
theorem i3p1_lintegral_Q {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (g : ℝ → ℝ≥0∞) :
    ∫⁻ q in Ioo 0 (i3p1Q z), g q =
      ∫⁻ y in Ioo z 1, ENNReal.ofReal ((1 - y ^ 2) / y ^ 2) * g (i3p1Q y) := by
  rw [← image_Q hz]
  exact lintegral_Q_image measurableSet_Ioo (fun y hy => ⟨hz.1.trans hy.1, hy.2⟩) g

/-- The substitution `q = (1 - z)² / z` on the half line. -/
theorem i3p1_lintegral_Q_all (g : ℝ → ℝ≥0∞) :
    ∫⁻ q in Ioi (0 : ℝ), g q =
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - y ^ 2) / y ^ 2) * g (i3p1Q y) := by
  have him : i3p1Q '' Ioo 0 1 = Ioi 0 := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact i3p1Q_pos hy
    · intro q hq
      have hq : 0 < q := hq
      have hz : 1 / (q + 2) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
      have hlt : q < i3p1Q (1 / (q + 2)) := by
        have : i3p1Q (1 / (q + 2)) = q + 1 / (q + 2) := by
          unfold i3p1Q; field_simp; ring
        rw [this]
        linarith [hz.1]
      obtain ⟨y, hy, rfl⟩ : q ∈ i3p1Q '' Ioo (1 / (q + 2)) 1 := by
        rw [image_Q hz]; exact ⟨hq, hlt⟩
      exact ⟨y, ⟨hz.1.trans hy.1, hy.2⟩, rfl⟩
  rw [← him]
  exact lintegral_Q_image measurableSet_Ioo subset_rfl g

/-! ### The chain at fixed `α` -/

/-- The affine substitution from `w` to `S` at fixed `α`, `a`. -/
private theorem lintegral_w {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ w in Ioo (0 : ℝ) 1, g w = ∫⁻ S in Ioo a (a + (1 + a) / b),
      ENNReal.ofReal (b / (1 + a)) * g ((S - a) * b / (1 + a)) := by
  have hk : 0 < b / (1 + a) := by positivity
  have hd : ∀ S ∈ Ioo a (a + (1 + a) / b),
      HasDerivWithinAt (fun S => (S - a) * b / (1 + a)) (b / (1 + a))
        (Ioo a (a + (1 + a) / b)) S := by
    intro S _
    have h := (((hasDerivAt_id S).sub_const a).mul_const b).div_const (1 + a)
    simp only [id_eq, one_mul] at h
    exact h.hasDerivWithinAt
  have hinj : InjOn (fun S => (S - a) * b / (1 + a)) (Ioo a (a + (1 + a) / b)) := by
    intro x _ y _ h
    have h1 : (1 + a) ≠ 0 := by positivity
    have h2 := hb.ne'
    simp only at h
    field_simp at h
    linarith
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj g
  have himg : (fun S => (S - a) * b / (1 + a)) '' Ioo a (a + (1 + a) / b) = Ioo 0 1 := by
    ext w
    constructor
    · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
      refine ⟨by have := sub_pos.2 h1; positivity, ?_⟩
      rw [div_lt_one (by positivity), ← lt_div_iff₀ hb]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨a + (1 + a) / b * w, ⟨by have : 0 < (1 + a) / b * w := by positivity
                                       linarith, ?_⟩, ?_⟩
      · have : 0 < (1 + a) / b := by positivity
        nlinarith
      · field_simp
        ring
  rw [himg, abs_of_pos hk] at h
  exact h

/-- The fractional linear substitution from `b = s t` to `Q` at fixed `α`, `S`. -/
private theorem lintegral_b {a S : ℝ} (ha : 0 < a) (hS : a < S) (g : ℝ → ℝ≥0∞) :
    ∫⁻ q in Ioo (a ^ 2 / (1 + a)) ((a ^ 2 + S) / (1 + a)), g q =
      ∫⁻ b in Ioo 0 ((1 + a) / (S - a)), ENNReal.ofReal (S ^ 2 / (a * b + 1 + a) ^ 2) *
        g ((a ^ 2 + S ^ 2 * b / (a * b + 1 + a)) / (1 + a)) := by
  have hSa : 0 < S - a := sub_pos.2 hS
  have hS0 : 0 < S := ha.trans hS
  have h1a : 0 < 1 + a := by linarith
  have hpos : ∀ b ∈ Ioo 0 ((1 + a) / (S - a)), 0 < a * b + 1 + a := by
    intro b hb
    have := mul_pos ha hb.1
    linarith
  have hd : ∀ b ∈ Ioo 0 ((1 + a) / (S - a)),
      HasDerivWithinAt (fun b => (a ^ 2 + S ^ 2 * b / (a * b + 1 + a)) / (1 + a))
        (S ^ 2 / (a * b + 1 + a) ^ 2) (Ioo 0 ((1 + a) / (S - a))) b := by
    intro b hb
    have hp := (hpos b hb).ne'
    have h := ((((hasDerivAt_id b).const_mul (S ^ 2)).div
      ((((hasDerivAt_id b).const_mul a).add_const 1).add_const a) hp).const_add
        (a ^ 2)).div_const (1 + a)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id_eq]
    field_simp
    ring
  have hinj : InjOn (fun b => (a ^ 2 + S ^ 2 * b / (a * b + 1 + a)) / (1 + a))
      (Ioo 0 ((1 + a) / (S - a))) := by
    intro x hx y hy h
    have hx' := (hpos x hx).ne'
    have hy' := (hpos y hy).ne'
    simp only at h
    rw [div_left_inj' h1a.ne', add_right_inj, div_eq_div_iff hx' hy'] at h
    have h2 : S ^ 2 * (1 + a) * (x - y) = 0 := by linear_combination h
    have h3 : S ^ 2 * (1 + a) ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 h2).resolve_left h3]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj g
  have himg : (fun b => (a ^ 2 + S ^ 2 * b / (a * b + 1 + a)) / (1 + a)) ''
      Ioo 0 ((1 + a) / (S - a)) = Ioo (a ^ 2 / (1 + a)) ((a ^ 2 + S) / (1 + a)) := by
    ext q
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hp := hpos b hb
      have hb1 := (lt_div_iff₀ hSa).1 hb.2
      constructor
      · have : 0 < S ^ 2 * b / (a * b + 1 + a) := div_pos (mul_pos (pow_pos hS0 2) hb.1) hp
        exact (div_lt_div_iff_of_pos_right h1a).2 (by linarith)
      · refine (div_lt_div_iff_of_pos_right h1a).2 ?_
        have : S ^ 2 * b / (a * b + 1 + a) < S := by
          rw [div_lt_iff₀ hp]
          nlinarith
        linarith
    · rintro ⟨h1, h2⟩
      rw [div_lt_iff₀ h1a] at h1
      rw [lt_div_iff₀ h1a] at h2
      set y := q * (1 + a) - a ^ 2 with hy
      have hy0 : 0 < y := by linarith
      have hyS : y < S := by linarith
      have hden : 0 < S ^ 2 - a * y := by nlinarith
      refine ⟨(1 + a) * y / (S ^ 2 - a * y), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_div_iff₀ hden hSa]
        have : y * (S - a) < S ^ 2 - a * y := by nlinarith
        nlinarith
      · have hq : q = (y + a ^ 2) / (1 + a) := by
          rw [eq_div_iff h1a.ne']; linarith
        have h3 : a * ((1 + a) * y / (S ^ 2 - a * y)) + 1 + a =
            (1 + a) * S ^ 2 / (S ^ 2 - a * y) := by
          field_simp
          ring
        simp only
        rw [h3, hq]
        field_simp
        ring
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
  rw [abs_of_nonneg (by positivity)]

/-- The density after the polar substitution `(a, b) = (s t, (1 - s) t)`. -/
private noncomputable def polD (a b : ℝ) : ℝ := 1 / ((1 + a + b) ^ 2 * (a * b))

private noncomputable def polQ (a b w : ℝ) : ℝ :=
  ((1 + a + b) * (a + b * w) ^ 2 + a * b * (1 - w) ^ 2) / (a * b * (a + b) * (1 + a + b))

private noncomputable def polU (a b : ℝ) : ℝ := (1 + a + b) / (a * b)

private theorem fixed_alpha {a : ℝ} (ha : 0 < a) {K : ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ b in Ioi (0 : ℝ), ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / a ^ 2) *
      (ENNReal.ofReal (polD b (1 / a)) * K (polQ b (1 / a) w, polU b (1 / a))) =
    ∫⁻ q in Ioi (a ^ 2 / (1 + a)), ENNReal.ofReal (i3p1W q a) *
      ∫⁻ r in Ioo (0 : ℝ) 1, K (q, i3p1V q a r) := by
  have h1a : 0 < 1 + a := by linarith
  calc
    _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ S in Ioo a (a + (1 + a) / b),
        ENNReal.ofReal (S ^ 2 / (a * b + 1 + a) ^ 2) * (ENNReal.ofReal (a / ((1 + a) * S ^ 2)) *
          K ((a ^ 2 + S ^ 2 * b / (a * b + 1 + a)) / (1 + a),
            S ^ 2 / (S ^ 2 * b / (a * b + 1 + a)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      have hb : 0 < b := hb
      rw [lintegral_w ha hb]
      refine setLIntegral_congr_fun measurableSet_Ioo fun S hS => ?_
      have hS0 : 0 < S := ha.trans hS.1
      have hp : 0 < a * b + 1 + a := by positivity
      have hp' : 0 < 1 + b + 1 / a := by positivity
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      · unfold polD
        have : 1 + b + 1 / a = (a * b + 1 + a) / a := by field_simp; ring
        rw [this]
        field_simp
      · have : 1 + b + 1 / a = (a * b + 1 + a) / a := by field_simp; ring
        have h2 : b + 1 / a = (a * b + 1) / a := by field_simp
        have h3 : 0 < a * b + 1 := by positivity
        refine Prod.ext ?_ ?_
        · simp only [polQ]
          rw [this, h2]
          field_simp
          ring
        · simp only [polU]
          rw [this]
          field_simp
    _ = ∫⁻ S in Ioi a, ∫⁻ b in Ioo 0 ((1 + a) / (S - a)),
        ENNReal.ofReal (S ^ 2 / (a * b + 1 + a) ^ 2) * (ENNReal.ofReal (a / ((1 + a) * S ^ 2)) *
          K ((a ^ 2 + S ^ 2 * b / (a * b + 1 + a)) / (1 + a),
            S ^ 2 / (S ^ 2 * b / (a * b + 1 + a)))) := by
      refine i3p1_swap (f := fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2 / (a * p.1 + 1 + a) ^ 2) *
        (ENNReal.ofReal (a / ((1 + a) * p.2 ^ 2)) *
          K ((a ^ 2 + p.2 ^ 2 * p.1 / (a * p.1 + 1 + a)) / (1 + a),
            p.2 ^ 2 / (p.2 ^ 2 * p.1 / (a * p.1 + 1 + a))))) (by fun_prop) measurableSet_Ioi
        measurableSet_Ioi (by measurability) ?_
      intro b S
      simp only [mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨hb, h1, h2⟩
        refine ⟨h1, hb, ?_⟩
        rw [lt_div_iff₀ (sub_pos.2 h1), mul_comm, ← lt_div_iff₀ hb]
        linarith
      · rintro ⟨h1, hb, h2⟩
        refine ⟨hb, h1, ?_⟩
        rw [lt_div_iff₀ (sub_pos.2 h1), mul_comm, ← lt_div_iff₀ hb] at h2
        linarith
    _ = ∫⁻ S in Ioi a, ∫⁻ q in Ioo (a ^ 2 / (1 + a)) ((a ^ 2 + S) / (1 + a)),
        ENNReal.ofReal (a / ((1 + a) * S ^ 2)) * K (q, S ^ 2 / (q * (1 + a) - a ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun S hS => ?_
      rw [lintegral_b ha hS]
      refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
      rw [div_mul_cancel₀ _ h1a.ne', add_sub_cancel_left]
    _ = ∫⁻ q in Ioi (a ^ 2 / (1 + a)), ∫⁻ S in Ioi (i3p1M q a),
        ENNReal.ofReal (a / ((1 + a) * S ^ 2)) * K (q, S ^ 2 / (q * (1 + a) - a ^ 2)) := by
      refine i3p1_swap (f := fun p : ℝ × ℝ => ENNReal.ofReal (a / ((1 + a) * p.1 ^ 2)) *
        K (p.2, p.1 ^ 2 / (p.2 * (1 + a) - a ^ 2))) (by fun_prop) measurableSet_Ioi
        measurableSet_Ioi (by measurability) ?_
      intro S q
      simp only [mem_Ioi, mem_Ioo, i3p1M, max_lt_iff, lt_div_iff₀ h1a]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, by linarith⟩
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
      have hM : 0 < i3p1M q a := ha.trans_le (le_max_left _ _)
      rw [i3p1_lintegral_tail hM, ← lintegral_const_mul _ (by unfold i3p1V; fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr0 := hr.1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      unfold i3p1W i3p1V
      have e1 : i3p1M q a / r ^ 2 * (a / ((1 + a) * (i3p1M q a / r) ^ 2)) =
          a / ((1 + a) * i3p1M q a) := by field_simp
      have e2 : (i3p1M q a / r) ^ 2 / (q * (1 + a) - a ^ 2) =
          i3p1M q a ^ 2 / (r ^ 2 * (q * (1 + a) - a ^ 2)) := by rw [div_pow, div_div]
      rw [e1, e2]

/-- **The factorizing change of variables.** -/
theorem i3p1_lintegral_push {K : ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ w in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (i3p1D s t) * K (i3p1Qs s w t, i3p1Us s t) =
    ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - z ^ 2) / z ^ 2) *
      ∫⁻ a in Ioo 0 ((1 - z) / z), ENNReal.ofReal (i3p1W (i3p1Q z) a) *
        ∫⁻ r in Ioo (0 : ℝ) 1, K (i3p1Q z, i3p1V (i3p1Q z) a r) := by
  set F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (polD p.2.1 p.2.2) * K (polQ p.2.1 p.2.2 p.1, polU p.2.1 p.2.2) with hF
  have hFm : Measurable F := by unfold F polD polQ polU; fun_prop
  calc
    _ = ∫⁻ w in Ioo (0 : ℝ) 1, ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), F (w, b, c) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun w _ => ?_
      rw [i3V_lintegral_polar (f := fun p : ℝ × ℝ => F (w, p)) (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have ht : 0 < t := ht
      have hs0 := hs.1
      have hs1 : 0 < 1 - s := sub_pos.2 hs.2
      have e : 1 + t * s + t * (1 - s) = 1 + t := by ring
      have e' : t * s + t * (1 - s) = t := by ring
      simp only [hF]
      rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le]
      congr 2
      · unfold i3p1D polD
        rw [e]
        field_simp
      · refine Prod.ext ?_ ?_
        · simp only [i3p1Qs, polQ]
          rw [e, e']
          field_simp
        · simp only [i3p1Us, polU]
          rw [e]
          field_simp
    _ = ∫⁻ c in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ w in Ioo (0 : ℝ) 1, F (w, b, c) := by
      calc
        _ = ∫⁻ w in Ioo (0 : ℝ) 1, ∫⁻ c in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), F (w, b, c) :=
          lintegral_congr fun w => i3V_swap (f := fun p : ℝ × ℝ => F (w, p)) (by fun_prop)
        _ = ∫⁻ c in Ioi (0 : ℝ), ∫⁻ w in Ioo (0 : ℝ) 1, ∫⁻ b in Ioi (0 : ℝ), F (w, b, c) :=
          i3V_swap (f := fun p : ℝ × ℝ => ∫⁻ b in Ioi (0 : ℝ), F (p.1, b, p.2))
            (i3V_meas_lint (f := fun p : (ℝ × ℝ) × ℝ => F (p.1.1, p.2, p.1.2)) (by fun_prop))
        _ = _ := lintegral_congr fun c =>
          i3V_swap (f := fun p : ℝ × ℝ => F (p.1, p.2, c)) (by fun_prop)
    _ = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ q in Ioi (a ^ 2 / (1 + a)), ENNReal.ofReal (i3p1W q a) *
        ∫⁻ r in Ioo (0 : ℝ) 1, K (q, i3p1V q a r) := by
      rw [i3V_lintegral_inv one_pos]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      rw [← fixed_alpha ha hK, ← lintegral_const_mul _
        (i3V_meas_lint (f := fun p : ℝ × ℝ => F (p.2, p.1, 1 / a)) (by fun_prop))]
      refine lintegral_congr fun b => ?_
      rw [← lintegral_const_mul _ (by fun_prop)]
    _ = ∫⁻ q in Ioi (0 : ℝ), ∫⁻ a in {a : ℝ | 0 < a ∧ a ^ 2 / (1 + a) < q},
        ENNReal.ofReal (i3p1W q a) * ∫⁻ r in Ioo (0 : ℝ) 1, K (q, i3p1V q a r) := by
      refine i3p1_swap (f := fun p : ℝ × ℝ => ENNReal.ofReal (i3p1W p.2 p.1) *
        ∫⁻ r in Ioo (0 : ℝ) 1, K (p.2, i3p1V p.2 p.1 r)) ?_ measurableSet_Ioi measurableSet_Ioi
        (by measurability) ?_
      · refine Measurable.mul (by unfold i3p1W i3p1M; fun_prop)
          (i3V_meas_lint (f := fun p : (ℝ × ℝ) × ℝ => K (p.1.2, i3p1V p.1.2 p.1.1 p.2)) ?_)
        unfold i3p1V i3p1M
        fun_prop
      · intro a q
        simp only [mem_Ioi, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨lt_of_le_of_lt (by positivity) h2, h1, h2⟩
        · rintro ⟨_, h1, h2⟩
          exact ⟨h1, h2⟩
    _ = _ := by
      rw [i3p1_lintegral_Q_all]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hset : {a : ℝ | 0 < a ∧ a ^ 2 / (1 + a) < i3p1Q z} = Ioo 0 ((1 - z) / z) := by
        ext a
        simp only [mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
        intro ha
        have hz1 : 0 < 1 - z := sub_pos.2 hz.2
        rw [i3p1Q, div_lt_div_iff₀ (by linarith) hz.1, lt_div_iff₀ hz.1, ← sub_pos,
          show (1 - z) ^ 2 * (1 + a) - a ^ 2 * z = (1 - z - a * z) * (a + (1 - z)) by ring,
          mul_pos_iff_of_pos_right (by linarith), sub_pos]
      rw [hset]

end QED.ThreeLoopE
