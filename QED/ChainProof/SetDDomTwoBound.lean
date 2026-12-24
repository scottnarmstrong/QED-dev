/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomBox
public import QED.ChainProof.SetDDomCauchy
public import QED.ChainProof.SetDDomReduce
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivatives of the two-loop kernel

For parameters `c ≤ a` the two-loop kernel is bounded on a complex box whose sides follow the
sizes `a`, `s = b + c` and the energy. Cauchy's estimate then bounds all derivatives of order at
most nine.
-/

public section

open Complex

namespace QED.ChainProof.SetDModel

/-- The parameters of the two-loop form. -/
structure DomShape where
  /-- The first diagonal parameter. -/
  a : ℝ
  /-- The second diagonal parameter. -/
  b : ℝ
  /-- The shared parameter. -/
  c : ℝ
  /-- The first linear parameter. -/
  x : ℝ
  /-- The second linear parameter. -/
  y : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 ≤ c
  hca : c ≤ a
  hx : 0 ≤ x
  hy : 0 ≤ y

namespace DomShape

variable (p : DomShape)

/-- The second diagonal entry. -/
@[expose] def s : ℝ := p.b + p.c

theorem s_pos : 0 < p.s := add_pos_of_pos_of_nonneg p.hb p.hc

/-- The reduced form. -/
@[expose] def quad : Fin 5 → ℝ := ![p.a + p.c, p.b + p.c, 2 * p.c, -2 * (p.x + p.y), -2 * p.y]

/-- The energy. -/
@[expose] noncomputable def energy : ℝ :=
  (p.b * (p.x + p.y) ^ 2 + p.a * p.y ^ 2 + p.c * p.x ^ 2) / (p.a * p.s + p.c * p.b)

theorem det_pos : 0 < p.a * p.s + p.c * p.b :=
  add_pos_of_pos_of_nonneg (mul_pos p.ha p.s_pos) (mul_nonneg p.hc p.hb.le)

theorem energy_nonneg : 0 ≤ p.energy := by
  have := p.det_pos.le
  have := p.ha.le
  have := p.hb.le
  have := p.hc
  unfold energy
  positivity

theorem energy_ge : (p.x ^ 2 / p.a + p.y ^ 2 / p.s) / 2 ≤ p.energy := by
  have h1 := p.ha
  have h2 := p.s_pos
  have h3 := p.det_pos
  have h4 : p.c * p.b ≤ p.a * p.s :=
    mul_le_mul p.hca (by unfold s; linarith [p.hc]) p.hb.le p.ha.le
  have e : (p.x ^ 2 / p.a + p.y ^ 2 / p.s) / 2 =
      (p.s * p.x ^ 2 + p.a * p.y ^ 2) / (2 * (p.a * p.s)) := by field_simp
  rw [e, energy]
  refine div_le_div₀ ?_ ?_ h3 (by linarith)
  · have := mul_nonneg p.hb.le (sq_nonneg (p.x + p.y))
    have := mul_nonneg p.ha.le (sq_nonneg p.y)
    have := mul_nonneg p.hc (sq_nonneg p.x)
    linarith
  · have h5 := mul_nonneg p.hb.le (mul_nonneg p.hx p.hy)
    have h6 := mul_nonneg p.hb.le (sq_nonneg p.y)
    have h7 : p.s * p.x ^ 2 = p.b * p.x ^ 2 + p.c * p.x ^ 2 := by unfold s; ring
    have h8 : p.b * (p.x + p.y) ^ 2 = p.b * p.x ^ 2 + 2 * (p.b * (p.x * p.y)) + p.b * p.y ^ 2 := by
      ring
    linarith

/-- The width attached to the energy. -/
@[expose] noncomputable def width : ℝ := √(1 + p.energy)

theorem width_sq : p.width ^ 2 = 1 + p.energy :=
  Real.sq_sqrt (by linarith [p.energy_nonneg])

theorem one_le_width : 1 ≤ p.width := Real.one_le_sqrt.mpr (by linarith [p.energy_nonneg])

/-- The scales of the five coordinates. -/
@[expose] noncomputable def scale : Fin 5 → ℝ := ![p.a, p.s, √p.a * √p.s, √p.a, √p.s]

/-- The radii of the box. -/
@[expose] noncomputable def radius (h : Fin 5) : ℝ :=
  p.scale h * (1 / (32 * p.width ^ (![2, 2, 2, 1, 1] h : ℕ)))

theorem scale_pos (h : Fin 5) : 0 < p.scale h := by
  have h1 := p.ha
  have h2 := p.s_pos
  fin_cases h <;> simp [scale] <;> positivity

theorem radius_pos (h : Fin 5) : 0 < p.radius h := by
  have := p.scale_pos h
  have : 0 < p.width := by linarith [p.one_le_width]
  unfold radius
  positivity

/-- The complex point of the form. -/
@[expose] noncomputable def point : DomVec := fun h => (p.quad h : ℂ)

/-- The normalized displacement of a point. -/
private noncomputable def shift (q : DomVec) (h : Fin 5) : ℂ := (q h - p.point h) / p.scale h

private theorem shift_le {q : DomVec} (hq : q ∈ domBox p.point p.radius 1) (h : Fin 5) :
    ‖p.shift q h‖ ≤ 1 / (32 * p.width ^ (![2, 2, 2, 1, 1] h : ℕ)) := by
  have h1 := hq h
  have h2 := p.scale_pos h
  rw [shift, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos h2, div_le_iff₀ h2]
  rw [one_mul, radius] at h1
  linarith

private theorem coord_eq (q : DomVec) (h : Fin 5) :
    q h = p.point h + p.scale h * p.shift q h := by
  have : (p.scale h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (p.scale_pos h).ne'
  rw [shift]
  field_simp
  ring

private noncomputable def α : ℝ := (p.a + p.c) / p.a
private noncomputable def γ : ℝ := p.c / (√p.a * √p.s)
private noncomputable def ξ : ℝ := (p.x + p.y) / √p.a
private noncomputable def υ : ℝ := p.y / √p.s

private theorem sqrt_facts : 0 < √p.a ∧ 0 < √p.s ∧ √p.a ^ 2 = p.a ∧ √p.s ^ 2 = p.s :=
  ⟨Real.sqrt_pos.mpr p.ha, Real.sqrt_pos.mpr p.s_pos, Real.sq_sqrt p.ha.le,
    Real.sq_sqrt p.s_pos.le⟩

private theorem params : 0 ≤ p.α ∧ p.α ≤ 2 ∧ 0 ≤ p.γ ∧ p.γ ≤ 1 ∧
    p.α - p.γ ^ 2 = (p.a * p.s + p.c * p.b) / (p.a * p.s) ∧ 1 ≤ p.α - p.γ ^ 2 ∧
    p.α - p.γ ^ 2 ≤ 2 := by
  obtain ⟨hr, ht, hr2, ht2⟩ := p.sqrt_facts
  have ha := p.ha
  have hc := p.hc
  have hs := p.s_pos
  have hcs : p.c ≤ p.s := by unfold s; linarith [p.hb]
  have hδ : p.α - p.γ ^ 2 = (p.a * p.s + p.c * p.b) / (p.a * p.s) := by
    rw [α, γ, div_pow, mul_pow, hr2, ht2]
    unfold s at hs ⊢
    field_simp
    ring
  have hα : p.α ≤ 2 := by
    rw [α, div_le_iff₀ ha]
    linarith [p.hca]
  refine ⟨by unfold α; positivity, hα, by unfold γ; positivity, ?_, hδ, ?_, ?_⟩
  · rw [γ, div_le_one (by positivity), ← abs_of_nonneg hc]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hr2, ht2, pow_two]
    exact mul_le_mul p.hca hcs hc ha.le
  · rw [hδ, one_le_div (by positivity)]
    linarith [mul_nonneg hc p.hb.le]
  · linarith [sq_nonneg p.γ]

private theorem energy_eq : p.energy * (p.α - p.γ ^ 2) =
    p.ξ ^ 2 - 2 * p.ξ * p.υ * p.γ + p.υ ^ 2 * p.α := by
  obtain ⟨hr, ht, hr2, ht2⟩ := p.sqrt_facts
  have hd := p.det_pos
  have ha := p.ha
  have hs := p.s_pos
  have e : p.ξ ^ 2 - 2 * p.ξ * p.υ * p.γ + p.υ ^ 2 * p.α =
      (p.x + p.y) ^ 2 / √p.a ^ 2 - 2 * (p.x + p.y) * p.y * p.c / (√p.a ^ 2 * √p.s ^ 2) +
        p.y ^ 2 / √p.s ^ 2 * ((p.a + p.c) / p.a) := by
    rw [ξ, υ, γ, α]
    field_simp
  rw [p.params.2.2.2.2.1, e, hr2, ht2, energy, div_mul_div_cancel₀ hd.ne']
  field_simp
  unfold s
  ring

private theorem coords (q : DomVec) :
    q 0 = p.a * (p.α + p.shift q 0) ∧ q 1 = p.s * (1 + p.shift q 1) ∧
      q 2 = √p.a * √p.s * (2 * p.γ + p.shift q 2) ∧
      q 3 = √p.a * (-(2 * p.ξ) + p.shift q 3) ∧ q 4 = √p.s * (-(2 * p.υ) + p.shift q 4) := by
  obtain ⟨hr, ht, hr2, ht2⟩ := p.sqrt_facts
  have hrc : (√p.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have htc : (√p.s : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hac : (p.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.ha.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [p.coord_eq q 0, α]
    simp only [point, quad, scale, Matrix.cons_val_zero]
    push_cast
    field_simp
  · rw [p.coord_eq q 1]
    simp only [point, quad, scale, Matrix.cons_val_one, Matrix.cons_val_zero, s]
    ring
  · rw [p.coord_eq q 2, γ]
    simp only [point, quad, scale, Matrix.cons_val]
    push_cast
    field_simp
  · rw [p.coord_eq q 3, ξ]
    simp only [point, quad, scale, Matrix.cons_val]
    push_cast
    field_simp
  · rw [p.coord_eq q 4, υ]
    simp only [point, quad, scale, Matrix.cons_val]
    push_cast
    field_simp

private theorem roots : (p.a : ℂ) = (√p.a : ℂ) ^ 2 ∧ (p.s : ℂ) = (√p.s : ℂ) ^ 2 :=
  ⟨by rw [← ofReal_pow, p.sqrt_facts.2.2.1], by rw [← ofReal_pow, p.sqrt_facts.2.2.2]⟩

private theorem det_eq (q : DomVec) :
    domDet q = ((p.a * p.s : ℝ) : ℂ) * domDetShift p.α p.γ (p.shift q) := by
  obtain ⟨h0, h1, h2, -, -⟩ := p.coords q
  rw [domDet, h0, h1, h2, domDetShift, mul_pow, mul_pow, ← p.roots.1, ← p.roots.2]
  push_cast
  ring

private theorem energy_shift (q : DomVec) :
    domEnergy q = domNumShift p.α p.γ p.ξ p.υ (p.shift q) /
      (4 * domDetShift p.α p.γ (p.shift q)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := p.coords q
  have hn : q 3 ^ 2 * q 1 - q 3 * q 4 * q 2 + q 4 ^ 2 * q 0 =
      ((p.a * p.s : ℝ) : ℂ) * domNumShift p.α p.γ p.ξ p.υ (p.shift q) := by
    rw [h0, h1, h2, h3, h4, domNumShift]
    push_cast
    rw [p.roots.1, p.roots.2]
    ring
  have h : ((p.a * p.s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mul_pos p.ha p.s_pos).ne'
  rw [domEnergy, hn, p.det_eq, mul_left_comm (4 : ℂ), mul_div_mul_left _ _ h]

private theorem shift_near {q : DomVec} (hq : q ∈ domBox p.point p.radius 1) :
    ‖domDetShift p.α p.γ (p.shift q) - (p.α - p.γ ^ 2 : ℝ)‖ ≤ 5 / 32 ∧
      ‖domEnergy q - p.energy‖ ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, -, h5, -⟩ := p.params
  have h := p.shift_le hq
  have e0 : ‖p.shift q 0‖ ≤ 1 / (32 * p.width ^ 2) := h 0
  have e1 : ‖p.shift q 1‖ ≤ 1 / (32 * p.width ^ 2) := h 1
  have e2 : ‖p.shift q 2‖ ≤ 1 / (32 * p.width ^ 2) := h 2
  have e3 : ‖p.shift q 3‖ ≤ 1 / (32 * p.width) := by simpa using h 3
  have e4 : ‖p.shift q 4‖ ≤ 1 / (32 * p.width) := by simpa using h 4
  have hw := p.one_le_width
  constructor
  · refine (domDetShift_near h1 h2 h3 h4 hw e0 e1 e2).trans ?_
    have : 1 / (32 * p.width ^ 2) ≤ 1 / 32 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  · rw [p.energy_shift]
    exact domEnergyShift_near h1 h2 h3 h4 h5 p.energy_eq hw p.width_sq e0 e1 e2 e3 e4

private theorem norm_log_le {d : ℂ} (h1 : 1 / 2 ≤ ‖d‖) (h2 : ‖d‖ ≤ 3) : ‖log d‖ ≤ 6 := by
  have h0 : 0 < ‖d‖ := by linarith
  have h3 : |(log d).re| ≤ 2 := by
    rw [log_re, abs_le]
    constructor
    · have := Real.one_sub_inv_le_log_of_pos h0
      have h4 : ‖d‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h0 (by norm_num)]; linarith
      linarith
    · linarith [Real.log_le_sub_one_of_pos h0]
  have h4 : |(log d).im| ≤ 4 := by
    rw [log_im]
    exact (abs_arg_le_pi d).trans Real.pi_le_four
  exact (norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- The kernel on the box. -/
theorem domTwo_box {q : DomVec} (hq : q ∈ domBox p.point p.radius 1) (H : ℂ) :
    q ∈ domRegion ∧ ‖(domTwo H).1 q‖ ≤
      Real.exp (-H.re * Real.log (p.a * p.s) + 6 * ‖H‖ + 1 - p.energy) := by
  obtain ⟨h1, h2⟩ := p.shift_near hq
  obtain ⟨-, -, -, -, -, h5, h6⟩ := p.params
  set d := domDetShift p.α p.γ (p.shift q) with hd
  have has : 0 < p.a * p.s := mul_pos p.ha p.s_pos
  have hre : 1 / 2 ≤ d.re := by
    have := (abs_re_le_norm _).trans h1
    rw [sub_re, ofReal_re, abs_le] at this
    linarith [this.1]
  have hn1 : 1 / 2 ≤ ‖d‖ := hre.trans (re_le_norm d)
  have hn2 : ‖d‖ ≤ 3 := by
    have := norm_le_norm_add_norm_sub' d ((p.α - p.γ ^ 2 : ℝ) : ℂ)
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
    linarith
  have hd0 : d ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : q ∈ domRegion := by
    change domDet q ∈ slitPlane
    rw [p.det_eq]
    refine Or.inl ?_
    rw [re_ofReal_mul]
    exact mul_pos has (by linarith)
  refine ⟨hr, ?_⟩
  rw [domTwo_apply H hr, p.det_eq, ← hd,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr has.ne') hd0), ← exp_add, norm_exp,
    log_ofReal_mul has hd0]
  refine Real.exp_le_exp.mpr ?_
  have h7 : -(domEnergy q).re ≤ 1 - p.energy := by
    have := (abs_re_le_norm _).trans h2
    rw [sub_re, ofReal_re, abs_le] at this
    linarith [this.1]
  have h8 : (log d * -H).re ≤ 6 * ‖H‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (norm_log_le hn1 hn2) (norm_nonneg H)
  rw [add_re, neg_re, add_mul, add_re, re_ofReal_mul, neg_re]
  linarith

end DomShape

end QED.ChainProof.SetDModel
