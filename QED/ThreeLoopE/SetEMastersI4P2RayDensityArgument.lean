/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityLetters
public import QED.ThreeLoopE.SetEMastersI4P2OuterLeafCoordinates

/-!
# Set (e), master I₄: monomial arguments and their two alphabets

Every polylogarithm argument is a signed monomial in `z`, `1 - z`,
`1 - 2 z`, `1 - z (1 - z)` and the five root factors `p - e`. In a fixed
outer sector it is a monomial in the normalized sector letters, whose
leading factor is a monomial in the ray letters `x`, `1 + x`, `1 - x`,
`1 + x + x²` at `z = x / (1 + x)`.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Letters of the ray words. -/
inductive I4P2RayLetter
  | zero | plus | minus | quad
  deriving DecidableEq

/-- Logarithmic kernels of the ray letters. -/
noncomputable def i4P2RayKernel : I4P2RayLetter → ℝ → ℝ
  | .zero, x => x⁻¹
  | .plus, x => (1 + x)⁻¹
  | .minus, x => (x - 1)⁻¹
  | .quad, x => (1 + 2 * x) / (1 + x + x ^ 2)

/-- Letter functions of the ray alphabet. -/
noncomputable def i4P2RayFun : I4P2RayLetter → ℝ → ℝ
  | .zero, x => x
  | .plus, x => 1 + x
  | .minus, x => 1 - x
  | .quad, x => 1 + x + x ^ 2

theorem i4_p2_ray_alphabet : I4P2Alphabet i4P2RayKernel .zero i4P2RayFun where
  base _ := rfl
  letter_base _ := rfl
  cont a := by
    cases a <;> unfold i4P2RayKernel
    · exact continuousOn_id.inv₀ fun x hx => hx.1.ne'
    · exact ContinuousOn.inv₀ (by fun_prop) fun x hx => by linarith [hx.1]
    · exact ContinuousOn.inv₀ (by fun_prop) fun x hx => by linarith [hx.2]
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by nlinarith [hx.1]
  bound a ha b hb := by
    cases a
    · exact absurd rfl ha
    · refine ⟨1, zero_le_one, fun t ht => ?_⟩
      have h : 1 ≤ 1 + t := by linarith [ht.1]
      rw [i4P2RayKernel, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h))]
      exact inv_le_one_of_one_le₀ h
    · refine ⟨(1 - b)⁻¹, (inv_pos.mpr (sub_pos.mpr hb)).le, fun t ht => ?_⟩
      have h : 1 - b ≤ 1 - t := by linarith [ht.2]
      have h0 := sub_pos.mpr hb
      rw [i4P2RayKernel, abs_inv, abs_sub_comm, abs_of_pos (h0.trans_le h)]
      exact inv_anti₀ h0 h
    · refine ⟨2, zero_le_two, fun t ht => ?_⟩
      have h : 0 < 1 + t + t ^ 2 := by nlinarith [ht.1]
      rw [i4P2RayKernel, abs_of_pos (div_pos (by linarith [ht.1]) h), div_le_iff₀ h]
      nlinarith [ht.1]
  letter_zero a ha := by
    cases a
    · exact absurd rfl ha
    all_goals simp [i4P2RayFun]
  letter_ne a t ht := by
    cases a <;> unfold i4P2RayFun
    · exact ht.1.ne'
    · linarith [ht.1]
    · linarith [ht.2]
    · nlinarith [ht.1]
  letter_deriv a t ht := by
    have hi := hasDerivAt_id' t
    cases a <;> simp only [i4P2RayFun, i4P2RayKernel]
    · exact hi.congr_deriv (mul_inv_cancel₀ ht.1.ne').symm
    · exact (hi.const_add 1).congr_deriv (mul_inv_cancel₀ (by linarith [ht.1])).symm
    · refine (hi.const_sub 1).congr_deriv ?_
      have : t - 1 ≠ 0 := by linarith [ht.2]
      field_simp
      ring
    · have : 1 + t + t ^ 2 ≠ 0 := by nlinarith [ht.1]
      refine ((hi.const_add 1).add (hi.pow 2)).congr_deriv ?_
      field_simp
      norm_num
      ring
  letter_diff a := by cases a <;> unfold i4P2RayFun <;> fun_prop

/-- Letter functions of a sector chart. -/
noncomputable def i4P2SectorFun (j : I4ReciprocalSector) (z : ℝ) (e : I4OuterRoot) (t : ℝ) : ℝ :=
  if e = j.start then t else 1 - t / j.chart z e

theorem i4_p2_sector_alphabet (j : I4ReciprocalSector) {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) :
    I4P2Alphabet (i4ReciprocalKernel (I4OuterRoot.value z) j.start j.finish) j.start
      (i4P2SectorFun j z) := by
  have hinj := i4_outer_half_root_injective hz
  have hab : j.start ≠ j.finish := by cases j <;> decide
  have hno := i4_outer_sector_chart_avoids j hz
  have h0 (e : I4OuterRoot) (he : e ≠ j.start) : j.chart z e ≠ 0 := fun h =>
    he (i4_outer_sector_chart_injective j hz (h.trans (i4_outer_sector_start_chart j z).symm))
  have hne (e : I4OuterRoot) {t : ℝ} (ht : t ∈ Ioo 0 1) : t - j.chart z e ≠ 0 := fun h =>
    hno e (sub_eq_zero.mp h ▸ ht)
  refine
    { base := i4_reciprocal_kernel_at_start _ _ _
      cont := i4_reciprocal_kernel_continuous hno
      bound := i4_reciprocal_kernel_bounded hinj hab hno
      letter_base := fun t => ite_eq_left rfl
      letter_zero := fun e he => by simp [i4P2SectorFun, he]
      letter_ne := fun e t ht => ?_
      letter_deriv := fun e t ht => ?_
      letter_diff := fun e => ?_ }
  · unfold i4P2SectorFun
    split
    · exact ht.1.ne'
    · next he =>
      intro h
      apply hne e ht
      have := h0 e he
      field_simp at h
      linarith
  · by_cases he : e = j.start
    · subst he
      rw [i4_reciprocal_kernel_at_start]
      rw [show i4P2SectorFun j z j.start = fun t => t from funext fun _ => ite_eq_left rfl]
      exact (hasDerivAt_id' t).congr_deriv (mul_inv_cancel₀ ht.1.ne').symm
    · rw [show i4P2SectorFun j z e = fun t => 1 - t / j.chart z e from
        funext fun _ => ite_eq_right he]
      refine (((hasDerivAt_id' t).div_const (j.chart z e)).const_sub 1).congr_deriv ?_
      have h1 := hne e ht
      have h2 := h0 e he
      change _ = _ * (t - j.chart z e)⁻¹
      field_simp
      ring
  · unfold i4P2SectorFun
    split <;> fun_prop

/-- A signed monomial in the ray factors `z`, `1 - z`, `1 - 2 z`, `1 - z (1 - z)`. -/
structure I4P2RayMonomial where
  neg : Bool
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace I4P2RayMonomial

/-- The sign of a monomial. -/
def sign (m : I4P2RayMonomial) : ℝ := if m.neg then -1 else 1

/-- Evaluate a ray monomial. -/
noncomputable def value (m : I4P2RayMonomial) (z : ℝ) : ℝ :=
  m.sign * (z ^ m.a * (1 - z) ^ m.b * (1 - 2 * z) ^ m.c * (1 - z * (1 - z)) ^ m.d)

/-- Product of ray monomials. -/
def mul (m n : I4P2RayMonomial) : I4P2RayMonomial :=
  ⟨xor m.neg n.neg, m.a + n.a, m.b + n.b, m.c + n.c, m.d + n.d⟩

/-- Integer power of a ray monomial. -/
def pow (m : I4P2RayMonomial) (n : ℤ) : I4P2RayMonomial :=
  ⟨m.neg && decide (n % 2 = 1), m.a * n, m.b * n, m.c * n, m.d * n⟩

/-- Exponents of the ray letters at `z = x / (1 + x)`. -/
def letters (m : I4P2RayMonomial) : List (ℤ × I4P2RayLetter) :=
  [(m.a, .zero), (-m.a - m.b - m.c - 2 * m.d, .plus), (m.c, .minus), (m.d, .quad)]

theorem sign_ne (m : I4P2RayMonomial) : m.sign ≠ 0 := by unfold sign; split <;> norm_num

theorem factors_ne {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) :
    z ≠ 0 ∧ 1 - z ≠ 0 ∧ 1 - 2 * z ≠ 0 ∧ 1 - z * (1 - z) ≠ 0 := by
  obtain ⟨h0, h1⟩ := hz
  refine ⟨h0.ne', by linarith, by linarith, by nlinarith⟩

theorem value_ne (m : I4P2RayMonomial) {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) : m.value z ≠ 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := factors_ne hz
  exact mul_ne_zero m.sign_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h0)
    (zpow_ne_zero _ h1)) (zpow_ne_zero _ h2)) (zpow_ne_zero _ h3))

theorem value_mul (m n : I4P2RayMonomial) {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) :
    (m.mul n).value z = m.value z * n.value z := by
  obtain ⟨h0, h1, h2, h3⟩ := factors_ne hz
  have hs : (m.mul n).sign = m.sign * n.sign := by
    unfold sign mul
    cases m.neg <;> cases n.neg <;> norm_num
  rw [value, hs]
  simp only [mul, value, zpow_add₀ h0, zpow_add₀ h1, zpow_add₀ h2, zpow_add₀ h3]
  ring

theorem value_pow (m : I4P2RayMonomial) (n : ℤ) (z : ℝ) :
    (m.pow n).value z = m.value z ^ n := by
  have hs : (m.pow n).sign = m.sign ^ n := by
    unfold sign pow
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · have hn := Int.even_iff.mpr h
      cases m.neg <;> simp [h, hn.neg_one_zpow]
    · have hn := Int.odd_iff.mpr h
      cases m.neg <;> simp [h, hn.neg_one_zpow]
  rw [value, hs]
  simp only [pow, value, zpow_mul, mul_zpow]

theorem value_letters (m : I4P2RayMonomial) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    m.value (x / (1 + x)) = i4P2Monomial i4P2RayFun m.sign m.letters x := by
  have h1 : 1 + x ≠ 0 := by linarith [hx.1]
  have e1 : 1 - x / (1 + x) = (1 + x)⁻¹ := by field_simp; ring
  have e2 : 1 - 2 * (x / (1 + x)) = (1 - x) * (1 + x)⁻¹ := by field_simp; ring
  have e3 : 1 - x / (1 + x) * (1 - x / (1 + x)) = (1 + x + x ^ 2) * ((1 + x)⁻¹) ^ (2 : ℤ) := by
    rw [e1]
    norm_cast
    field_simp
    ring
  have e4 : (1 + x) ^ (-m.a - m.b - m.c - 2 * m.d) =
      ((1 + x)⁻¹) ^ m.a * ((1 + x)⁻¹) ^ m.b * ((1 + x)⁻¹) ^ m.c *
        (((1 + x)⁻¹) ^ (2 : ℤ)) ^ m.d := by
    rw [← zpow_mul, ← zpow_add₀ (inv_ne_zero h1), ← zpow_add₀ (inv_ne_zero h1),
      ← zpow_add₀ (inv_ne_zero h1), inv_zpow, ← zpow_neg]
    congr 1
    ring
  rw [value, e3, e2, e1, div_eq_mul_inv]
  simp only [i4P2Monomial, letters, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    i4P2RayFun, mul_zpow, e4]
  ring

end I4P2RayMonomial

/-- A signed monomial in the ray factors and the five root factors. -/
structure I4P2Argument where
  ray : I4P2RayMonomial
  p0 : ℤ
  pK : ℤ
  pL : ℤ
  pR : ℤ
  p1 : ℤ

namespace I4P2Argument

/-- Evaluate an argument in the physical variables. -/
noncomputable def value (a : I4P2Argument) (z p : ℝ) : ℝ :=
  a.ray.value z * (p ^ a.p0 * (p - z * (1 - z)) ^ a.pK * (p - z) ^ a.pL *
    (p - (1 - z)) ^ a.pR * (p - 1) ^ a.p1)

/-- Product of arguments. -/
def mul (a b : I4P2Argument) : I4P2Argument :=
  ⟨a.ray.mul b.ray, a.p0 + b.p0, a.pK + b.pK, a.pL + b.pL, a.pR + b.pR, a.p1 + b.p1⟩

/-- Integer power of an argument. -/
def pow (a : I4P2Argument) (n : ℤ) : I4P2Argument :=
  ⟨a.ray.pow n, a.p0 * n, a.pK * n, a.pL * n, a.pR * n, a.p1 * n⟩

/-- Quotient of arguments. -/
def div (a b : I4P2Argument) : I4P2Argument := a.mul (b.pow (-1))

/-- The negated argument. -/
def neg (a : I4P2Argument) : I4P2Argument :=
  ⟨⟨!a.ray.neg, a.ray.a, a.ray.b, a.ray.c, a.ray.d⟩, a.p0, a.pK, a.pL, a.pR, a.p1⟩

/-- The exponent of a root factor. -/
def order (a : I4P2Argument) : I4OuterRoot → ℤ
  | .zero => a.p0
  | .prod => a.pK
  | .left => a.pL
  | .right => a.pR
  | .one => a.p1

/-- The root factors with their exponents. -/
def roots (a : I4P2Argument) : List (ℤ × I4OuterRoot) :=
  [(a.p0, .zero), (a.pK, .prod), (a.pL, .left), (a.pR, .right), (a.p1, .one)]

end I4P2Argument

/-- The factor of `p - e` that is constant on a sector: the chart width for the
starting root, otherwise the difference between the starting root and `e`. -/
def I4ReciprocalSector.gap : I4ReciprocalSector → I4OuterRoot → I4P2RayMonomial
  | .zeroProd, .zero => ⟨false, 1, 1, 0, 0⟩
  | .zeroProd, .prod => ⟨true, 1, 1, 0, 0⟩
  | .zeroProd, .left => ⟨true, 1, 0, 0, 0⟩
  | .zeroProd, .right => ⟨true, 0, 1, 0, 0⟩
  | .zeroProd, .one => ⟨true, 0, 0, 0, 0⟩
  | .prodLeft, .zero => ⟨false, 1, 1, 0, 0⟩
  | .prodLeft, .prod => ⟨false, 2, 0, 0, 0⟩
  | .prodLeft, .left => ⟨true, 2, 0, 0, 0⟩
  | .prodLeft, .right => ⟨true, 0, 2, 0, 0⟩
  | .prodLeft, .one => ⟨true, 0, 0, 0, 1⟩
  | .leftRight, .zero => ⟨false, 1, 0, 0, 0⟩
  | .leftRight, .prod => ⟨false, 2, 0, 0, 0⟩
  | .leftRight, .left => ⟨false, 0, 0, 1, 0⟩
  | .leftRight, .right => ⟨true, 0, 0, 1, 0⟩
  | .leftRight, .one => ⟨true, 0, 1, 0, 0⟩
  | .rightOne, .zero => ⟨false, 0, 1, 0, 0⟩
  | .rightOne, .prod => ⟨false, 0, 2, 0, 0⟩
  | .rightOne, .left => ⟨false, 0, 0, 1, 0⟩
  | .rightOne, .right => ⟨false, 1, 0, 0, 0⟩
  | .rightOne, .one => ⟨true, 1, 0, 0, 0⟩

theorem i4_p2_sector_gap_value (j : I4ReciprocalSector) (e : I4OuterRoot) (z : ℝ) :
    (j.gap e).value z = if e = j.start then j.finish.value z - j.start.value z
      else j.start.value z - e.value z := by
  cases j <;> cases e <;>
    simp [I4ReciprocalSector.gap, I4P2RayMonomial.value, I4P2RayMonomial.sign,
      I4ReciprocalSector.start, I4ReciprocalSector.finish, I4OuterRoot.value] <;>
    norm_cast <;> ring

theorem i4_p2_root_factor_chart (j : I4ReciprocalSector) (e : I4OuterRoot) {z : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (t : ℝ) :
    j.start.value z + (j.finish.value z - j.start.value z) * t - e.value z =
      (j.gap e).value z * i4P2SectorFun j z e t := by
  rw [i4_p2_sector_gap_value]
  unfold i4P2SectorFun
  split
  · next h =>
    subst h
    ring
  · next h =>
    have hL := (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'
    have he : e.value z - j.start.value z ≠ 0 :=
      sub_ne_zero.mpr ((i4_outer_half_root_injective hz).ne h)
    simp only [I4ReciprocalSector.chart, i4ReciprocalCoordinate]
    field_simp
    ring

namespace I4P2Argument

/-- The leading ray factor of an argument on a sector. -/
def lead (a : I4P2Argument) (j : I4ReciprocalSector) : I4P2RayMonomial :=
  a.ray.mul (((((j.gap .zero).pow a.p0).mul ((j.gap .prod).pow a.pK)).mul
    ((j.gap .left).pow a.pL)).mul (((j.gap .right).pow a.pR).mul ((j.gap .one).pow a.p1)))

theorem base_order (a : I4P2Argument) (j : I4ReciprocalSector) :
    i4P2BaseOrder j.start a.roots = a.order j.start := by
  cases j <;> simp [i4P2BaseOrder, roots, order, I4ReciprocalSector.start]

theorem value_chart (a : I4P2Argument) (j : I4ReciprocalSector) {z : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (t : ℝ) :
    a.value z (j.start.value z + (j.finish.value z - j.start.value z) * t) =
      i4P2Monomial (i4P2SectorFun j z) ((a.lead j).value z) a.roots t := by
  have H (e : I4OuterRoot) := i4_p2_root_factor_chart j e hz t
  have h0 := H .zero
  have hK := H .prod
  have hL := H .left
  have hR := H .right
  have h1 := H .one
  generalize j.start.value z + (j.finish.value z - j.start.value z) * t = p at *
  simp only [I4OuterRoot.value, sub_zero] at h0 hK hL hR h1
  rw [value, hK, hL, hR, h1, h0]
  simp only [lead, I4P2RayMonomial.value_mul _ _ hz,
    I4P2RayMonomial.value_pow, i4P2Monomial, roots, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_zpow]
  ring

theorem value_point (a : I4P2Argument) (j : I4ReciprocalSector) {z : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (p : ℝ) :
    a.value z p =
      i4P2Monomial (i4P2SectorFun j z) ((a.lead j).value z) a.roots (j.point z p) := by
  rw [← value_chart a j hz, i4_outer_sector_point_back j hz]

/-- Nonvanishing of all factors of an argument. -/
theorem factors_ne (j : I4ReciprocalSector) {z p : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    p ≠ 0 ∧ p - z * (1 - z) ≠ 0 ∧ p - z ≠ 0 ∧ p - (1 - z) ≠ 0 ∧ p - 1 ≠ 0 := by
  obtain ⟨_, _, _, h0, h1, _, _, _, hL, hR, hK⟩ := i4_p2_leaf_denominator_facts j hz hp
  exact ⟨h0, hK, hL, hR, h1⟩

theorem value_ne (a : I4P2Argument) (j : I4ReciprocalSector) {z p : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) : a.value z p ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := factors_ne j hz hp
  exact mul_ne_zero (a.ray.value_ne hz) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (zpow_ne_zero _ h0) (zpow_ne_zero _ h1)) (zpow_ne_zero _ h2)) (zpow_ne_zero _ h3))
    (zpow_ne_zero _ h4))

theorem value_mul (a b : I4P2Argument) (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (a.mul b).value z p = a.value z p * b.value z p := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := factors_ne j hz hp
  simp only [value, mul, I4P2RayMonomial.value_mul _ _ hz, zpow_add₀ h0, zpow_add₀ h1,
    zpow_add₀ h2, zpow_add₀ h3, zpow_add₀ h4]
  ring

theorem value_pow (a : I4P2Argument) (n : ℤ) (z p : ℝ) :
    (a.pow n).value z p = a.value z p ^ n := by
  simp only [value, pow, I4P2RayMonomial.value_pow, zpow_mul, mul_zpow]

theorem value_div (a b : I4P2Argument) (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (a.div b).value z p = a.value z p / b.value z p := by
  rw [div, value_mul a _ j hz hp, value_pow, zpow_neg_one, div_eq_mul_inv]

theorem value_neg (a : I4P2Argument) (z p : ℝ) : a.neg.value z p = -a.value z p := by
  obtain ⟨⟨s, _, _, _, _⟩, _, _, _, _, _⟩ := a
  cases s <;> simp [value, neg, I4P2RayMonomial.value, I4P2RayMonomial.sign]

end I4P2Argument

end QED.ThreeLoopE

end
