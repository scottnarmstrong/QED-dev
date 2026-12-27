/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPathData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the coefficients of the first form

One identity between rational functions of `x` for each function in each equation, and the
equations themselves as identities in the values of the functions. The text is written by a script.
-/

public section

open Real QED.Polylog QED.TwoLoop.UnitVPLink QED.Quadrature.ListPoly

namespace QED.FourLoop.DressedLoop.Num.Path

/-- The point `x` of the interval, the momentum `k` and the value `d` of a denominator. -/
structure At (den : List ℤ) (x k d : ℝ) : Prop where
  pos : 0 < x
  lt : x < 1
  arg : k = x ^ 2 / (1 - x)
  den : ev den x = d

namespace At
variable {den : List ℤ} {x k d : ℝ}

theorem ne (h : At den x k d) : x ≠ 0 ∧ 1 - x ≠ 0 ∧ x - 1 ≠ 0 ∧ 2 - x ≠ 0 ∧ x - 2 ≠ 0 ∧
    x ^ 2 - 16 * x + 16 ≠ 0 := by
  have h0 := h.pos
  have h1 := h.lt
  exact ⟨h0.ne', by linarith, by linarith, by linarith, by linarith, by nlinarith⟩

theorem four (h : At den x k d) : k + 4 = (2 - x) ^ 2 / (1 - x) := by
  have := h.ne.2.1
  rw [h.arg]; field_simp; ring

theorem sixteen (h : At den x k d) : k + 16 = (x ^ 2 - 16 * x + 16) / (1 - x) := by
  have := h.ne.2.1
  rw [h.arg]; field_simp; ring

theorem split (h : At den x k d) : ∃ s, s = x ^ 2 - 16 * x + 16 ∧ s ≠ 0 ∧ x ≠ 0 ∧ 1 - x ≠ 0 ∧
    x - 1 ≠ 0 ∧ 2 - x ≠ 0 ∧ x - 2 ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h.ne
  exact ⟨_, rfl, h5, h0, h1, h2, h3, h4⟩

end At

theorem firstDen_eq (x : ℝ) : ev firstDen x =
    -6 * x * (x - 2) ^ 5 * (x - 1) ^ 2 * (x ^ 2 - 16 * x + 16) := by
  simp only [firstDen, ev_cons, ev_nil]
  push_cast
  ring

theorem first_0_0 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(k + 2) / (k * (k + 4)) * (x * (2 -
    x) / (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-33984 + x * (43776 + x * (-36096 + x * (19584
    + x * (-6876 + x * (1464 + x * (-162 + x * (6 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_0_one {x k d : ℝ} (h : At firstDen x k d) : 1 * (2 / (k * (k + 4)) * (x * (2 - x) /
    (1 - x) ^ 2)) = (3072 + x * (-15360 + x * (32448 + x * (-37632 + x * (26016 + x * (-10848 + x
    * (2604 + x * (-312 + x * (12 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_1_1 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) =
    (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 + x *
    (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_1_2 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-1 / (2 * k) * (x * (2 - x) /
    (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-33216 + x * (40704 + x * (-31056 + x * (15216 + x
    * (-4740 + x * (888 + x * (-87 + x * (3 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_1_log {x k d : ℝ} (h : At firstDen x k d) : ((x * (2 - x) / (1 - x) ^ 2) / (2 * k ^
    2)) = (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 +
    x * (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (-(1 / (2 * k))) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_2_1 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (2 * (k ^ 2 + 6 * k - 4) / (k *
    (k + 4) * (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (-768 + x * (3840 + x * (-6912 + x *
    (4608 + x * (1488 + x * (-4464 + x * (3096 + x * (-1056 + x * (180 + x * (-12 + x *
    0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_2_2 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) +
    (1 / k) * (-2 * (k + 10) / ((k + 4) * (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (-6144 + x *
    (30720 + x * (-68352 + x * (89088 + x * (-74784 + x * (41568 + x * (-15072 + x * (3360 + x *
    (-402 + x * (18 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_2_one {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-6 / ((k + 4) * (k + 16)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (-576 + x * (2880 + x * (-6048 + x * (6912 + x * (-4644 + x *
    (1836 + x * (-396 + x * (36 + x * 0)))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_2_log {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (4 / (k * (k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (-768 + x * (3840 + x * (-6912 + x * (4608 + x * (1488 + x *
    (-4464 + x * (3096 + x * (-1056 + x * (180 + x * (-12 + x * 0)))))))))) / d * (-(1 / (2 * k)))
    + (576 + x * (-2880 + x * (6144 + x * (-7296 + x * (5268 + x * (-2364 + x * (642 + x * (-96 +
    x * (6 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_3_1 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (2 * (k - 2) / (3 * k) * (x * (2
    - x) / (1 - x) ^ 2)) = (-8192 + x * (40960 + x * (-84480 + x * (92160 + x * (-54912 + x *
    (14208 + x * (2400 + x * (-2880 + x * (840 + x * (-104 + x * (4 + x * 0))))))))))) / d * (1 /
    k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_3_2 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-(k - 8) / (3 * k) * (x * (2 -
    x) / (1 - x) ^ 2)) = (16384 + x * (-81920 + x * (175104 + x * (-208896 + x * (151680 + x *
    (-67968 + x * (17760 + x * (-2112 + x * (-72 + x * (40 + x * (-2 + x * 0))))))))))) / d * (1 /
    k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_3_3 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) =
    (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 + x *
    (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_3_log {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (2 / (3 * k) * (x * (2 - x) /
    (1 - x) ^ 2)) = (-8192 + x * (40960 + x * (-84480 + x * (92160 + x * (-54912 + x * (14208 + x
    * (2400 + x * (-2880 + x * (840 + x * (-104 + x * (4 + x * 0))))))))))) / d * (-(1 / (2 * k)))
    + (2048 + x * (-10240 + x * (22144 + x * (-27136 + x * (20704 + x * (-10144 + x * (3160 + x *
    (-592 + x * (58 + x * (-2 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_4_0 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (1 * (x * (2 - x) / (1 - x) ^
    2)) = (6144 + x * (-30720 + x * (66432 + x * (-81408 + x * (62112 + x * (-30432 + x * (9480 +
    x * (-1776 + x * (174 + x * (-6 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_4_4 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) =
    (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 + x *
    (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_5_1 {x k d : ℝ} (h : At firstDen x k d) : 1 * (6 / (k + 4) * (x * (2 - x) / (1 - x)
    ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (9216 + x * (-27648 + x * (32832 + x * (-19584 + x
    * (6048 + x * (-864 + x * (36 + x * 0))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_5_3 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-3 / (k * (k + 4)) * (x * (2 - x) /
    (1 - x) ^ 2)) = (0 + x * (0 + x * (-4608 + x * (18432 + x * (-30240 + x * (26208 + x * (-12816
    + x * (3456 + x * (-450 + x * (18 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_5_5 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-1 / (k + 4) * (x * (2 - x) / (1 - x)
    ^ 2)) = (0 + x * (0 + x * (-1536 + x * (6144 + x * (-10080 + x * (8736 + x * (-4272 + x *
    (1152 + x * (-150 + x * (6 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem first_5_6 {x k d : ℝ} (h : At firstDen x k d) : 1 * (6 / (k + 4) * (x * (2 - x) / (1 - x)
    ^ 2)) = (0 + x * (0 + x * (9216 + x * (-36864 + x * (60480 + x * (-52416 + x * (25632 + x *
    (-6912 + x * (900 + x * (-36 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem first_5_8 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-3 / (k * (k + 4)) * (x * (2 - x) /
    (1 - x) ^ 2)) = (0 + x * (0 + x * (-4608 + x * (18432 + x * (-30240 + x * (26208 + x * (-12816
    + x * (3456 + x * (-450 + x * (18 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_5_log {x k d : ℝ} (h : At firstDen x k d) : 0 = (0 + x * (0 + x * (0 + x * (0 + x *
    (9216 + x * (-27648 + x * (32832 + x * (-19584 + x * (6048 + x * (-864 + x * (36 + x *
    0))))))))))) / d * (-(1 / (2 * k))) + (0 + x * (0 + x * (4608 + x * (-18432 + x * (30240 + x *
    (-26208 + x * (12816 + x * (-3456 + x * (450 + x * (-18 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_1 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 * (5 * k - 4) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (-1536 + x * (6144 + x * (-8064 + x *
    (2688 + x * (2784 + x * (-2880 + x * (984 + x * (-120 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_3 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-15 / (k * (k + 4) * (k + 16)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (-1440 + x * (5760 + x * (-9360 + x * (7920 + x *
    (-3690 + x * (900 + x * (-90 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_5 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(7 * k - 8) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (768 + x * (-3840 + x * (7392 + x * (-6528 + x * (1824 +
    x * (1248 + x * (-1194 + x * (372 + x * (-42 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_6 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(k ^ 2 - 30 * k + 32) / (k * (k + 4)
    * (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-29376 + x * (25344 +
    x * (-6144 + x * (-5760 + x * (4932 + x * (-1416 + x * (126 + x * (6 + x * 0)))))))))) / d :=
    by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_7 {x k d : ℝ} (h : At firstDen x k d) : 1 * (3 / (2 * k * (k + 4) * (k + 16)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (144 + x * (-576 + x * (936 + x * (-792 + x *
    (369 + x * (-90 + x * (9 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_8 {x k d : ℝ} (h : At firstDen x k d) : 1 * (3 * (k - 12) / (2 * k * (k + 4) * (k
    + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (-1728 + x * (6912 + x * (-11088 + x
    * (9072 + x * (-3924 + x * (792 + x * (-27 + x * (-9 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_9 {x k d : ℝ} (h : At firstDen x k d) : 1 * (3 / (2 * k * (k + 4) * (k + 16)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (144 + x * (-576 + x * (936 + x * (-792 + x *
    (369 + x * (-90 + x * (9 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_6_log {x k d : ℝ} (h : At firstDen x k d) : 1 * ((k - 8) / (k * (k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (-1536 + x * (6144 + x * (-8064 + x * (2688
    + x * (2784 + x * (-2880 + x * (984 + x * (-120 + x * 0)))))))))) / d * (-(1 / (2 * k))) +
    (-1536 + x * (7680 + x * (-15072 + x * (14208 + x * (-5520 + x * (-912 + x * (1650 + x * (-564
    + x * (66 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_7_1 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (4 * (x * (2 - x) / (1 - x) ^
    2)) = (0 + x * (0 + x * (24576 + x * (-98304 + x * (167424 + x * (-158208 + x * (90240 + x *
    (-31488 + x * (6432 + x * (-672 + x * (24 + x * 0))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_7_6 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (4 * (x * (2 - x) / (1 - x) ^
    2)) = (24576 + x * (-122880 + x * (265728 + x * (-325632 + x * (248448 + x * (-121728 + x *
    (37920 + x * (-7104 + x * (696 + x * (-24 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_7_7 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) =
    (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 + x *
    (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_7_log {x k d : ℝ} (h : At firstDen x k d) : 0 = (0 + x * (0 + x * (24576 + x *
    (-98304 + x * (167424 + x * (-158208 + x * (90240 + x * (-31488 + x * (6432 + x * (-672 + x *
    (24 + x * 0))))))))))) / d * (-(1 / (2 * k))) + (12288 + x * (-61440 + x * (132864 + x *
    (-162816 + x * (124224 + x * (-60864 + x * (18960 + x * (-3552 + x * (348 + x * (-12 + x *
    0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_1 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (24 * (k + 2) / ((k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (4608 + x * (-18432 + x * (32256 + x *
    (-32256 + x * (19872 + x * (-7488 + x * (1584 + x * (-144 + x * 0)))))))))) / d * (1 / k) :=
    by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_3 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-16 * (k + 1) / (k * (k + 4) *
    (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (-1536 + x * (7680 + x * (-17664 + x * (24576 + x *
    (-22368 + x * (13344 + x * (-4992 + x * (1056 + x * (-96 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_5 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-6 * (k - 4) / ((k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (2304 + x * (-11520 + x * (23616 + x * (-25344 + x *
    (14832 + x * (-4176 + x * (108 + x * (216 + x * (-36 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_6 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (48 * k / ((k + 4) * (k + 16)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (4608 + x * (-18432 + x * (29952 + x *
    (-25344 + x * (11808 + x * (-2880 + x * (288 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_7 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * ((k - 8) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (-768 + x * (3840 + x * (-7968 + x * (8832 + x * (-5568
    + x * (1920 + x * (-282 + x * (-12 + x * (6 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_8 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) +
    (1 / k) * ((k - 26) / ((k + 4) * (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (-6144 + x *
    (30720 + x * (-68928 + x * (91392 + x * (-78240 + x * (43872 + x * (-15540 + x * (3144 + x *
    (-276 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_9 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * ((k - 8) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (-768 + x * (3840 + x * (-7968 + x * (8832 + x * (-5568
    + x * (1920 + x * (-282 + x * (-12 + x * (6 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_8_log {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-24 / ((k + 4) * (k + 16)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (4608 + x * (-18432 + x * (32256 + x *
    (-32256 + x * (19872 + x * (-7488 + x * (1584 + x * (-144 + x * 0)))))))))) / d * (-(1 / (2 *
    k))) + (0 + x * (0 + x * (1152 + x * (-4608 + x * (7488 + x * (-6336 + x * (2952 + x * (-720 +
    x * (72 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_9_5 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (2 * (x * (2 - x) / (1 - x) ^
    2)) = (12288 + x * (-61440 + x * (132864 + x * (-162816 + x * (124224 + x * (-60864 + x *
    (18960 + x * (-3552 + x * (348 + x * (-12 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_9_6 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-8 * (x * (2 - x) / (1 - x) ^
    2)) = (-49152 + x * (245760 + x * (-531456 + x * (651264 + x * (-496896 + x * (243456 + x *
    (-75840 + x * (14208 + x * (-1392 + x * (48 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_9_8 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-1 * (x * (2 - x) / (1 - x) ^
    2)) = (0 + x * (0 + x * (-6144 + x * (24576 + x * (-41856 + x * (39552 + x * (-22560 + x *
    (7872 + x * (-1608 + x * (168 + x * (-6 + x * 0))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_9_9 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) =
    (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 + x *
    (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_1 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 * (k - 2) / (k * (k + 4) ^ 2) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (-3072 + x * (12288 + x * (-17856 + x * (10560 +
    x * (-912 + x * (-1440 + x * (456 + x * (-24 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_3 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-2 * (k - 2) / (k ^ 2 * (k + 4) ^ 2)
    * (x * (2 - x) / (1 - x) ^ 2)) = (1536 + x * (-7680 + x * (15072 + x * (-14208 + x * (5736 + x
    * (264 + x * (-948 + x * (240 + x * (-12 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_4 {x k d : ℝ} (h : At firstDen x k d) : 1 * (1 / (k ^ 2 * (k + 4)) * (x * (2 - x)
    / (1 - x) ^ 2)) = (1536 + x * (-7680 + x * (16224 + x * (-18816 + x * (13008 + x * (-5424 + x
    * (1302 + x * (-156 + x * (6 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_5 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 / (k * (k + 4) ^ 2) * (x * (2 - x)
    / (1 - x) ^ 2)) = (1536 + x * (-7680 + x * (15840 + x * (-17280 + x * (10584 + x * (-3528 + x
    * (552 + x * (-24 + x * 0)))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_6 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 * (k - 2) / (k * (k + 4) ^ 2) * (x
    * (2 - x) / (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-30144 + x * (28416 + x * (-11472 + x *
    (-528 + x * (1896 + x * (-480 + x * (24 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_8 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-2 * (k - 2) / (k ^ 2 * (k + 4) ^ 2)
    * (x * (2 - x) / (1 - x) ^ 2)) = (1536 + x * (-7680 + x * (15072 + x * (-14208 + x * (5736 + x
    * (264 + x * (-948 + x * (240 + x * (-12 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_10 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-2 * (k + 3) / (k * (k + 4)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (-9216 + x * (46080 + x * (-100416 + x * (125184 + x * (-98208 + x *
    (50016 + x * (-16356 + x * (3240 + x * (-336 + x * (12 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_10_log {x k d : ℝ} (h : At firstDen x k d) : 0 = (0 + x * (0 + x * (-3072 + x *
    (12288 + x * (-17856 + x * (10560 + x * (-912 + x * (-1440 + x * (456 + x * (-24 + x *
    0)))))))))) / d * (-(1 / (2 * k))) + (-1536 + x * (7680 + x * (-15072 + x * (14208 + x *
    (-5736 + x * (-264 + x * (948 + x * (-240 + x * (12 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_1 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-2 * (k - 12) / (k * (k + 4)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (36864 + x * (-147456 + x * (238848 + x * (-200448
    + x * (91584 + x * (-21120 + x * (1584 + x * (144 + x * (-12 + x * 0))))))))))) / d * (1 / k)
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_3 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 * (k - 1) / (k ^ 2 * (k + 4)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (-6144 + x * (30720 + x * (-58752 + x * (50688 + x * (-11712 + x *
    (-13248 + x * (11880 + x * (-3984 + x * (576 + x * (-24 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_4 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-1 / k ^ 2 * (x * (2 - x) / (1 - x)
    ^ 2)) = (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480
    + x * (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_5 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-6 / (k * (k + 4)) * (x * (2 - x) /
    (1 - x) ^ 2)) = (-9216 + x * (46080 + x * (-97344 + x * (112896 + x * (-78048 + x * (32544 + x
    * (-7812 + x * (936 + x * (-36 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_6 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-2 * (k - 12) / (k * (k + 4)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (36864 + x * (-184320 + x * (386304 + x * (-439296 + x * (292032 + x
    * (-112704 + x * (22704 + x * (-1440 + x * (-156 + x * (12 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_7 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-1 / (k ^ 2 * (k + 4)) * (x * (2 -
    x) / (1 - x) ^ 2)) = (-1536 + x * (7680 + x * (-16224 + x * (18816 + x * (-13008 + x * (5424 +
    x * (-1302 + x * (156 + x * (-6 + x * 0))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_8 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 * (k - 1) / (k ^ 2 * (k + 4)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (-6144 + x * (30720 + x * (-58752 + x * (50688 + x * (-11712 + x *
    (-13248 + x * (11880 + x * (-3984 + x * (576 + x * (-24 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_10 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 / k * (x * (2 - x) / (1 - x) ^
    2)) = (24576 + x * (-122880 + x * (265728 + x * (-325632 + x * (248448 + x * (-121728 + x *
    (37920 + x * (-7104 + x * (696 + x * (-24 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_11 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(k + 2) / (k * (k + 4)) * (x * (2
    - x) / (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-33984 + x * (43776 + x * (-36096 + x *
    (19584 + x * (-6876 + x * (1464 + x * (-162 + x * (6 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_11_log {x k d : ℝ} (h : At firstDen x k d) : 0 = (0 + x * (0 + x * (36864 + x *
    (-147456 + x * (238848 + x * (-200448 + x * (91584 + x * (-21120 + x * (1584 + x * (144 + x *
    (-12 + x * 0))))))))))) / d * (-(1 / (2 * k))) + (18432 + x * (-92160 + x * (193152 + x *
    (-219648 + x * (146016 + x * (-56352 + x * (11352 + x * (-720 + x * (-78 + x * (6 + x *
    0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_0 {x k d : ℝ} (h : At firstDen x k d) : 1 * (1 / (2 * k * (k + 4)) * (x * (2 - x)
    / (1 - x) ^ 2)) = (768 + x * (-3840 + x * (8112 + x * (-9408 + x * (6504 + x * (-2712 + x *
    (651 + x * (-78 + x * (3 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_1 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(k ^ 3 - 24 * k ^ 2 - 24 * k + 64)
    / (3 * k ^ 2 * (k + 4) ^ 3) * (x * (2 - x) / (1 - x) ^ 2)) = (-2048 + x * (10240 + x * (-19840
    + x * (17920 + x * (-5584 + x * (-2960 + x * (3104 + x * (-848 + x * (14 + x * (2 + x *
    0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_2 {x k d : ℝ} (h : At firstDen x k d) : 1 * ((k + 16) / (6 * k ^ 2 * (k + 4)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (4096 + x * (-20480 + x * (43520 + x * (-51200 + x * (36368 + x
    * (-15920 + x * (4184 + x * (-608 + x * (41 + x * (-1 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_3 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(7 * k + 16) / (k ^ 2 * (k + 4) ^
    3) * (x * (2 - x) / (1 - x) ^ 2)) = (-1536 + x * (7680 + x * (-16128 + x * (18432 + x *
    (-12330 + x * (4734 + x * (-894 + x * (42 + x * 0)))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_4 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-2 / (k ^ 2 * (k + 4) ^ 2) * (x * (2
    - x) / (1 - x) ^ 2)) = (-768 + x * (3840 + x * (-7920 + x * (8640 + x * (-5292 + x * (1764 + x
    * (-276 + x * (12 + x * 0)))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_5 {x k d : ℝ} (h : At firstDen x k d) : 1 * (4 / (k * (k + 4) ^ 3) * (x * (2 - x)
    / (1 - x) ^ 2)) = (384 + x * (-1920 + x * (3864 + x * (-3936 + x * (2064 + x * (-480 + x * (24
    + x * 0))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_6 {x k d : ℝ} (h : At firstDen x k d) : 1 * (6 / (k + 4) ^ 3 * (x * (2 - x) / (1
    - x) ^ 2)) = (0 + x * (0 + x * (576 + x * (-2304 + x * (3492 + x * (-2412 + x * (684 + x *
    (-36 + x * 0)))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem first_12_7 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-1 / (2 * k ^ 2 * (k + 4) ^ 2) * (x
    * (2 - x) / (1 - x) ^ 2)) = (-192 + x * (960 + x * (-1980 + x * (2160 + x * (-1323 + x * (441
    + x * (-69 + x * (3 + x * 0)))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_8 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(k ^ 2 + 16 * k + 24) / (2 * k ^ 2
    * (k + 4) ^ 3) * (x * (2 - x) / (1 - x) ^ 2)) = (-1152 + x * (5760 + x * (-12360 + x * (14880
    + x * (-10896 + x * (4800 + x * (-1131 + x * (102 + x * (-3 + x * 0))))))))) / d * (1 / k) :=
    by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_9 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-1 / (2 * k ^ 2 * (k + 4) ^ 2) * (x
    * (2 - x) / (1 - x) ^ 2)) = (-192 + x * (960 + x * (-1980 + x * (2160 + x * (-1323 + x * (441
    + x * (-69 + x * (3 + x * 0)))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_10 {x k d : ℝ} (h : At firstDen x k d) : 1 * (1 / (k * (k + 4)) * (x * (2 - x) /
    (1 - x) ^ 2)) = (1536 + x * (-7680 + x * (16224 + x * (-18816 + x * (13008 + x * (-5424 + x *
    (1302 + x * (-156 + x * (6 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_12 {x k d : ℝ} (h : At firstDen x k d) : 1 * (-2 * (k + 1) / (k * (k + 4)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-35520 + x * (49920 + x * (-46176 + x *
    (28320 + x * (-11148 + x * (2616 + x * (-312 + x * (12 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_12_log {x k d : ℝ} (h : At firstDen x k d) : 1 * (-(k - 8) / (3 * k ^ 2 * (k + 4) ^
    2) * (x * (2 - x) / (1 - x) ^ 2)) = (-2048 + x * (10240 + x * (-19840 + x * (17920 + x *
    (-5584 + x * (-2960 + x * (3104 + x * (-848 + x * (14 + x * (2 + x * 0)))))))))) / d * (-(1 /
    (2 * k))) + (512 + x * (-2560 + x * (5504 + x * (-6656 + x * (4870 + x * (-2066 + x * (401 + x
    * (-4 + x * (-1 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_13_5 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (1 * (x * (2 - x) / (1 - x) ^
    2)) = (6144 + x * (-30720 + x * (66432 + x * (-81408 + x * (62112 + x * (-30432 + x * (9480 +
    x * (-1776 + x * (174 + x * (-6 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_13_7 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-1 / k * (x * (2 - x) / (1 -
    x) ^ 2)) = (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x *
    (-9480 + x * (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_13_10 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (4 * (x * (2 - x) / (1 - x) ^
    2)) = (24576 + x * (-122880 + x * (265728 + x * (-325632 + x * (248448 + x * (-121728 + x *
    (37920 + x * (-7104 + x * (696 + x * (-24 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_13_11 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (1 * (x * (2 - x) / (1 - x) ^
    2)) = (6144 + x * (-30720 + x * (66432 + x * (-81408 + x * (62112 + x * (-30432 + x * (9480 +
    x * (-1776 + x * (174 + x * (-6 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_13_13 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2))
    = (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 + x *
    (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_1 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (12 / (k + 4) * (x * (2 - x) /
    (1 - x) ^ 2)) = (0 + x * (0 + x * (18432 + x * (-73728 + x * (120960 + x * (-104832 + x *
    (51264 + x * (-13824 + x * (1800 + x * (-72 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_3 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * ((k - 8) / (2 * k * (k + 4)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (-6144 + x * (30720 + x * (-64128 + x * (72192 + x * (-46992 +
    x * (17328 + x * (-3072 + x * (48 + x * (51 + x * (-3 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_4 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-1 / (2 * k) * (x * (2 - x) /
    (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-33216 + x * (40704 + x * (-31056 + x * (15216 + x
    * (-4740 + x * (888 + x * (-87 + x * (3 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_5 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (-2 / (k + 4) * (x * (2 - x) /
    (1 - x) ^ 2)) = (-3072 + x * (15360 + x * (-32448 + x * (37632 + x * (-26016 + x * (10848 + x
    * (-2604 + x * (312 + x * (-12 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_6 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (12 / (k + 4) * (x * (2 - x) /
    (1 - x) ^ 2)) = (18432 + x * (-92160 + x * (194688 + x * (-225792 + x * (156096 + x * (-65088
    + x * (15624 + x * (-1872 + x * (72 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_8 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * ((k - 8) / (2 * k * (k + 4)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (-6144 + x * (30720 + x * (-64128 + x * (72192 + x * (-46992 +
    x * (17328 + x * (-3072 + x * (48 + x * (51 + x * (-3 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_10 {x k d : ℝ} (h : At firstDen x k d) : (1 / k) * (1 * (x * (2 - x) / (1 - x) ^
    2)) = (6144 + x * (-30720 + x * (66432 + x * (-81408 + x * (62112 + x * (-30432 + x * (9480 +
    x * (-1776 + x * (174 + x * (-6 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_14 {x k d : ℝ} (h : At firstDen x k d) : (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2))
    = (-6144 + x * (30720 + x * (-66432 + x * (81408 + x * (-62112 + x * (30432 + x * (-9480 + x *
    (1776 + x * (-174 + x * (6 + x * 0)))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_14_log {x k d : ℝ} (h : At firstDen x k d) : 0 = (0 + x * (0 + x * (18432 + x *
    (-73728 + x * (120960 + x * (-104832 + x * (51264 + x * (-13824 + x * (1800 + x * (-72 + x *
    0)))))))))) / d * (-(1 / (2 * k))) + (9216 + x * (-46080 + x * (97344 + x * (-112896 + x *
    (78048 + x * (-32544 + x * (7812 + x * (-936 + x * (36 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [firstDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem first_row_0 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 0 * (x * (2
    - x) / (1 - x) ^ 2) = dot (firstNum.getD 0 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 0 [] = [[-3072, 15360, -33984, 43776, -36096, 19584, -6876, 1464, -162, 6],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3072, -15360, 32448, -37632, 26016,
    -10848, 2604, -312, 12], [], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 0 * first_0_0 h + 1 * first_0_one h

theorem first_row_1 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 1 * (x * (2
    - x) / (1 - x) ^ 2) * (1 / k) + (y 1 - log 2) * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 1 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 1 [] = [[], [-6144, 30720, -66432, 81408, -62112, 30432, -9480, 1776, -174,
    6], [-3072, 15360, -33216, 40704, -31056, 15216, -4740, 888, -87, 3], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_1_1 h + y 2 * first_1_2 h + (2 * log 2) * first_1_log h

theorem first_row_2 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 2 * (x * (2
    - x) / (1 - x) ^ 2) * (1 / k) + y 2 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 2 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 2 [] = [[], [-768, 3840, -6912, 4608, 1488, -4464, 3096, -1056, 180, -12],
    [-6144, 30720, -68352, 89088, -74784, 41568, -15072, 3360, -402, 18], [], [], [], [], [], [],
    [], [], [], [], [], [], [-576, 2880, -6048, 6912, -4644, 1836, -396, 36], [576, -2880, 6144,
    -7296, 5268, -2364, 642, -96, 6], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_2_1 h + y 2 * first_2_2 h + 1 * first_2_one h + (2 * log 2) *
    first_2_log h

theorem first_row_3 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 3 * (x * (2
    - x) / (1 - x) ^ 2) * (1 / k) + y 3 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 3 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 3 [] = [[], [-8192, 40960, -84480, 92160, -54912, 14208, 2400, -2880, 840,
    -104, 4], [16384, -81920, 175104, -208896, 151680, -67968, 17760, -2112, -72, 40, -2], [-6144,
    30720, -66432, 81408, -62112, 30432, -9480, 1776, -174, 6], [], [], [], [], [], [], [], [],
    [], [], [], [], [2048, -10240, 22144, -27136, 20704, -10144, 3160, -592, 58, -2], []] from
    rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_3_1 h + y 2 * first_3_2 h + y 3 * first_3_3 h + (2 * log 2) *
    first_3_log h

theorem first_row_4 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 4 * (x * (2
    - x) / (1 - x) ^ 2) * (1 / k) + y 4 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 4 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 4 [] = [[6144, -30720, 66432, -81408, 62112, -30432, 9480, -1776, 174, -6],
    [], [], [], [-6144, 30720, -66432, 81408, -62112, 30432, -9480, 1776, -174, 6], [], [], [],
    [], [], [], [], [], [], [], [], [], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 0 * first_4_0 h + y 4 * first_4_4 h

theorem first_row_5 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 5 * (x * (2
    - x) / (1 - x) ^ 2) = dot (firstNum.getD 5 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 5 [] = [[], [0, 0, 0, 0, 9216, -27648, 32832, -19584, 6048, -864, 36], [],
    [0, 0, -4608, 18432, -30240, 26208, -12816, 3456, -450, 18], [], [0, 0, -1536, 6144, -10080,
    8736, -4272, 1152, -150, 6], [0, 0, 9216, -36864, 60480, -52416, 25632, -6912, 900, -36], [],
    [0, 0, -4608, 18432, -30240, 26208, -12816, 3456, -450, 18], [], [], [], [], [], [], [], [0,
    0, 4608, -18432, 30240, -26208, 12816, -3456, 450, -18], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_5_1 h + y 3 * first_5_3 h + y 5 * first_5_5 h + y 6 * first_5_6 h
    + y 8 * first_5_8 h + (2 * log 2) * first_5_log h

theorem first_row_6 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 6 * (x * (2
    - x) / (1 - x) ^ 2) = dot (firstNum.getD 6 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 6 [] = [[], [0, 0, -1536, 6144, -8064, 2688, 2784, -2880, 984, -120], [],
    [0, 0, -1440, 5760, -9360, 7920, -3690, 900, -90], [], [768, -3840, 7392, -6528, 1824, 1248,
    -1194, 372, -42], [-3072, 15360, -29376, 25344, -6144, -5760, 4932, -1416, 126, 6], [0, 0,
    144, -576, 936, -792, 369, -90, 9], [0, 0, -1728, 6912, -11088, 9072, -3924, 792, -27, -9],
    [0, 0, 144, -576, 936, -792, 369, -90, 9], [], [], [], [], [], [], [-1536, 7680, -15072,
    14208, -5520, -912, 1650, -564, 66], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_6_1 h + y 3 * first_6_3 h + y 5 * first_6_5 h + y 6 * first_6_6 h
    + y 7 * first_6_7 h + y 8 * first_6_8 h + y 9 * first_6_9 h + (2 * log 2) * first_6_log h

theorem first_row_7 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 7 * (x * (2
    - x) / (1 - x) ^ 2) * (1 / k) + y 7 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 7 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 7 [] = [[], [0, 0, 24576, -98304, 167424, -158208, 90240, -31488, 6432,
    -672, 24], [], [], [], [], [24576, -122880, 265728, -325632, 248448, -121728, 37920, -7104,
    696, -24], [-6144, 30720, -66432, 81408, -62112, 30432, -9480, 1776, -174, 6], [], [], [], [],
    [], [], [], [], [12288, -61440, 132864, -162816, 124224, -60864, 18960, -3552, 348, -12], []]
    from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_7_1 h + y 6 * first_7_6 h + y 7 * first_7_7 h + (2 * log 2) *
    first_7_log h

theorem first_row_8 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 8 * (x * (2
    - x) / (1 - x) ^ 2) * (1 / k) + y 8 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 8 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 8 [] = [[], [0, 0, 4608, -18432, 32256, -32256, 19872, -7488, 1584, -144],
    [], [-1536, 7680, -17664, 24576, -22368, 13344, -4992, 1056, -96], [], [2304, -11520, 23616,
    -25344, 14832, -4176, 108, 216, -36], [0, 0, 4608, -18432, 29952, -25344, 11808, -2880, 288],
    [-768, 3840, -7968, 8832, -5568, 1920, -282, -12, 6], [-6144, 30720, -68928, 91392, -78240,
    43872, -15540, 3144, -276], [-768, 3840, -7968, 8832, -5568, 1920, -282, -12, 6], [], [], [],
    [], [], [], [0, 0, 1152, -4608, 7488, -6336, 2952, -720, 72], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_8_1 h + y 3 * first_8_3 h + y 5 * first_8_5 h + y 6 * first_8_6 h
    + y 7 * first_8_7 h + y 8 * first_8_8 h + y 9 * first_8_9 h + (2 * log 2) * first_8_log h

theorem first_row_9 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 9 * (x * (2
    - x) / (1 - x) ^ 2) * (1 / k) + y 9 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 9 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 9 [] = [[], [], [], [], [], [12288, -61440, 132864, -162816, 124224,
    -60864, 18960, -3552, 348, -12], [-49152, 245760, -531456, 651264, -496896, 243456, -75840,
    14208, -1392, 48], [], [0, 0, -6144, 24576, -41856, 39552, -22560, 7872, -1608, 168, -6],
    [-6144, 30720, -66432, 81408, -62112, 30432, -9480, 1776, -174, 6], [], [], [], [], [], [],
    [], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 5 * first_9_5 h + y 6 * first_9_6 h + y 8 * first_9_8 h + y 9 * first_9_9 h

theorem first_row_10 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 10 * (x *
    (2 - x) / (1 - x) ^ 2) = dot (firstNum.getD 10 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 10 [] = [[], [0, 0, -3072, 12288, -17856, 10560, -912, -1440, 456, -24],
    [], [1536, -7680, 15072, -14208, 5736, 264, -948, 240, -12], [1536, -7680, 16224, -18816,
    13008, -5424, 1302, -156, 6], [1536, -7680, 15840, -17280, 10584, -3528, 552, -24], [-3072,
    15360, -30144, 28416, -11472, -528, 1896, -480, 24], [], [1536, -7680, 15072, -14208, 5736,
    264, -948, 240, -12], [], [-9216, 46080, -100416, 125184, -98208, 50016, -16356, 3240, -336,
    12], [], [], [], [], [], [-1536, 7680, -15072, 14208, -5736, -264, 948, -240, 12], []] from
    rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_10_1 h + y 3 * first_10_3 h + y 4 * first_10_4 h + y 5 *
    first_10_5 h + y 6 * first_10_6 h + y 8 * first_10_8 h + y 10 * first_10_10 h + (2 * log 2) *
    first_10_log h

theorem first_row_11 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 11 * (x *
    (2 - x) / (1 - x) ^ 2) = dot (firstNum.getD 11 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 11 [] = [[], [0, 0, 36864, -147456, 238848, -200448, 91584, -21120, 1584,
    144, -12], [], [-6144, 30720, -58752, 50688, -11712, -13248, 11880, -3984, 576, -24], [-6144,
    30720, -66432, 81408, -62112, 30432, -9480, 1776, -174, 6], [-9216, 46080, -97344, 112896,
    -78048, 32544, -7812, 936, -36], [36864, -184320, 386304, -439296, 292032, -112704, 22704,
    -1440, -156, 12], [-1536, 7680, -16224, 18816, -13008, 5424, -1302, 156, -6], [-6144, 30720,
    -58752, 50688, -11712, -13248, 11880, -3984, 576, -24], [], [24576, -122880, 265728, -325632,
    248448, -121728, 37920, -7104, 696, -24], [-3072, 15360, -33984, 43776, -36096, 19584, -6876,
    1464, -162, 6], [], [], [], [], [18432, -92160, 193152, -219648, 146016, -56352, 11352, -720,
    -78, 6], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_11_1 h + y 3 * first_11_3 h + y 4 * first_11_4 h + y 5 *
    first_11_5 h + y 6 * first_11_6 h + y 7 * first_11_7 h + y 8 * first_11_8 h + y 10 *
    first_11_10 h + y 11 * first_11_11 h + (2 * log 2) * first_11_log h

theorem first_row_12 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 12 * (x *
    (2 - x) / (1 - x) ^ 2) = dot (firstNum.getD 12 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 12 [] = [[768, -3840, 8112, -9408, 6504, -2712, 651, -78, 3], [-2048,
    10240, -19840, 17920, -5584, -2960, 3104, -848, 14, 2], [4096, -20480, 43520, -51200, 36368,
    -15920, 4184, -608, 41, -1], [-1536, 7680, -16128, 18432, -12330, 4734, -894, 42], [-768,
    3840, -7920, 8640, -5292, 1764, -276, 12], [384, -1920, 3864, -3936, 2064, -480, 24], [0, 0,
    576, -2304, 3492, -2412, 684, -36], [-192, 960, -1980, 2160, -1323, 441, -69, 3], [-1152,
    5760, -12360, 14880, -10896, 4800, -1131, 102, -3], [-192, 960, -1980, 2160, -1323, 441, -69,
    3], [1536, -7680, 16224, -18816, 13008, -5424, 1302, -156, 6], [], [-3072, 15360, -35520,
    49920, -46176, 28320, -11148, 2616, -312, 12], [], [], [], [512, -2560, 5504, -6656, 4870,
    -2066, 401, -4, -1], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 0 * first_12_0 h + y 1 * first_12_1 h + y 2 * first_12_2 h + y 3 *
    first_12_3 h + y 4 * first_12_4 h + y 5 * first_12_5 h + y 6 * first_12_6 h + y 7 * first_12_7
    h + y 8 * first_12_8 h + y 9 * first_12_9 h + y 10 * first_12_10 h + y 12 * first_12_12 h + (2
    * log 2) * first_12_log h

theorem first_row_13 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 13 * (x *
    (2 - x) / (1 - x) ^ 2) * (1 / k) + y 13 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 13 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 13 [] = [[], [], [], [], [], [6144, -30720, 66432, -81408, 62112, -30432,
    9480, -1776, 174, -6], [], [-6144, 30720, -66432, 81408, -62112, 30432, -9480, 1776, -174, 6],
    [], [], [24576, -122880, 265728, -325632, 248448, -121728, 37920, -7104, 696, -24], [6144,
    -30720, 66432, -81408, 62112, -30432, 9480, -1776, 174, -6], [], [-6144, 30720, -66432, 81408,
    -62112, 30432, -9480, 1776, -174, 6], [], [], [], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 5 * first_13_5 h + y 7 * first_13_7 h + y 10 * first_13_10 h + y 11 *
    first_13_11 h + y 13 * first_13_13 h

theorem first_row_14 {x k d : ℝ} (h : At firstDen x k d) (y : Fin 15 → ℝ) : sysRow k y 14 * (x *
    (2 - x) / (1 - x) ^ 2) * (1 / k) + y 14 * (-((x * (2 - x) / (1 - x) ^ 2) / k ^ 2)) = dot
    (firstNum.getD 14 []) (firstVals k y) x / ev firstDen x := by
  rw [h.den,
    show firstNum.getD 14 [] = [[], [0, 0, 18432, -73728, 120960, -104832, 51264, -13824, 1800,
    -72], [], [-6144, 30720, -64128, 72192, -46992, 17328, -3072, 48, 51, -3], [-3072, 15360,
    -33216, 40704, -31056, 15216, -4740, 888, -87, 3], [-3072, 15360, -32448, 37632, -26016,
    10848, -2604, 312, -12], [18432, -92160, 194688, -225792, 156096, -65088, 15624, -1872, 72],
    [], [-6144, 30720, -64128, 72192, -46992, 17328, -3072, 48, 51, -3], [], [6144, -30720, 66432,
    -81408, 62112, -30432, 9480, -1776, 174, -6], [], [], [], [-6144, 30720, -66432, 81408,
    -62112, 30432, -9480, 1776, -174, 6], [], [9216, -46080, 97344, -112896, 78048, -32544, 7812,
    -936, 36], []] from rfl]
  simp only [sysRow, Matrix.cons_val, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 1 * first_14_1 h + y 3 * first_14_3 h + y 4 * first_14_4 h + y 5 *
    first_14_5 h + y 6 * first_14_6 h + y 8 * first_14_8 h + y 10 * first_14_10 h + y 14 *
    first_14_14 h + (2 * log 2) * first_14_log h


end QED.FourLoop.DressedLoop.Num.Path

end
